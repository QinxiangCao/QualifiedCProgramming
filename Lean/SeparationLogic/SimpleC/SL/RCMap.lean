import SimpleC.SL.Mem
import MonadLib.MonadErr.MonadErrLoop

namespace SimpleC.SL.RCMap

open SimpleC.SL.Mem MonadLib MonadLib.MonadErr

abbrev RCProgram := MonadErr.M Unit

def rc_returns {A : Type} (c : RCProgram A) (a : A) := c.nrm () a ()
def rc_errors {A : Type} (c : RCProgram A) := c.err ()

namespace RCMap

structure t (N : Type u) where
  make ::
  nodes : addr → Option N
  roots : addr → Int
  counts : addr → Int
  reserved : addr → Int

export t (make nodes roots counts reserved)

variable {N : Type u}

def entries (M : t N) (es : List (addr × N)) : Prop :=
  (es.map Prod.fst).Nodup ∧ ∀ p n, (p, n) ∈ es ↔ M.nodes p = some n

def incoming (children : N → List addr) (es : List (addr × N)) (p : addr) : Int :=
  Int.ofNat ((es.map (fun e => children e.2)).flatten.count p)

def «exact» (children : N → List addr) (M : t N) : Prop :=
  ∃ es, entries M es ∧ ∀ p, M.counts p = M.roots p + incoming children es p

def closed (children : N → List addr) (M : t N) : Prop :=
  ∀ p n q, M.nodes p = some n → q ∈ children n → ∃ nq, M.nodes q = some nq

def acyclic (children : N → List addr) (M : t N) : Prop :=
  ∃ rank : addr → Int, (∀ p n, M.nodes p = some n → 0 ≤ rank p) ∧
    ∀ p n q, M.nodes p = some n → q ∈ children n → rank q < rank p

def valid (children : N → List addr) (M : t N) : Prop :=
  «exact» children M ∧ closed children M ∧ acyclic children M ∧
  (∀ p, 0 ≤ M.roots p) ∧
  (∀ p n, M.nodes p = some n → p ≠ 0 ∧ 0 < M.counts p ∧ M.counts p ≤ 2147483647) ∧
  (∀ p, M.nodes p = none → M.counts p = 0 ∧ M.roots p = 0) ∧
  (∀ p, 0 ≤ M.reserved p ∧ M.reserved p ≤ M.roots p)

def put_count (f : addr → Int) (p : addr) (z : Int) (q : addr) := if p = q then z else f q

def retain (M : t N) (p : addr) : t N :=
  if p = 0 then M else
    make M.nodes (put_count M.roots p (M.roots p + 1)) (put_count M.counts p (M.counts p + 1))
      (put_count M.reserved p (M.reserved p + 1))

def publish (M : t N) (p : addr) : t N :=
  { M with reserved := put_count M.reserved p (M.reserved p - 1) }

def delete (children : N → List addr) (M : t N) (p : addr) (n : N) : t N :=
  make (fun q => if p = q then none else M.nodes q)
    (fun q => if p = q then 0 else M.roots q + Int.ofNat ((children n).count q))
    (put_count M.counts p 0)
    (fun q => if p = q then 0 else M.reserved q + Int.ofNat ((children n).count q))

def decrement (M : t N) (p : addr) : t N :=
  make M.nodes (put_count M.roots p (M.roots p - 1)) (put_count M.counts p (M.counts p - 1))
    (put_count M.reserved p (M.reserved p - 1))

section Programs
variable {N : Type}

def release_rec (children : N → List addr) (W : List addr × t N → RCProgram (t N))
    (arg : List addr × t N) : RCProgram (t N) :=
  let (jobs, M) := arg
  match jobs with
  | [] => MonadErr.ret M
  | p :: tail =>
    if p = 0 then W (tail, M) else
      match M.nodes p with
      | none => W (tail, M)
      | some n =>
        if M.counts p = 1 then W (children n ++ tail, delete children M p n)
        else W (tail, decrement M p)

def release_program (children : N → List addr) (M : t N) (p : addr) : RCProgram (t N) :=
  MonadLib.Rec (release_rec children) ([p], M)

def retain_program (M : t N) (p : addr) : RCProgram (t N) :=
  MonadErr.bind (MonadLib.assert (p = 0 ∨ M.counts p < 2147483647)) (fun _ => MonadErr.ret (retain M p))
end Programs

def preserves (B M : t N) : Prop :=
  (∀ p n, B.nodes p = some n → M.nodes p = some n) ∧ (∀ p, B.roots p ≤ M.roots p)

theorem preserves_refl (M : t N) : preserves M M := ⟨fun _ _ => id, fun _ => Int.le_refl _⟩

theorem preserves_trans (A B C : t N) (hab : preserves A B) (hbc : preserves B C) : preserves A C :=
  ⟨fun p n h => hbc.1 p n (hab.1 p n h), fun p => Int.le_trans (hab.2 p) (hbc.2 p)⟩

theorem retain_preserves (M : t N) (p : addr) : preserves M (retain M p) := by
  unfold retain
  split
  · exact preserves_refl _
  · refine ⟨fun _ _ => id, fun q => ?_⟩
    simp only [put_count]
    split <;> simp_all <;> omega

theorem retain_valid (children : N → List addr) (M : t N) (p : addr) (hv : valid children M)
    (hcap : p = 0 ∨ (∃ n, M.nodes p = some n) ∧ M.counts p < 2147483647) :
    valid children (retain M p) := by
  unfold retain
  split
  · exact hv
  next hp =>
    obtain ⟨⟨es, hes, hc⟩, hcl, ha, hr, hl, hd, hres⟩ := hv
    obtain ⟨⟨n, hn⟩, hcap⟩ := hcap.resolve_left hp
    refine ⟨⟨es, hes, fun q => ?_⟩, hcl, ha, fun q => ?_, fun q n' hq => ?_,
      fun q hq => ?_, fun q => ?_⟩
    · have hcounts := hc q
      by_cases he : p = q
      · subst q; simp [put_count] <;> omega
      · simpa [put_count, he] using hcounts
    · have hroot := hr q
      by_cases he : p = q
      · subst q; simp [put_count] <;> omega
      · simpa [put_count, he] using hroot
    · have hlive := hl q n' hq
      by_cases he : p = q
      · subst q; simp only [put_count, if_pos rfl]; exact ⟨hp, by omega, by omega⟩
      · simpa [put_count, he] using hlive
    · by_cases he : p = q
      · subst q; change M.nodes p = none at hq; rw [hn] at hq; contradiction
      · simpa [put_count, he] using hd q hq
    · have hbounds := hres q
      by_cases he : p = q
      · subst q; simp [put_count] <;> omega
      · simpa [put_count, he] using hbounds

theorem publish_valid (children : N → List addr) (M : t N) (p : addr) (hv : valid children M)
    (hp : 0 < M.reserved p) : valid children (publish M p) := by
  obtain ⟨he, hc, ha, hr, hl, hd, hres⟩ := hv
  refine ⟨he, hc, ha, hr, hl, hd, fun q => ?_⟩
  have hbounds := hres q
  by_cases h : p = q
  · subst q; simp [publish, put_count] <;> omega
  · simpa [publish, put_count, h] using hbounds

theorem retain_available (M : t N) (p q : addr) :
    (retain M p).roots q - (retain M p).reserved q = M.roots q - M.reserved q := by
  unfold retain
  split
  · rfl
  · dsimp only
    by_cases h : p = q
    · subst q; simp [put_count] <;> omega
    · simp [put_count, h]

theorem decrement_available (M : t N) (p q : addr) :
    (decrement M p).roots q - (decrement M p).reserved q = M.roots q - M.reserved q := by
  by_cases h : p = q <;> simp [decrement, put_count, h] <;> omega

theorem publish_retained_reservations (M : t N) (p : addr) (hp : p ≠ 0) (q : addr) :
    (publish (retain M p) p).reserved q = M.reserved q := by
  simp only [retain, if_neg hp, publish, put_count, if_pos rfl]
  by_cases h : p = q <;> simp [h]

section Programs
variable {N : Type}

theorem release_rec_mono_cont (children : N → List addr) : mono_cont (release_rec children) := by
  apply mono_cont_intro
  rintro ⟨jobs, M⟩
  cases jobs with
  | nil => exact mono_cont_const _
  | cons p tail =>
    unfold release_rec
    by_cases hp : p = 0
    · simp only [hp, if_true]; err_mono_cont_auto
    · simp only [hp, if_false]
      cases M.nodes p with
      | none => err_mono_cont_auto
      | some n =>
        by_cases hc : M.counts p = 1 <;> simp only [hc, if_true, if_false] <;> err_mono_cont_auto

theorem release_nrm_unfold (children : N → List addr) (jobs : List addr) (M M' : t N) :
    rc_returns (MonadLib.Rec (release_rec children) (jobs, M)) M' ↔
    rc_returns (release_rec children (MonadLib.Rec (release_rec children)) (jobs, M)) M' :=
  ((Rec_unfold _ (release_rec_mono_cont children)) (jobs, M)).nrmequiv () M' ()
end Programs

end RCMap

structure RC_PAYLOAD_SIG where
  node : Type u
  children : node → List addr

structure RCMAP_SIG (P : RC_PAYLOAD_SIG.{0}) where
  state : Type
  view : state → RCMap.t P.node
  retain : state → addr → state
  publish : state → addr → state
  delete : state → addr → P.node → state
  decrement : state → addr → state
  retain_view : ∀ M p, view (retain M p) = RCMap.retain (view M) p
  publish_view : ∀ M p, view (publish M p) = RCMap.publish (view M) p
  delete_view : ∀ M p n, view (delete M p n) = RCMap.delete P.children (view M) p n
  decrement_view : ∀ M p, view (decrement M p) = RCMap.decrement (view M) p
  retain_program : state → addr → RCProgram state
  release_program : state → addr → RCProgram state
  retain_nrm : ∀ M p V, (∃ M', rc_returns (retain_program M p) M' ∧ view M' = V) ↔
    rc_returns (RCMap.retain_program (view M) p) V
  retain_err : ∀ M p, rc_errors (retain_program M p) ↔ rc_errors (RCMap.retain_program (view M) p)
  release_nrm : ∀ M p V, (∃ M', rc_returns (release_program M p) M' ∧ view M' = V) ↔
    rc_returns (RCMap.release_program P.children (view M) p) V
  release_err : ∀ M p, rc_errors (release_program M p) ↔ rc_errors (RCMap.release_program P.children (view M) p)

namespace RCMAP_SIG
variable {P : RC_PAYLOAD_SIG.{0}} (I : RCMAP_SIG P)
def nodes (M : I.state) := (I.view M).nodes
def roots (M : I.state) := (I.view M).roots
def counts (M : I.state) := (I.view M).counts
def reserved (M : I.state) := (I.view M).reserved
def valid (M : I.state) := RCMap.valid P.children (I.view M)
def preserves (B M : I.state) := RCMap.preserves (I.view B) (I.view M)
end RCMAP_SIG

def MakeRCMap (P : RC_PAYLOAD_SIG.{0}) : RCMAP_SIG P where
  state := RCMap.t P.node
  view := id
  retain := RCMap.retain
  publish := RCMap.publish
  delete := RCMap.delete P.children
  decrement := RCMap.decrement
  retain_view _ _ := rfl
  publish_view _ _ := rfl
  delete_view _ _ _ := rfl
  decrement_view _ _ := rfl
  retain_program := RCMap.retain_program
  release_program := RCMap.release_program P.children
  retain_nrm M p V := ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨V, h, rfl⟩⟩
  retain_err _ _ := Iff.rfl
  release_nrm M p V := ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨V, h, rfl⟩⟩
  release_err _ _ := Iff.rfl

namespace RCMapFacts
variable {P : RC_PAYLOAD_SIG.{0}} (I : RCMAP_SIG P)

theorem retain_valid (M : I.state) (p : addr) (hv : I.valid M)
    (hc : p = 0 ∨ (∃ n, I.nodes M p = some n) ∧ I.counts M p < 2147483647) :
    I.valid (I.retain M p) := by
  unfold RCMAP_SIG.valid
  rw [I.retain_view]
  exact RCMap.retain_valid _ _ _ hv hc

theorem retain_preserves (M : I.state) (p : addr) : I.preserves M (I.retain M p) := by
  unfold RCMAP_SIG.preserves
  rw [I.retain_view]
  exact RCMap.retain_preserves _ _

theorem publish_valid (M : I.state) (p : addr) (hv : I.valid M) (hp : 0 < I.reserved M p) :
    I.valid (I.publish M p) := by
  unfold RCMAP_SIG.valid
  rw [I.publish_view]
  exact RCMap.publish_valid _ _ _ hv hp

theorem retain_available (M : I.state) (p q : addr) :
    I.roots (I.retain M p) q - I.reserved (I.retain M p) q = I.roots M q - I.reserved M q := by
  unfold RCMAP_SIG.roots RCMAP_SIG.reserved
  rw [I.retain_view]
  exact RCMap.retain_available _ _ _
end RCMapFacts
end SimpleC.SL.RCMap
