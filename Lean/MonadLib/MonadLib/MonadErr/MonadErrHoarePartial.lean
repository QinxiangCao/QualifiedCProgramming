import MonadLib.MonadErr.MonadErrHoare

namespace MonadLib

open AUXLib FP MonadErr
open scoped MonadNotation

/-- Normal executions satisfy the postcondition, even when error executions are possible. -/
def Hoare_nrm {Sigma A : Type} (P : Sigma → Prop) (c : program Sigma A)
    (Q : A → Sigma → Prop) : Prop :=
  ∀ a s₁ s₂, P s₁ → c.nrm s₁ a s₂ → Q a s₂

theorem Hoare_implies_nrm {Sigma A : Type} (P : Sigma → Prop) (c : program Sigma A)
    (Q : A → Sigma → Prop) (h : Hoare P c Q) : Hoare_nrm P c Q := h.1

theorem Hoare_nrm_skip {A Sigma B : Type} (P : Sigma → Prop) (c : program Sigma A)
    (f : A → program Sigma B) (Q : B → Sigma → Prop) (h : ∀ a, Hoare_nrm (fun _ => True) (f a) Q) :
    Hoare_nrm P (MonadErr.bind c f) Q := by
  rintro b _ s₂ _ ⟨a, s, _, hrun⟩
  exact h a b s s₂ trivial hrun

theorem Hoare_nrm_proequiv {A Sigma : Type} (c1 c2 : program Sigma A)
    (P : Sigma -> Prop) (Q : A -> Sigma -> Prop) :
    equiv c1 c2 -> Hoare_nrm P c1 Q -> Hoare_nrm P c2 Q := by
  intro h hc a s₁ s₂ hp hr
  exact hc a s₁ s₂ hp ((h.nrmequiv s₁ a s₂).mpr hr)

instance MonadErrHoarePartial.Hoare_programequiv_iff_Proper {Sigma A : Type} (P : Sigma -> Prop) :
    Proper (equiv ==> Eq ==> Iff) (@Hoare_nrm Sigma A P) where
  proper c1 c2 hc Q1 Q2 hQ := by
    subst Q2
    constructor
    · exact Hoare_nrm_proequiv c1 c2 P Q1 hc
    · exact Hoare_nrm_proequiv c2 c1 P Q1 (AUXLib.Equivalence.symm _ _ hc)

theorem Hoare_nrm_bind {A B Sigma : Type} (P : Sigma -> Prop)
    (Q : A -> Sigma -> Prop) (R : B -> Sigma -> Prop)
    (c1 : program Sigma A) (c2 : A -> program Sigma B) :
    Hoare_nrm P c1 Q -> (forall a, Hoare_nrm (Q a) (c2 a) R) ->
      Hoare_nrm P (MonadErr.bind c1 c2) R := by
  rintro h₁ h₂ b s₁ s₂ hp ⟨a, s, hr₁, hr₂⟩
  exact h₂ a b s s₂ (h₁ a s₁ s hp hr₁) hr₂

theorem Hoare_nrm_assert {Sigma : Type} (P : Sigma -> Prop) (Q : Prop) :
    Q -> Hoare_nrm P (assert Q) (fun _ => P) := by
  intro h
  exact (Hoare_assert P Q h).1

theorem Hoare_nrm_assertS {Sigma : Type} (P Q : Sigma -> Prop) :
    (forall s, P s -> Q s) -> Hoare_nrm P (assertS Q) (fun _ => P) := by
  intro h
  exact (Hoare_assertS P Q h).1

theorem Hoare_nrm_any {Sigma A : Type} (P : Sigma -> Prop) :
    Hoare_nrm P (any A) (fun _ => P) := by
  exact (Hoare_any P).1

theorem Hoare_nrm_get {A Sigma : Type} (P : Sigma -> Prop)
    (Pa : Sigma -> A -> Prop) :
    Hoare_nrm P (get Pa) (fun a s2 => Pa s2 a /\ P s2) := by
  exact (Hoare_get P Pa).1

theorem Hoare_nrm_update {Sigma : Type} (P : Sigma -> Prop)
    (Q : Sigma -> Sigma -> Prop) :
    Hoare_nrm P (update Q) (fun _ s2 => exists s1, Q s1 s2 /\ P s1) := by
  exact (Hoare_update P Q).1

theorem Hoare_nrm_ret {A Sigma : Type} (P : Sigma -> Prop) (a : A)
    (Q : A -> Sigma -> Prop) :
    (forall s, P s -> Q a s) -> Hoare_nrm P (MonadErr.ret a) Q := by
  intro h
  exact (Hoare_ret P a Q h).1

theorem Hoare_nrm_assumeS {Sigma : Type} (P1 P2 : Sigma -> Prop) :
    Hoare_nrm P1 (test P2) (fun _ s => P1 s /\ P2 s) := by
  exact (Hoare_assumeS P1 P2).1

theorem Hoare_nrm_cnt_cnt {A B Sigma : Type} (P : Sigma -> Prop)
    (Q : A -> Sigma -> Prop) (a : A) :
    (forall s, P s -> Q a s) ->
      Hoare_nrm P (@continue_case A B Sigma (.by_continue a)) Q := by
  intro h
  exact (Hoare_cnt_cnt P Q a h).1

theorem Hoare_nrm_brk_brk {A B Sigma : Type} (P : Sigma -> Prop)
    (Q : B -> Sigma -> Prop) (b : B) :
    (forall s, P s -> Q b s) ->
      Hoare_nrm P (@break_case A B Sigma (.by_break b)) Q := by
  intro h
  exact (Hoare_brk_brk P Q b h).1

theorem Hoare_nrm_brk_cnt {A B Sigma : Type} (P : Sigma -> Prop)
    (Q : B -> Sigma -> Prop) (a : A) :
    Hoare_nrm P (@break_case A B Sigma (.by_continue a)) Q := by
  exact (Hoare_brk_cnt P Q a).1

theorem Hoare_nrm_cnt_brk {A B Sigma : Type} (P : Sigma -> Prop)
    (Q : A -> Sigma -> Prop) (b : B) :
    Hoare_nrm P (@continue_case A B Sigma (.by_break b)) Q := by
  exact (Hoare_cnt_brk P Q b).1

theorem Hoare_nrm_bot {Sigma A : Type} (P : Sigma -> Prop) (Q : A -> Sigma -> Prop) :
    Hoare_nrm P ProgramPO.bot Q := by
  exact (Hoare_bot P Q).1

theorem Hoare_nrm_update_s {Sigma : Type} (s0 : Sigma) (f : Sigma -> Sigma -> Prop) :
    Hoare_nrm (fun s => s = s0) (update f) (fun _ s1 => f s0 s1) := by
  exact (Hoare_update_s s0 f).1

theorem Hoare_nrm_update' {Sigma : Type} (s0 : Sigma) (f : Sigma -> Sigma) :
    Hoare_nrm (fun s => s = s0) (update' f) (fun _ s1 => s1 = f s0) := by
  exact (Hoare_update' s0 f).1

theorem Hoare_nrm_get_s {Sigma A : Type} (s0 : Sigma) (Pa : Sigma -> A -> Prop) :
    Hoare_nrm (fun s => s = s0) (get Pa) (fun a s1 => s1 = s0 /\ Pa s0 a) := by
  exact (Hoare_get_s s0 Pa).1

theorem Hoare_nrm_get' {Sigma A : Type} (s0 : Sigma) (fa : Sigma -> A) :
    Hoare_nrm (fun s => s = s0) (get' fa) (fun a s1 => s1 = s0 /\ a = fa s0) := by
  exact (Hoare_get' s0 fa).1

theorem Hoare_nrm_any_bind {Sigma A B : Type} (P : Sigma -> Prop)
    (f : A -> program Sigma B) (Q : B -> Sigma -> Prop) :
    (forall a, Hoare_nrm P (f a) Q) ->
      Hoare_nrm P (a <- any A ;; f a) Q := by
  intro h
  exact Hoare_nrm_bind P (fun _ => P) Q (any A) f (Hoare_nrm_any P) h

theorem Hoare_nrm_conseq {Sigma A : Type} (P1 P2 : Sigma -> Prop)
    (f : program Sigma A) (Q1 Q2 : A -> Sigma -> Prop) :
    (forall s, P1 s -> P2 s) ->
    (forall b s, Q2 b s -> Q1 b s) ->
    Hoare_nrm P2 f Q2 -> Hoare_nrm P1 f Q1 := by
  intro hp hq hc a s₁ s₂ hpre hr
  exact hq a s₂ (hc a s₁ s₂ (hp s₁ hpre) hr)

theorem Hoare_nrm_spec_derivation {Sigma A L : Type} (P : Sigma -> Prop)
    (c : program Sigma A) (Q : A -> Sigma -> Prop)
    (SpecP : L -> Sigma -> Prop) (SpecQ : L -> A -> Sigma -> Prop) :
    (forall l, Hoare_nrm (SpecP l) c (SpecQ l)) ->
    (forall s0 a s1, P s0 ->
      (forall l, SpecP l s0 -> SpecQ l a s1) -> Q a s1) ->
    Hoare_nrm P c Q := by
  intro hs hd a s₁ s₂ hp hr
  exact hd s₁ a s₂ hp fun l hl => hs l a s₁ s₂ hl hr

theorem Hoare_nrm_cons_pre {B Sigma : Type} (P P' : Sigma -> Prop)
    (c : program Sigma B) (Q : B -> Sigma -> Prop) :
    (forall s, P' s -> P s) -> Hoare_nrm P c Q -> Hoare_nrm P' c Q := by
  intro h hhoare
  exact Hoare_nrm_conseq P' P c Q Q h (fun _ _ => id) hhoare

theorem Hoare_nrm_cons_post {A Sigma : Type} (P : Sigma -> Prop)
    (c : program Sigma A) (Q Q' : A -> Sigma -> Prop) :
    (forall a s, Q a s -> Q' a s) -> Hoare_nrm P c Q -> Hoare_nrm P c Q' := by
  intro h hhoare
  exact Hoare_nrm_conseq P P c Q' Q (fun _ => id) h hhoare

theorem Hoare_nrm_choice {A Sigma : Type} (P : Sigma -> Prop)
    (c1 c2 : program Sigma A) (Q : A -> Sigma -> Prop) :
    Hoare_nrm P c1 Q -> Hoare_nrm P c2 Q -> Hoare_nrm P (choice c1 c2) Q := by
  rintro h₁ h₂ a s₁ s₂ hp (hr | hr)
  · exact h₁ a s₁ s₂ hp hr
  · exact h₂ a s₁ s₂ hp hr

theorem Hoare_nrm_post_true {A Sigma : Type} (P : Sigma -> Prop)
    (c : program Sigma A) :
    Hoare_nrm P c (fun _ _ => True) := by
  intro; intros; trivial

theorem Hoare_nrm_progrefine {A Sigma : Type} (c1 c2 : program Sigma A)
    (P : Sigma -> Prop) (Q : A -> Sigma -> Prop) :
    (Sets.included c2.nrm c1.nrm) ->
    Hoare_nrm P c1 Q -> Hoare_nrm P c2 Q := by
  intro hn hc a s₁ s₂ hp hr
  exact hc a s₁ s₂ hp (hn s₁ a s₂ hr)

theorem Hoare_nrm_disj {Sigma A : Type} (P1 P2 : Sigma -> Prop)
    (f : program Sigma A) (Q : A -> Sigma -> Prop) :
    Hoare_nrm P1 f Q -> Hoare_nrm P2 f Q ->
      Hoare_nrm (fun s => P1 s \/ P2 s) f Q := by
  intro h₁ h₂ a s₁ s₂ hp hr
  exact hp.elim (fun h => h₁ a s₁ s₂ h hr) (fun h => h₂ a s₁ s₂ h hr)

theorem Hoare_nrm_choice_disj {Sigma A : Type} (P : Sigma -> Prop)
    (c1 c2 : program Sigma A) (Q1 Q2 : A -> Sigma -> Prop) :
    Hoare_nrm P c1 Q1 -> Hoare_nrm P c2 Q2 ->
      Hoare_nrm P (choice c1 c2) (fun a s => Q1 a s \/ Q2 a s) := by
  rintro h₁ h₂ a s₁ s₂ hp (hr | hr)
  · exact Or.inl (h₁ a s₁ s₂ hp hr)
  · exact Or.inr (h₂ a s₁ s₂ hp hr)

theorem Hoare_nrm_assume' {Sigma : Type} (P : Sigma -> Prop) (Q : Prop) :
    Q → Hoare_nrm P (testPure Q) (fun _ s => P s /\ Q) := by
  intro _
  exact (Hoare_assume' P Q).1

theorem Hoare_nrm_assume_bind {A Sigma : Type} (P1 : Sigma -> Prop) (P2 : Prop)
    (c : program Sigma A) (Q : A -> Sigma -> Prop) :
    (P2 -> Hoare_nrm P1 c Q) -> Hoare_nrm P1 (testPure P2 ;; c) Q := by
  rintro h a s₁ s₂ hp ⟨_, _, ⟨rfl, hq⟩, hr⟩
  exact h hq a s₁ s₂ hp hr

theorem Hoare_nrm_assumeS_bind {A Sigma : Type} (P1 P2 : Sigma -> Prop)
    (c : program Sigma A) (Q : A -> Sigma -> Prop) :
    Hoare_nrm (fun s => P1 s /\ P2 s) c Q -> Hoare_nrm P1 (test P2 ;; c) Q := by
  intro h
  exact Hoare_nrm_bind P1 (fun _ s => P1 s /\ P2 s) Q (test P2) (fun _ => c)
    (Hoare_nrm_assumeS P1 P2) (fun _ => h)

theorem Hoare_nrm_assert_bind {A Sigma : Type} (P : Sigma -> Prop) (P' : Prop)
    (c : program Sigma A) (Q : A -> Sigma -> Prop) :
    (P' -> Hoare_nrm P c Q) ->
      Hoare_nrm P (assert P' ;; c) Q := by
  rintro h a s₁ s₂ hp ⟨_, _, ⟨rfl, hq⟩, hr⟩
  exact h hq a s₁ s₂ hp hr

theorem Hoare_nrm_assertS_bind_intro {A Sigma : Type} (P P' : Sigma → Prop)
    (c : program Sigma A) (Q : A → Sigma → Prop) (h : Hoare_nrm P c Q) :
    Hoare_nrm P (assertS P' ;; c) Q := by
  rintro a s₁ s₂ hp ⟨_, _, ⟨rfl, _⟩, hr⟩
  exact h a s₁ s₂ hp hr

theorem Hoare_nrm_assertS_bind {A Sigma : Type} (P Q : Sigma -> Prop)
    (c : program Sigma A) (R : A -> Sigma -> Prop) :
    (forall s, P s -> Q s) ->
      (Hoare_nrm P (assertS Q ;; c) R <-> Hoare_nrm P c R) := by
  intro hpq
  constructor
  · intro h a s₁ s₂ hp hr
    exact h a s₁ s₂ hp ⟨(), s₁, ⟨rfl, hpq s₁ hp⟩, hr⟩
  · exact Hoare_nrm_assertS_bind_intro P Q c R

theorem Hoare_nrm_step {Sigma A : Type} (P : Sigma -> Prop) (f : program Sigma A) :
    Hoare_nrm P f (fun a s2 => exists s1, f.nrm s1 a s2 /\ P s1) := by
  exact fun _ s _ hp hr => ⟨s, hr, hp⟩

theorem Hoare_nrm_state_intro {A Sigma : Type} (P : Sigma -> Prop)
    (c : program Sigma A) (Q : A -> Sigma -> Prop) :
    (forall s0, P s0 -> Hoare_nrm (fun s => s = s0) c Q) -> Hoare_nrm P c Q := by
  intro h a s₁ s₂ hp hr
  exact h s₁ hp a s₁ s₂ rfl hr

theorem Hoare_nrm_conj {A Sigma : Type} (P : Sigma -> Prop)
    (c : program Sigma A) (Q R : A -> Sigma -> Prop) :
    Hoare_nrm P c Q -> Hoare_nrm P c R ->
      Hoare_nrm P c (fun a s => Q a s /\ R a s) := by
  intro hq hr a s₁ s₂ hp hn
  exact ⟨hq a s₁ s₂ hp hn, hr a s₁ s₂ hp hn⟩

theorem Hoare_nrm_Hoare_conj {A Sigma : Type} (P : Sigma → Prop) (c : program Sigma A)
    (Q R : A → Sigma → Prop) (hq : Hoare_nrm P c Q) (hr : Hoare P c R) :
    Hoare P c (fun a s => Q a s ∧ R a s) := ⟨Hoare_nrm_conj P c Q R hq hr.1, hr.2⟩

theorem Hoare_nrm_pre_ex {Sigma A : Type} (X : Type) (P : X -> Sigma -> Prop)
    (f : program Sigma A) (Q : A -> Sigma -> Prop) :
    (forall x, Hoare_nrm (P x) f Q) ->
      Hoare_nrm (fun s => exists x, P x s) f Q := by
  rintro h a s₁ s₂ ⟨x, hp⟩ hr
  exact h x a s₁ s₂ hp hr

theorem Hoare_nrm_stateless {A Sigma : Type} (P : Prop) (c : program Sigma A)
    (Q : A -> Sigma -> Prop) :
    (P -> Hoare_nrm (fun _ => True) c Q) -> Hoare_nrm (fun _ => P) c Q := by
  intro h a s₁ s₂ hp hr
  exact h hp a s₁ s₂ trivial hr

theorem Hoare_nrm_stateless' {A Sigma : Type} (P : Prop) (P' : Sigma -> Prop)
    (c : program Sigma A) (Q : A -> Sigma -> Prop) :
    (P -> Hoare_nrm P' c Q) -> Hoare_nrm (fun s => P' s /\ P) c Q := by
  rintro h a s₁ s₂ ⟨hp', hp⟩ hr
  exact h hp a s₁ s₂ hp' hr

theorem Hoare_nrm_update_bind {Sigma A : Type} (P : Sigma -> Prop)
    (f : Sigma -> Sigma -> Prop) (c : program Sigma A) (Q : A -> Sigma -> Prop) :
    (forall s1, P s1 -> Hoare_nrm (fun s2 => f s1 s2) c Q) ->
      Hoare_nrm P (update f ;; c) Q := by
  rintro h a s₁ s₂ hp ⟨_, s, hf, hr⟩
  exact h s₁ hp a s s₂ hf hr

private theorem Hoare_nrm_indexed_union {Sigma A I : Type} (P : Sigma -> Prop)
    (cs : I -> program Sigma A) (Q : A -> Sigma -> Prop) :
    (forall i, Hoare_nrm P (cs i) Q) ->
      Hoare_nrm P (ProgramPO.indexed_union cs) Q := by
  rintro h a s₁ s₂ hp ⟨i, hr⟩
  exact h i a s₁ s₂ hp hr

theorem Hoare_nrm_BW_fix {Sigma A B : Type}
    (f : (A -> program Sigma B) -> A -> program Sigma B)
    (P : A -> Sigma -> Prop) (Q : A -> B -> Sigma -> Prop) (a : A) :
    (forall W : A -> program Sigma B,
      (forall a, Hoare_nrm (P a) (W a) (fun b s => Q a b s)) ->
      forall a, Hoare_nrm (P a) (f W a) (fun b s => Q a b s)) ->
    Hoare_nrm (P a) (BW_fix f a) (fun b s => Q a b s) := by
  intro hstep
  have hiter : forall n a,
      Hoare_nrm (P a) (FP.nat_iter n f (fun _ => ProgramPO.bot) a)
        (fun b s => Q a b s) := by
    intro n
    induction n with
    | zero => intro a; exact Hoare_nrm_bot _ _
    | succ n ih =>
        intro a
        simpa [FP.nat_iter] using
          hstep (FP.nat_iter n f (fun _ => ProgramPO.bot)) ih a
  change Hoare_nrm (P a)
    (ProgramPO.indexed_union (fun n => FP.nat_iter n f (fun _ => ProgramPO.bot) a))
    (fun b s => Q a b s)
  exact Hoare_nrm_indexed_union _ _ _ (fun n => hiter n a)

theorem Hoare_nrm_BW_fix_logicv {Sigma A B C : Type}
    (f : (A -> program Sigma B) -> A -> program Sigma B)
    (P : A -> C -> Sigma -> Prop) (Q : A -> C -> B -> Sigma -> Prop)
    (a : A) (c : C) :
    (forall W : A -> program Sigma B,
      (forall a c, Hoare_nrm (P a c) (W a) (fun b s => Q a c b s)) ->
      forall a c, Hoare_nrm (P a c) (f W a) (fun b s => Q a c b s)) ->
    Hoare_nrm (P a c) (BW_fix f a) (fun b s => Q a c b s) := by
  intro hstep
  have hiter : forall n a c,
      Hoare_nrm (P a c) (FP.nat_iter n f (fun _ => ProgramPO.bot) a)
        (fun b s => Q a c b s) := by
    intro n
    induction n with
    | zero => intro a c; exact Hoare_nrm_bot _ _
    | succ n ih =>
        intro a c
        simpa [FP.nat_iter] using
          hstep (FP.nat_iter n f (fun _ => ProgramPO.bot)) ih a c
  change Hoare_nrm (P a c)
    (ProgramPO.indexed_union (fun n => FP.nat_iter n f (fun _ => ProgramPO.bot) a))
    (fun b s => Q a c b s)
  exact Hoare_nrm_indexed_union _ _ _ (fun n => hiter n a c)

theorem Hoare_nrm_BW_fix_prog {Sigma A : Type}
    (f : program Sigma A -> program Sigma A)
    (P : Sigma -> Prop) (Q : A -> Sigma -> Prop) :
    (forall W, Hoare_nrm P W Q -> Hoare_nrm P (f W) Q) ->
      Hoare_nrm P (BW_fix f) Q := by
  intro hstep
  have hiter : forall n, Hoare_nrm P (FP.nat_iter n f ProgramPO.bot) Q := by
    intro n
    induction n with
    | zero => exact Hoare_nrm_bot P Q
    | succ n ih => simpa [FP.nat_iter] using hstep _ ih
  change Hoare_nrm P (ProgramPO.indexed_union (fun n => FP.nat_iter n f ProgramPO.bot)) Q
  exact Hoare_nrm_indexed_union _ _ _ hiter

theorem Hoare_nrm_BW_fix_logicv_conj {Sigma A B C : Type}
    (f : (A -> program Sigma B) -> A -> program Sigma B)
    (P1 : A -> C -> Sigma -> Prop) (Q1 : A -> C -> B -> Sigma -> Prop)
    (a : A) (c : C) {D : Type}
    (P2 : A -> D -> Sigma -> Prop) (Q2 : A -> D -> B -> Sigma -> Prop) :
    (forall a d, Hoare_nrm (P2 a d) (BW_fix f a) (Q2 a d)) ->
    (forall W : A -> program Sigma B,
      (forall a d, Hoare_nrm (P2 a d) (W a) (Q2 a d)) ->
      (forall a c, Hoare_nrm (P1 a c) (W a) (Q1 a c)) ->
      forall a c, Hoare_nrm (P1 a c) (f W a) (Q1 a c)) ->
    Hoare_nrm (P1 a c) (BW_fix f a) (Q1 a c) := by
  intro hfix2 hstep
  have hiter2 : forall n a d,
      Hoare_nrm (P2 a d) (FP.nat_iter n f (fun _ => ProgramPO.bot) a) (Q2 a d) := by
    intro n a d
    apply Hoare_nrm_progrefine (BW_fix f a)
      (FP.nat_iter n f (fun _ => ProgramPO.bot) a) (P2 a d) (Q2 a d)
    · intro s b s' hn
      exact ⟨n, hn⟩
    · exact hfix2 a d
  have hiter1 : forall n a c,
      Hoare_nrm (P1 a c) (FP.nat_iter n f (fun _ => ProgramPO.bot) a) (Q1 a c) := by
    intro n
    induction n with
    | zero => intro a c; exact Hoare_nrm_bot _ _
    | succ n ih =>
        intro a c
        simpa [FP.nat_iter] using
          hstep (FP.nat_iter n f (fun _ => ProgramPO.bot))
            (hiter2 n) ih a c
  change Hoare_nrm (P1 a c)
    (ProgramPO.indexed_union
      (fun n => FP.nat_iter n f (fun _ => ProgramPO.bot) a)) (Q1 a c)
  exact Hoare_nrm_indexed_union _ _ _ (fun n => hiter1 n a c)

theorem Hoare_BW_fix_nerr {Sigma A B : Type} (f : (A → program Sigma B) → A → program Sigma B)
    (P : A → Sigma → Prop) (Q : A → B → Sigma → Prop) (a : A)
    (h : ∀ W, (∀ a, Hoare_nrm (P a) (W a) (Q a)) → ∀ a, Hoare_nrm (P a) (f W a) (Q a)) :
    Hoare (fun s => P a s ∧ ¬(BW_fix f a).err s) (BW_fix f a) (Q a) :=
  ⟨fun b s t hp => Hoare_nrm_BW_fix f P Q a h b s t hp.1, fun _ hp => hp.2⟩

theorem Hoare_BW_fix_logicv_conj_nerr {Sigma A B C : Type}
    (f : (A → program Sigma B) → A → program Sigma B)
    (P₁ : A → C → Sigma → Prop) (Q₁ : A → C → B → Sigma → Prop)
    (a : A) (c : C) {D : Type} (P₂ : A → D → Sigma → Prop) (Q₂ : A → D → B → Sigma → Prop)
    (h₂ : ∀ a d, Hoare (P₂ a d) (BW_fix f a) (Q₂ a d))
    (step : ∀ W, (∀ a d, Hoare_nrm (P₂ a d) (W a) (Q₂ a d)) →
      (∀ a c, Hoare_nrm (P₁ a c) (W a) (Q₁ a c)) →
      (∀ a d, Hoare_nrm (P₂ a d) (f W a) (Q₂ a d)) →
      ∀ a c, Hoare_nrm (P₁ a c) (f W a) (Q₁ a c)) :
    Hoare (fun s => P₁ a c s ∧ ¬(BW_fix f a).err s) (BW_fix f a) (Q₁ a c) := by
  have iter₂ : ∀ n a d, Hoare_nrm (P₂ a d)
      (FP.nat_iter n f (fun _ => ProgramPO.bot) a) (Q₂ a d) :=
    fun n a d b s t hp hr => (h₂ a d).1 b s t hp ⟨n, hr⟩
  have iter₁ : ∀ n a c, Hoare_nrm (P₁ a c)
      (FP.nat_iter n f (fun _ => ProgramPO.bot) a) (Q₁ a c) := by
    intro n
    induction n with
    | zero => exact fun _ _ => Hoare_nrm_bot _ _
    | succ n ih => exact step _ (iter₂ n) ih (iter₂ (n+1))
  exact ⟨fun b s t hp ⟨n, hr⟩ => iter₁ n a c b s t hp.1 hr, fun _ hp => hp.2⟩

theorem Hoare_nrm_sum {A B Sigma : Type} (P : Sigma -> Prop)
    (c : program Sigma (CntOrBrk A B)) (Q : A -> Sigma -> Prop)
    (R : B -> Sigma -> Prop) :
    Hoare_nrm P (x <- c ;; continue_case x) Q ->
    Hoare_nrm P (x <- c ;; break_case x) R ->
    Hoare_nrm P c (fun x s => match x with
      | .by_continue a => Q a s
      | .by_break b => R b s) := by
  intro hq hr ab s₁ s₂ hp hrun
  cases ab with
  | by_continue a => exact hq a s₁ s₂ hp ⟨.by_continue a, s₂, hrun, rfl, rfl⟩
  | by_break b => exact hr b s₁ s₂ hp ⟨.by_break b, s₂, hrun, rfl, rfl⟩

theorem Hoare_nrm_repeat_break {Sigma A B : Type}
    (f : A -> program Sigma (CntOrBrk A B)) (P : A -> Sigma -> Prop)
    (Q : B -> Sigma -> Prop) :
    (forall a, Hoare_nrm (P a) (f a) (fun ab s => match ab with
      | .by_continue a' => P a' s
      | .by_break b => Q b s)) ->
    forall a, Hoare_nrm (P a) (repeat_break f a) Q := by
  intro hf a
  unfold repeat_break Rec
  apply Hoare_nrm_BW_fix (repeat_break_f f) P (fun _ => Q) a
  intro W hW a0
  unfold repeat_break_f
  apply Hoare_nrm_bind (P a0)
    (fun ab s => match ab with
      | .by_continue a' => P a' s
      | .by_break b => Q b s)
    Q (f a0)
  · exact hf a0
  · intro ab
    cases ab with
    | by_continue a' => exact hW a'
    | by_break b => exact Hoare_nrm_ret (Q b) b Q (fun _ => id)

theorem Hoare_nrm_repeat_break' {Sigma A B : Type}
    (body : A -> program Sigma (CntOrBrk A B)) (P : A -> Sigma -> Prop)
    (Q : B -> Sigma -> Prop) :
    (forall a, Hoare_nrm (P a) (x <- body a ;; continue_case x) P) ->
    (forall a, Hoare_nrm (P a) (x <- body a ;; break_case x) Q) ->
    forall a, Hoare_nrm (P a) (repeat_break body a) Q := by
  intro hc hb
  apply Hoare_nrm_repeat_break body P Q
  intro a
  exact Hoare_nrm_sum (P a) (body a) P Q (hc a) (hb a)

theorem Hoare_nrm_repeat_break_noin {Sigma B : Type}
    (body : program Sigma (CntOrBrk Unit B)) (P : Sigma -> Prop)
    (Q : B -> Sigma -> Prop) :
    Hoare_nrm P body (fun ab s => match ab with
      | .by_continue _ => P s
      | .by_break b => Q b s) ->
    Hoare_nrm P (repeat_break_noin body) Q := by
  intro hb
  unfold repeat_break_noin Rec
  apply Hoare_nrm_BW_fix_prog (repeat_break_f_noinput body) P Q
  intro W hW
  unfold repeat_break_f_noinput
  apply Hoare_nrm_bind P
    (fun ab s => match ab with
      | .by_continue _ => P s
      | .by_break b => Q b s)
    Q body
  · exact hb
  · intro ab
    cases ab with
    | by_continue _ => exact hW
    | by_break b => exact Hoare_nrm_ret (Q b) b Q (fun _ => id)

theorem Hoare_nrm_whileP {Sigma : Type} (cond : Sigma -> Prop)
    (body : program Sigma Unit) (P : Sigma -> Prop) :
    Hoare_nrm (fun s => P s /\ cond s) body (fun _ s => P s) ->
      Hoare_nrm P (whileP cond body) (fun _ s => P s /\ Not (cond s)) := by
  intro hbody
  unfold whileP Rec
  apply Hoare_nrm_BW_fix_prog (whileP_f cond body) P
    (fun _ s => P s /\ Not (cond s))
  intro W hW
  unfold whileP_f
  apply Hoare_nrm_choice
  · apply Hoare_nrm_assumeS_bind
    apply Hoare_nrm_bind (fun s => P s /\ cond s) (fun _ s => P s)
      (fun _ s => P s /\ Not (cond s)) body
    · exact hbody
    · intro _; exact hW
  · apply Hoare_nrm_assumeS_bind
    exact Hoare_nrm_ret (fun s => P s /\ Not (cond s)) ()
      (fun _ s => P s /\ Not (cond s)) (fun _ => id)

theorem Hoare_nrm_while {Sigma : Type} (cond : program Sigma Bool)
    (body : program Sigma Unit) (P : Sigma -> Prop) :
    Hoare_nrm P cond (fun _ s => P s) ->
    Hoare_nrm P body (fun _ s => P s) ->
      Hoare_nrm P («while» cond body) (fun _ s => P s) := by
  intro hcond hbody
  unfold «while» Rec
  apply Hoare_nrm_BW_fix_prog (while_f cond body) P (fun _ s => P s)
  intro W hW
  unfold while_f
  apply Hoare_nrm_bind P (fun _ s => P s) (fun _ s => P s) cond
  · exact hcond
  · intro b
    cases b
    · exact Hoare_nrm_ret P () (fun _ s => P s) (fun _ => id)
    · apply Hoare_nrm_bind P (fun _ s => P s) (fun _ s => P s) body
      · exact hbody
      · intro _; exact hW

theorem Hoare_nrm_whileret {Sigma A : Type}
    (cond : A -> program Sigma Bool) (body : A -> program Sigma A)
    (P : A -> Sigma -> Prop) (a : A) :
    (forall a, Hoare_nrm (P a) (cond a) (fun _ s => P a s)) ->
    (forall a, Hoare_nrm (P a) (body a) P) ->
      Hoare_nrm (P a) (whileret cond body a) P := by
  intro hcond hbody
  unfold whileret Rec
  apply Hoare_nrm_BW_fix (whileret_f cond body) P (fun _ => P) a
  intro W hW a0
  unfold whileret_f
  apply Hoare_nrm_bind (P a0) (fun _ s => P a0 s) P (cond a0)
  · exact hcond a0
  · intro b
    cases b
    · exact Hoare_nrm_ret (P a0) a0 P (fun _ => id)
    · apply Hoare_nrm_bind (P a0) P P (body a0)
      · exact hbody a0
      · exact hW

theorem Hoare_nrm_whileretP {Sigma A : Type}
    (cond : A -> Sigma -> Prop) (body : A -> program Sigma A)
    (P : A -> Sigma -> Prop) (a : A) :
    (forall a, Hoare_nrm (fun s => cond a s /\ P a s) (body a) P) ->
      Hoare_nrm (P a) (whileretP cond body a)
        (fun a s => P a s /\ Not (cond a s)) := by
  intro hbody
  unfold whileretP Rec
  apply Hoare_nrm_BW_fix (whileretP_f cond body) P
    (fun _ b s => P b s /\ Not (cond b s)) a
  intro W hW a0
  unfold whileretP_f
  apply Hoare_nrm_choice
  · apply Hoare_nrm_assumeS_bind
    apply Hoare_nrm_bind (fun s => P a0 s /\ cond a0 s) P
      (fun b s => P b s /\ Not (cond b s)) (body a0)
    · exact Hoare_nrm_cons_pre (fun s => cond a0 s /\ P a0 s)
        (fun s => P a0 s /\ cond a0 s) (body a0) P
        (fun _ h => ⟨h.2, h.1⟩) (hbody a0)
    · exact hW
  · apply Hoare_nrm_assumeS_bind
    exact Hoare_nrm_ret (fun s => P a0 s /\ Not (cond a0 s)) a0
      (fun b s => P b s /\ Not (cond b s)) (fun _ => id)

theorem Hoare_nrm_repeat_break_noin' {Sigma B : Type}
    (body : program Sigma (CntOrBrk Unit B)) (P : Sigma → Prop) (Q : B → Sigma → Prop)
    (hc : Hoare_nrm P (x <- body ;; continue_case x) (fun _ => P))
    (hb : Hoare_nrm P (x <- body ;; break_case x) Q) : Hoare_nrm P (repeat_break_noin body) Q := by
  apply Hoare_nrm_repeat_break_noin
  intro ab s t hp hr
  have h := Hoare_nrm_sum P body (fun _ => P) Q hc hb ab s t hp hr
  cases ab with
  | by_continue u => cases u; exact h
  | by_break b => exact h

private theorem nrm_bind_assoc_tactic_rule {A B C Sigma : Type}
    (P : Sigma -> Prop) (c0 : program Sigma A)
    (c1 : A -> program Sigma B) (c2 : B -> program Sigma C)
    (Q : C -> Sigma -> Prop) :
    Hoare_nrm P (MonadErr.bind c0 (fun a => MonadErr.bind (c1 a) c2)) Q ->
      Hoare_nrm P (MonadErr.bind (MonadErr.bind c0 c1) c2) Q := by
  intro h
  exact Hoare_nrm_proequiv _ _ P Q
    (AUXLib.Equivalence.symm _ _ (bind_assoc c0 c1 c2)) h

private theorem nrm_bind_choice_tactic_rule {A B Sigma : Type}
    (P : Sigma -> Prop) (c0 c1 : program Sigma A)
    (c2 : A -> program Sigma B) (Q : B -> Sigma -> Prop) :
    Hoare_nrm P (MonadErr.bind c0 c2) Q ->
    Hoare_nrm P (MonadErr.bind c1 c2) Q ->
      Hoare_nrm P (MonadErr.bind (choice c0 c1) c2) Q := by
  intro h0 h1
  have hchoice := Hoare_nrm_choice P
    (MonadErr.bind c0 c2) (MonadErr.bind c1 c2) Q h0 h1
  exact Hoare_nrm_proequiv _ _ P Q
    (AUXLib.Equivalence.symm _ _ (bind_choice_equiv c0 c1 c2)) hchoice

private theorem nrm_bind_ret_l_tactic_rule {A B Sigma : Type}
    (P : Sigma -> Prop) (a : A) (c : A -> program Sigma B)
    (Q : B -> Sigma -> Prop) :
    Hoare_nrm P (c a) Q -> Hoare_nrm P (MonadErr.bind (MonadErr.ret a) c) Q := by
  intro h
  exact Hoare_nrm_proequiv _ _ P Q
    (AUXLib.Equivalence.symm _ _ (bind_ret_l a c)) h

syntax "hoare_nrm_step" : tactic
syntax "hoare_nrm_auto" : tactic
syntax "hoare_nrm_conj" : tactic

namespace PartialHoareTactic
open Lean Meta Elab Tactic

-- Ltac intros stops when the residual target is the named triple.
private partial def introsVisible : TacticM Unit := withMainContext do
  if (← instantiateMVars (← getMainTarget)).headBeta.consumeMData.isForall then
    evalTactic (← `(tactic| intro))
    introsVisible

elab "partial_intros_visible" : tactic => introsVisible

-- Keep the intermediate predicate as a unification variable, like Coq eapply.
private def applyRule (n : Syntax) : TacticM Unit := withMainContext do
  let rule ← mkConstWithFreshMVarLevels (← resolveGlobalConstNoOverload n)
  liftMetaTactic fun g => g.apply rule { newGoals := .nonDependentOnly }

elab "partial_eapply " n:ident : tactic => applyRule n

-- Branch tactics can leave obligations. Apply the supplied triple first when its
-- type determines a predicate used by the other branch.
elab "partial_branches " rev:("reverse ")? n:ident " with " lhs:tactic " and " rhs:tactic : tactic =>
  focus do
    applyRule n
    let [l, r] ← getUnsolvedGoals | throwError "expected two premises"
    let runBranch (g : MVarId) (t : Syntax) : TacticM (List MVarId) := do
      setGoals [g]
      evalTactic t
      getUnsolvedGoals
    if rev.isSome then
      let right ← runBranch r rhs
      let left ← runBranch l lhs
      setGoals (left ++ right)
    else
      let left ← runBranch l lhs
      let right ← runBranch r rhs
      setGoals (left ++ right)

macro "hoare_nrm_bind " h:term:max : tactic => `(tactic|
  partial_branches Hoare_nrm_bind with (apply $h <;> partial_intros_visible)
    and partial_intros_visible)

-- Coq's [intros _] clears its binder, so it fails if the continuation needs it.
macro "hoare_nrm_bind' " h:term:max : tactic => `(tactic|
  partial_branches Hoare_nrm_bind with (apply $h <;> (try dsimp only) <;> (intro u; clear u))
    and ((try dsimp only); intro u; clear u))

private def head (e : Expr) : Name := e.headBeta.consumeMData.getAppFn.constName
private def isBind (n : Name) : Bool := n == ``MonadLib.bind || n == ``MonadErr.bind
private def isRet (n : Name) : Bool := n == ``MonadLib.ret || n == ``MonadErr.ret

private def tripleArgs : TacticM (Array Expr) := do
  let e := (← instantiateMVars (← getMainTarget)).consumeMData
  unless head e == ``Hoare_nrm do throwError "expected a Hoare_nrm goal"
  return e.getAppArgs

private def isConj (e : Expr) : Bool := Id.run do
  let .lam _ _ body _ := e.consumeMData | return false
  let .lam _ _ inner _ := body.consumeMData | return false
  return head inner == ``And

private def splitConjunction : TacticM Unit := withMainContext do
  let args ← tripleArgs
  if isConj args.back! then
    evalTactic (← `(tactic| apply Hoare_nrm_conj <;> hoare_nrm_conj))
  else
    evalTactic (← `(tactic| partial_eapply Hoare_nrm_cons_pre))

private def step (automatic : Bool) : TacticM Unit := withMainContext do
  let args ← tripleArgs
  let program := args[args.size - 2]!.headBeta.consumeMData
  let program := (← reduceRecMatcher? program).getD program |>.headBeta.consumeMData
  let name := head program
  let mut again := automatic
  if isBind name then
    let operands := program.getAppArgs
    let src := operands[operands.size - 2]!.headBeta.consumeMData
    let srcName := head src
    if isBind srcName then
      evalTactic (← `(tactic| apply nrm_bind_assoc_tactic_rule))
      again := true
    else if srcName == ``choice then
      evalTactic (← `(tactic| apply nrm_bind_choice_tactic_rule))
      -- Source rewrites to a choice and then splits it.
    else if isRet srcName then
      evalTactic (← `(tactic| apply nrm_bind_ret_l_tactic_rule))
    else if srcName == ``testPure then
      evalTactic (← `(tactic| apply Hoare_nrm_assume_bind; partial_intros_visible))
    else if srcName == ``test then
      evalTactic (← `(tactic| apply Hoare_nrm_assumeS_bind))
    else if srcName == ``assert then
      if automatic then
        evalTactic (← `(tactic| first
          | hoare_nrm_bind' Hoare_nrm_assert
          | (apply Hoare_nrm_assert_bind; partial_intros_visible)))
      else evalTactic (← `(tactic| apply Hoare_nrm_assert_bind; partial_intros_visible))
    else if automatic && srcName == ``assertS then
      evalTactic (← `(tactic| hoare_nrm_bind' Hoare_nrm_assertS))
    else
      -- Coq [apply Hoare_nrm_bind] fails for an uninferable intermediate post.
      throwError "the intermediate postcondition cannot be inferred"
  else if name == ``choice then
    evalTactic (← `(tactic| apply Hoare_nrm_choice))
  else if isRet name then
    evalTactic (← `(tactic| apply Hoare_nrm_ret; partial_intros_visible))
    again := false
  else if name == ``continue_case || name == ``break_case then
    let tag := head program.getAppArgs.back!
    if name == ``continue_case && tag == ``CntOrBrk.by_continue then
      evalTactic (← `(tactic| apply Hoare_nrm_cnt_cnt; partial_intros_visible))
    else if name == ``continue_case && tag == ``CntOrBrk.by_break then
      evalTactic (← `(tactic| apply Hoare_nrm_cnt_brk))
    else if name == ``break_case && tag == ``CntOrBrk.by_continue then
      evalTactic (← `(tactic| apply Hoare_nrm_brk_cnt))
    else if name == ``break_case && tag == ``CntOrBrk.by_break then
      evalTactic (← `(tactic| apply Hoare_nrm_brk_brk; partial_intros_visible))
    else throwError "expected a constructor"
    again := false
  else if name == ``ite || name == ``dite then
    -- A source conditional is a match; Lean may elaborate it as an if instead.
    let cond ← Term.exprToSyntax program.getAppArgs[1]!
    evalTactic (← `(tactic| by_cases h : $cond <;> simp only [h, if_pos, if_neg, dif_pos, dif_neg]))
    if !automatic then
      evalTactic (← `(tactic| all_goals hoare_nrm_step))
    again := automatic
  else if let some m ← matchMatcherApp? program (alsoCasesOn := true) then
    let some d := m.discrs[0]? | throwError "expected a match discriminant"
    let stx ← Term.exprToSyntax d
    evalTactic (← `(tactic| cases ($stx)))
    if !automatic then
      evalTactic (← `(tactic| all_goals hoare_nrm_step))
    again := automatic
  else throwError "unsupported Hoare_nrm program"
  if again then
    if automatic then evalTactic (← `(tactic| all_goals try hoare_nrm_auto))
    else evalTactic (← `(tactic| all_goals try hoare_nrm_step))
  -- Rocq's final auto also applies local universally quantified lemmas.
  evalTactic (← `(tactic| all_goals try (first | assumption | trivial | rfl | solve_by_elim)))

elab_rules : tactic
  | `(tactic| hoare_nrm_conj) => splitConjunction
  | `(tactic| hoare_nrm_step) => do
      evalTactic (← `(tactic| try unfold MonadLib.continue; try unfold MonadLib.break))
      step false
  | `(tactic| hoare_nrm_auto) => do
      evalTactic (← `(tactic| try unfold MonadLib.continue; try unfold MonadLib.break))
      step true

elab "stateless_nrm_intros" : tactic => withMainContext do
  if let some args ← observing? tripleArgs then
    let pre ← whnf args[args.size - 3]!
    if let .lam _ _ body _ := pre.consumeMData then
      if !body.hasLooseBVars then
        evalTactic (← `(tactic| apply Hoare_nrm_stateless))
      else if body.consumeMData.isAppOfArity ``And 2 &&
          !body.consumeMData.appArg!.hasLooseBVars then
        evalTactic (← `(tactic| apply Hoare_nrm_stateless'))
  introsVisible

end PartialHoareTactic

macro "hoare_nrm_auto_s" : tactic => `(tactic| hoare_nrm_auto)

macro "hoare_nrm_intros" : tactic => `(tactic| (apply Hoare_nrm_pre_ex; partial_intros_visible))

macro "monad_nrm_equiv" : tactic => `(tactic|
  (try unfold continue_case; try unfold break_case
   first | monad_equiv | repeat (err_prog_nf; apply bind_equiv <;> try assumption <;> intro_bound)))

macro "hoare_nrm_apply " h:term:max : tactic => `(tactic|
  partial_branches reverse Hoare_nrm_proequiv with monad_nrm_equiv and (apply $h <;> try solve | simp_all))

macro "hoare_nrm_cons_pre " h:term:max : tactic => `(tactic|
  partial_branches reverse Hoare_nrm_cons_pre with (try solve | simp_all) and (apply $h))

macro "hoare_nrm_cons_post " h:term:max : tactic => `(tactic|
  partial_branches reverse Hoare_nrm_cons_post with (try solve | simp_all) and (apply $h))

macro "hoare_nrm_cons " h:term:max : tactic => `(tactic|
  partial_branches reverse Hoare_nrm_cons_pre with (try solve | simp_all) and (hoare_nrm_cons_post $h))

end MonadLib
