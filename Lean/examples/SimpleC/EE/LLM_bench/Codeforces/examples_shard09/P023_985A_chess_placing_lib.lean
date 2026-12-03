import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib
open AUXLib
def PieceMove (n:Int) (a b:List Int):Prop:=∃i d,(0 ≤ i ∧ i < Zlength a) ∧ (d = -1 ∨ d=1) ∧
  (1 ≤ Znth i a 0+d ∧ Znth i a 0+d ≤ n) ∧ Znth i a 0+d ∉ a ∧ b=replace_Znth i (Znth i a 0+d) a
def SameColor (p:List Int):Prop:=(Forall (fun x=>x%2=0) p) ∨ (Forall (fun x=>x%2≠0) p)
def CanPlaceIn (n moves:Int) (start:List Int):Prop:=∃states:List (List Int),
  Zlength states=moves+1 ∧ Znth 0 states []=start ∧
  (∀i,0 ≤ i ∧ i < moves → PieceMove n (Znth i states []) (Znth (i+1) states [])) ∧ SameColor (Znth moves states [])
def Pre (n:Int) (p:List Int):Prop:=n%2=0 ∧ p.Nodup
def Spec (n:Int) (p:List Int) (out:Int):Prop:=(0 ≤ out ∧ CanPlaceIn n out p) ∧ ∀d,0 ≤ d ∧ CanPlaceIn n d p → out ≤ d
def OddTarget (i:Int):Int:=2*i+1
def EvenTarget (i:Int):Int:=2*i+2
noncomputable def ChessCostPrefix (s:List Int) (done odd even:Int):Prop:=
  odd=SumLib.sum (fun i:Int=>0 ≤ i ∧ i < done) (fun i=>|Znth i s 0-OddTarget i|) ∧
  even=SumLib.sum (fun i:Int=>0 ≤ i ∧ i < done) (fun i=>|Znth i s 0-EvenTarget i|)
def Targets (first:Int):Nat → List Int
  | 0=>[]
  | k+1=>first::Targets (first+2) k
def Cost : List Int → List Int → Int
  | x::xs,y::ys=>|x-y|+Cost xs ys
  | _,_=>0
inductive Moves (n:Int):Nat → List Int → List Int → Prop
  | refl (a):Moves n 0 a a
  | step {k a b c}:PieceMove n a b → Moves n k b c → Moves n (k+1) a c

theorem replace_set {A:Type} (xs:List A) (k:Nat) (v:A):replace_nth k xs v=xs.set k v := by
  induction xs generalizing k with
  | nil=>cases k <;> rfl
  | cons x xs ih=>cases k with
    | zero=>rfl
    | succ k=>exact congrArg (List.cons x) (ih k)
theorem replace_nat {A:Type} (xs:List A) (k:Nat) (v:A):replace_Znth (k:Int) v xs=xs.set k v := by
  exact replace_set xs k v
theorem read_nat {A:Type} (xs:List A) (k:Nat) (d:A) (hk:k < xs.length):Znth (k:Int) xs d=((xs[k])) := by
  change xs.getD k d=((xs[k]))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
theorem move_iff (n:Int) (a b:List Int):PieceMove n a b ↔ ∃k:Nat,∃hk:k < a.length,∃d,
  (d = -1 ∨ d=1) ∧ (1 ≤ ((a[k])) + d ∧ ((a[k])) + d ≤ n) ∧ ((a[k])) + d ∉ a ∧ b=a.set k (((a[k])) + d) := by
  constructor
  · rintro ⟨i,d,hi,hd,hb,hf,rfl⟩
    have hk:i.toNat < a.length:=by change 0 ≤ i ∧ i < (a.length:Int) at hi;omega
    have he:(i.toNat:Int)=i:=by omega
    have hv:Znth i a 0=((a[i.toNat])) :=by change a.getD i.toNat 0=_;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk];rfl
    refine ⟨i.toNat,hk,d,hd,by simpa only[hv] using hb,by simpa only[hv] using hf,?_⟩
    rw[hv];exact replace_set a i.toNat _
  · rintro ⟨k,hk,d,hd,hb,hf,rfl⟩
    refine ⟨k,d,⟨by omega,by change (k:Int) < (a.length:Int);omega⟩,hd,?_,?_,?_⟩
    · simpa only[read_nat a k 0 hk] using hb
    · simpa only[read_nat a k 0 hk] using hf
    · rw[replace_nat,read_nat a k 0 hk]
theorem move_length {n a b} (h:PieceMove n a b):b.length=a.length := by
  obtain ⟨k,hk,d,hd,hb,hf,rfl⟩:=(move_iff n a b).mp h
  exact List.length_set
theorem move_bounds {n a b} (h:PieceMove n a b) (ha:∀x∈a,1 ≤ x ∧ x ≤ n):∀x∈b,1 ≤ x ∧ x ≤ n := by
  obtain ⟨k,hk,d,hd,hb,hf,rfl⟩:=(move_iff n a b).mp h
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with he|he
  · exact ha x he
  · subst x;exact hb
theorem move_nodup {n a b} (h:PieceMove n a b) (ha:a.Nodup):b.Nodup := by
  obtain ⟨k,hk,d,hd,hb,hf,rfl⟩:=(move_iff n a b).mp h
  exact ha.set hf
theorem move_transport {n a b base} (hm:PieceMove n a b) (hp:base.Perm a):
    ∃base',PieceMove n base base' ∧ base'.Perm b := by
  obtain ⟨k,hk,d,hd,hb,hf,rfl⟩:=(move_iff n a b).mp hm
  have hx:((a[k])) ∈ base:=hp.mem_iff.mpr (List.getElem_mem hk)
  obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp hx
  have her:base.eraseIdx j |>.Perm (a.eraseIdx k):=
    hp.eraseIdx_of_getElem?_eq (by rw[List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,he])
  refine ⟨base.set j (((base[j])) + d),(move_iff n base _).mpr ⟨j,hj,d,hd,by simpa only[he] using hb,?_,rfl⟩,?_⟩
  · intro hh;apply hf;rw[←he];exact hp.mem_iff.mp hh
  · exact (List.set_perm_cons_eraseIdx hj _).trans ((List.Perm.cons _ her).trans (by rw[he];exact (List.set_perm_cons_eraseIdx hk _).symm))

theorem targets_length (f:Int) (k:Nat):(Targets f k).length=k := by
  induction k generalizing f with
  | zero=>rfl
  | succ k ih=>simp only[Targets,List.length_cons,ih]
theorem targets_mem (f:Int) (k:Nat) (x:Int):x∈Targets f k ↔ ∃j:Int,(0 ≤ j ∧ j < k) ∧ x=f+2*j := by
  induction k generalizing f with
  | zero=>simp only[Targets,List.not_mem_nil,false_iff];rintro ⟨j,hj,he⟩;omega
  | succ k ih=>
    simp only[Targets,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨j,hj,he⟩)
      · exact ⟨0,by omega,by ring⟩
      · exact ⟨j+1,by omega,by omega⟩
    · rintro ⟨j,hj,he⟩
      by_cases hj0:j=0
      · left;omega
      · right;exact ⟨j-1,by omega,by omega⟩
theorem targets_bounds (f n:Int) (k:Nat) (hf:1 ≤ f) (hn:f+2*k ≤ n+2):∀x∈Targets f k,1 ≤ x ∧ x ≤ n := by
  intro x hx;obtain ⟨j,hj,he⟩:=(targets_mem f k x).mp hx;omega
theorem targets_color (f:Int) (k:Nat):SameColor (Targets f k) := by
  by_cases hf:f%2=0
  · left;apply Forall.iff_forall_mem.mpr;intro x hx
    obtain ⟨j,hj,he⟩:=(targets_mem f k x).mp hx;omega
  · right;apply Forall.iff_forall_mem.mpr;intro x hx
    obtain ⟨j,hj,he⟩:=(targets_mem f k x).mp hx;omega
theorem cost_nonnegative (a b:List Int):0 ≤ Cost a b := by
  induction a generalizing b with
  | nil=>rfl
  | cons x xs ih=>cases b with
    | nil=>rfl
    | cons y ys=>exact add_nonneg (abs_nonneg _) (ih ys)
theorem cost_self (a:List Int):Cost a a=0 := by
  induction a with
  | nil=>rfl
  | cons x xs ih=>simp only[Cost,sub_self,abs_zero,zero_add,ih]
theorem cost_zero (a b:List Int) (hl:a.length=b.length) (hc:Cost a b=0):a=b := by
  induction a generalizing b with
  | nil=>cases b with
    | nil=>rfl
    | cons y ys=>simp only[List.length_nil,List.length_cons] at hl;omega
  | cons x xs ih=>cases b with
    | nil=>simp only[List.length_cons,List.length_nil] at hl;omega
    | cons y ys=>
      have hn:=cost_nonnegative xs ys
      have ha:=abs_nonneg (x-y)
      change |x-y|+Cost xs ys=0 at hc
      have he:|x-y|=0:=by omega
      have he':x=y:=sub_eq_zero.mp (abs_eq_zero.mp he)
      exact congrArg₂ List.cons he' (ih ys (by simpa only[List.length_cons,Nat.succ.injEq] using hl) (by omega))
theorem inc_pairwise (a:List Int):mono_inc a ↔ a.Pairwise (· < ·) := by
  induction a with
  | nil=>exact ⟨fun _=>by constructor,fun _=>mono_inc_nil⟩
  | cons x xs ih=>rw[mono_inc_cons,List.pairwise_cons,Forall.iff_forall_mem,ih]
theorem nondec_nodup_inc (a:List Int) (hm:mono_nondec a) (hn:a.Nodup):mono_inc a := by
  induction a with
  | nil=>exact mono_inc_nil
  | cons x xs ih=>
    obtain ⟨hh,ht⟩:=(mono_nondec_cons x xs).mp hm
    obtain ⟨hx,hn⟩:=List.nodup_cons.mp hn
    apply (mono_inc_cons x xs).mpr
    refine ⟨Forall.iff_forall_mem.mpr (fun y hy=>?_),ih ht hn⟩
    have hle:=hh.mem hy
    have hne:x≠y:=fun he=>hx (he ▸ hy)
    omega
theorem move_inc {n a b} (hm:PieceMove n a b) (hs:mono_inc a):mono_inc b := by
  obtain ⟨k,hk,d,hd,hb,hf,rfl⟩:=(move_iff n a b).mp hm
  apply (inc_pairwise _).mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hi':i < a.length:=by simpa only[List.length_set] using hi
  have hj':j < a.length:=by simpa only[List.length_set] using hj
  have hh:=List.pairwise_iff_getElem.mp ((inc_pairwise a).mp hs) i j hi' hj' hij
  rw[List.getElem_set,List.getElem_set]
  by_cases hki:k=i
  · subst i
    rw[if_pos rfl,if_neg (by omega)]
    have hne:((a[k])) + d≠((a[j])):=fun he=>hf (he ▸ List.getElem_mem hj')
    rcases hd with rfl|rfl <;> omega
  · rw[if_neg hki]
    by_cases hkj:k=j
    · subst j
      rw[if_pos rfl]
      have hne:((a[k])) + d≠((a[i])):=fun he=>hf (he ▸ List.getElem_mem hi')
      rcases hd with rfl|rfl <;> omega
    · rw[if_neg hkj];exact hh
theorem cost_step (a t:List Int) (k:Nat) (d:Int) (hk:k < a.length) (hl:a.length=t.length)
    (hd:d = -1 ∨ d=1):Cost a t ≤ Cost (a.set k (((a[k])) + d)) t+1 := by
  induction a generalizing k t with
  | nil=>simp only[List.length_nil] at hk;omega
  | cons x xs ih=>cases t with
    | nil=>simp only[List.length_nil,List.length_cons] at hl;omega
    | cons y ys=>cases k with
      | zero=>
        change |x-y|+Cost xs ys ≤ |x+d-y|+Cost xs ys+1
        have h:=abs_add_le (x+d-y) (-d)
        have he:x+d-y+-d=x-y:=by ring
        rw[he] at h
        rcases hd with rfl|rfl <;> norm_num only at h <;> omega
      | succ k=>
        have h:=ih ys k (by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hk)
          (by simpa only[List.length_cons,Nat.succ.injEq] using hl)
        have hkt:k < xs.length:=by simp only[List.length_cons] at hk;omega
        change |x-y|+Cost xs ys ≤ |x-y|+Cost (xs.set k ((xs[k]) + d)) ys+1
        omega
theorem moves_length {n k a b} (h:Moves n k a b):b.length=a.length := by
  induction h with
  | refl=>rfl
  | step h _ ih=>rw[ih,move_length h]
theorem moves_bounds {n k a b} (h:Moves n k a b) (ha:∀x∈a,1 ≤ x ∧ x ≤ n):∀x∈b,1 ≤ x ∧ x ≤ n := by
  induction h with
  | refl=>exact ha
  | step hm _ ih=>exact ih (move_bounds hm ha)
theorem moves_inc {n k a b} (h:Moves n k a b) (ha:mono_inc a):mono_inc b := by
  induction h with
  | refl=>exact ha
  | step hm _ ih=>exact ih (move_inc hm ha)
theorem moves_transport {n k a b base} (h:Moves n k a b) (hp:base.Perm a):∃base',Moves n k base base' ∧ base'.Perm b := by
  induction h generalizing base with
  | refl a=>exact ⟨base,Moves.refl base,hp⟩
  | step hm _ ih=>
    obtain ⟨base1,h1,hp1⟩:=move_transport hm hp
    obtain ⟨base2,h2,hp2⟩:=ih hp1
    exact ⟨base2,Moves.step h1 h2,hp2⟩
theorem moves_cost {n k a b} (h:Moves n k a b) (t:List Int) (hl:a.length=t.length):Cost a t ≤ Cost b t+k := by
  induction h with
  | refl=>omega
  | step hm _ ih=>
    have hlb:=move_length hm
    have hh:=ih (by omega)
    obtain ⟨j,hj,d,hd,hb,hf,rfl⟩:=(move_iff _ _ _).mp hm
    have hc:=cost_step _ t j d hj hl hd
    omega
theorem color_perm {a b} (h:a.Perm b) (hc:SameColor a):SameColor b := by
  rcases hc with he|ho
  · left;apply Forall.iff_forall_mem.mpr;intro x hx;exact he.mem (h.mem_iff.mpr hx)
  · right;apply Forall.iff_forall_mem.mpr;intro x hx;exact ho.mem (h.mem_iff.mpr hx)
theorem move_head (n x d:Int) (xs:List Int) (hd:d = -1 ∨ d=1)
    (hb:1 ≤ x+d ∧ x+d ≤ n) (hf:x+d ∉ x::xs):PieceMove n (x::xs) ((x+d)::xs) :=
  (move_iff n _ _).mpr ⟨0,by simp only[List.length_cons];omega,d,hd,hb,hf,rfl⟩
theorem move_cons {n x a b} (h:PieceMove n a b) (hb:∀y∈b,x < y):PieceMove n (x::a) (x::b) := by
  obtain ⟨k,hk,d,hd,hv,hf,rfl⟩:=(move_iff n a b).mp h
  refine (move_iff n _ _).mpr ⟨k+1,by simp only[List.length_cons];omega,d,hd,hv,?_,rfl⟩
  change ((a[k])) + d ∉ x::a
  intro hh
  rcases List.mem_cons.mp hh with he|he
  · have hb':x < ((a[k])) + d:=hb _ (List.mem_set hk _);omega
  · exact hf he
theorem step_toward (k:Nat) (s:List Int) (f n lo:Int) (hl:s.length=k) (hs:mono_inc s)
    (hb:∀x∈s,lo ≤ x ∧ x ≤ n) (hlo:1 ≤ lo) (hf:lo ≤ f) (hn:f+2*k ≤ n+2)
    (hne:s≠Targets f k):∃s',PieceMove n s s' ∧ mono_inc s' ∧ (∀x∈s',lo ≤ x ∧ x ≤ n) ∧ Cost s' (Targets f k)=Cost s (Targets f k)-1 := by
  induction k generalizing s f lo with
  | zero=>have he:s=[]:=List.length_eq_zero_iff.mp hl;subst s;exact False.elim (hne rfl)
  | succ k ih=>
    cases s with
    | nil=>simp only[List.length_nil] at hl;omega
    | cons x xs=>
      have hlt:xs.length=k:=by simpa only[List.length_cons,Nat.succ.injEq] using hl
      obtain ⟨hx,hxs⟩:=(mono_inc_cons x xs).mp hs
      have hxb:=hb x List.mem_cons_self
      have htb:∀y∈xs,x+1 ≤ y ∧ y ≤ n:=by
        intro y hy;have h1:=hx.mem hy;have h2:=hb y (List.mem_cons_of_mem x hy);omega
      have hfn:f ≤ n:=by omega
      by_cases hright:x < f ∧ x+1 ∉ xs
      · have fresh:x+1 ∉ x::xs:=by simp only[List.mem_cons];intro hh;rcases hh with hh|hh;omega;exact hright.2 hh
        have hm:=move_head n x 1 xs (Or.inr rfl) (by omega) fresh
        refine ⟨(x+1)::xs,hm,move_inc hm hs,?_,?_⟩
        · intro y hy;rcases List.mem_cons.mp hy with rfl|hy
          · omega
          · exact hb y (List.mem_cons_of_mem x hy)
        · change |x+1-f|+Cost xs (Targets (f+2) k)=|x-f|+Cost xs (Targets (f+2) k)-1
          rw[abs_of_nonpos (by omega),abs_of_nonpos (by omega)];omega
      · by_cases hleft:f < x
        · have fresh:x+(-1) ∉ x::xs:=by
            intro hh;rcases List.mem_cons.mp hh with hh|hh
            · omega
            · have hh':=hx.mem hh;omega
          have hm:=move_head n x (-1) xs (Or.inl rfl) (by omega) fresh
          refine ⟨(x+(-1))::xs,hm,move_inc hm hs,?_,?_⟩
          · intro y hy;rcases List.mem_cons.mp hy with rfl|hy
            · omega
            · exact hb y (List.mem_cons_of_mem x hy)
          · change |x+(-1)-f|+Cost xs (Targets (f+2) k)=|x-f|+Cost xs (Targets (f+2) k)-1
            rw[abs_of_nonneg (by omega),abs_of_nonneg (by omega)];omega
        · have hxle:x ≤ f:=by omega
          have htail:xs≠Targets (f+2) k:=by
            intro he
            by_cases hxf:x=f
            · apply hne;subst x;exact congrArg (List.cons f) he
            · have hmem:x+1∈xs:=by by_contra hh;exact hright ⟨by omega,hh⟩
              rw[he] at hmem
              obtain ⟨j,hj,hjv⟩:=(targets_mem (f+2) k (x+1)).mp hmem;omega
          obtain ⟨ys,hm,hi,hbs,hc⟩:=ih xs (f+2) (x+1) hlt hxs htb (by omega) (by omega) (by omega) htail
          refine ⟨x::ys,move_cons hm (fun y hy=>by have hh:=hbs y hy;omega),?_,?_,?_⟩
          · apply (mono_inc_cons x ys).mpr;exact ⟨Forall.iff_forall_mem.mpr (fun y hy=>by have hh:=hbs y hy;omega),hi⟩
          · intro y hy;rcases List.mem_cons.mp hy with rfl|hy
            · exact hxb
            · have hh:=hbs y hy;omega
          · change |x-f|+Cost ys (Targets (f+2) k)=|x-f|+Cost xs (Targets (f+2) k)-1;omega
theorem reach_targets (fuel k:Nat) (s:List Int) (f n lo:Int) (hl:s.length=k) (hs:mono_inc s)
    (hb:∀x∈s,lo ≤ x ∧ x ≤ n) (hlo:1 ≤ lo) (hf:lo ≤ f) (hn:f+2*k ≤ n+2)
    (hcost:Cost s (Targets f k)=fuel):Moves n fuel s (Targets f k) := by
  induction fuel generalizing s with
  | zero=>have he:=cost_zero s (Targets f k) (by rw[targets_length];exact hl) hcost;subst s;exact Moves.refl _
  | succ fuel ih=>
    have hne:s≠Targets f k:=by intro he;rw[he,cost_self] at hcost;omega
    obtain ⟨s',hm,hs',hb',hc⟩:=step_toward k s f n lo hl hs hb hlo hf hn hne
    have hl':s'.length=k:=by rw[move_length hm];exact hl
    exact Moves.step hm (ih s' hl' hs' hb' (by omega))
theorem color_gap {a:List Int} (hc:SameColor a) {x y:Int} (hx:x∈a) (hy:y∈a) (hlt:x < y):x+2 ≤ y := by
  rcases hc with hc|hc
  · have h1:=hc.mem hx;have h2:=hc.mem hy;omega
  · have h1:=hc.mem hx;have h2:=hc.mem hy;omega
theorem color_tail {x xs} (hc:SameColor (x::xs)):SameColor xs := by
  rcases hc with hc|hc
  · left;exact Forall.iff_forall_mem.mpr (fun y hy=>hc.mem (List.mem_cons_of_mem x hy))
  · right;exact Forall.iff_forall_mem.mpr (fun y hy=>hc.mem (List.mem_cons_of_mem x hy))
theorem span_bound (x:Int) (xs:List Int) (n:Int) (hs:mono_inc (x::xs)) (hc:SameColor (x::xs))
    (hb:∀y∈x::xs,y ≤ n):x+2*xs.length ≤ n := by
  induction xs generalizing x with
  | nil=>have hh:=hb x List.mem_cons_self;simpa only[List.length_nil,Nat.cast_zero,mul_zero,add_zero] using hh
  | cons y ys ih=>
    obtain ⟨hh,ht⟩:=(mono_inc_cons x (y::ys)).mp hs
    have hg:=color_gap hc List.mem_cons_self (List.mem_cons_of_mem x List.mem_cons_self) (hh.mem List.mem_cons_self)
    have hb':=ih y ht (color_tail hc) (fun z hz=>hb z (List.mem_cons_of_mem x hz))
    simp only[List.length_cons,Nat.cast_add,Nat.cast_one];omega
theorem targets_unique (k:Nat) (s:List Int) (f:Int) (hl:s.length=k) (hs:mono_inc s)
    (hb:∀x∈s,f ≤ x ∧ x ≤ f+2*k-2) (hc:∀x∈s,x%2=f%2):s=Targets f k := by
  induction k generalizing s f with
  | zero=>exact List.length_eq_zero_iff.mp hl
  | succ k ih=>cases s with
    | nil=>simp only[List.length_nil] at hl;omega
    | cons x xs=>
      have hlen:xs.length=k:=by simpa only[List.length_cons,Nat.succ.injEq] using hl
      have hcolor:SameColor (x::xs):=by
        by_cases hf:f%2=0
        · left;exact Forall.iff_forall_mem.mpr (fun z hz=>by rw[hc z hz,hf])
        · right;exact Forall.iff_forall_mem.mpr (fun z hz=>by rw[hc z hz];exact hf)
      have hspan:=span_bound x xs (f+2*(k+1)-2) hs hcolor (fun z hz=>by have hh:=(hb z hz).2;omega)
      have hfirst: x=f:=by have hh:=hb x List.mem_cons_self;rw[hlen] at hspan;omega
      subst x
      obtain ⟨hh,ht⟩:=(mono_inc_cons f xs).mp hs
      have htail:=ih xs (f+2) hlen ht (fun z hz=>by
        have hg:=color_gap hcolor List.mem_cons_self (List.mem_cons_of_mem f hz) (hh.mem hz)
        have hz':=hb z (List.mem_cons_of_mem f hz);omega) (fun z hz=>by have hz':=hc z (List.mem_cons_of_mem f hz);omega)
      exact congrArg (List.cons f) htail
theorem final_targets (s:List Int) (hs:mono_inc s) (hc:SameColor s) (hb:∀x∈s,1 ≤ x ∧ x ≤ 2*s.length):
    s=Targets 1 s.length ∨ s=Targets 2 s.length := by
  rcases hc with he|ho
  · right;apply targets_unique s.length s 2 rfl hs
    · intro x hx;have hh:=hb x hx;have hp:=he.mem hx;omega
    · intro x hx;exact he.mem hx
  · left;apply targets_unique s.length s 1 rfl hs
    · intro x hx;have hh:=hb x hx;have hp:=ho.mem hx;omega
    · intro x hx;have hp:=ho.mem hx;omega
theorem can_cons {n a b d} (hm:PieceMove n a b) (hd:0 ≤ d) (hc:CanPlaceIn n d b):CanPlaceIn n (d+1) a := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=hc
  refine ⟨a::states,?_,rfl,?_,?_⟩
  · rw[Zlength_cons,hlen]
  · intro i hi
    by_cases hz:i=0
    · subst i
      rw[Znth0_cons,Znth_cons [] (0+1) a states (by omega)]
      change PieceMove n a (Znth 0 states [])
      rw[hstart];exact hm
    · rw[Znth_cons [] i a states (by omega),Znth_cons [] (i+1) a states (by omega),Int.add_sub_cancel]
      have hh:=hsteps (i-1) (by omega)
      rw[Int.sub_add_cancel] at hh;exact hh
  · rw[Znth_cons [] (d+1) a states (by omega),Int.add_sub_cancel];exact hend
theorem can_uncons {n a d} (hd:0 < d) (hc:CanPlaceIn n d a):∃b,PieceMove n a b ∧ CanPlaceIn n (d-1) b := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=hc
  cases states with
  | nil=>change (0:Int)=d+1 at hlen;omega
  | cons first rest=>
    rw[Znth0_cons] at hstart;subst first
    have hfirst:=hsteps 0 (by omega)
    rw[Znth0_cons,Znth_cons [] (0+1) a rest (by omega)] at hfirst
    change PieceMove n a (Znth 0 rest []) at hfirst
    refine ⟨Znth 0 rest [],hfirst,rest,?_,rfl,?_,?_⟩
    · rw[Zlength_cons] at hlen;omega
    · intro i hi
      have hh:=hsteps (i+1) (by omega)
      rw[Znth_cons [] (i+1) a rest (by omega),Znth_cons [] (i+1+1) a rest (by omega),Int.add_sub_cancel,Int.add_sub_cancel] at hh
      exact hh
    · rw[Znth_cons [] d a rest hd] at hend;exact hend
theorem moves_can {n k a b} (hm:Moves n k a b) (hc:SameColor b):CanPlaceIn n k a := by
  induction hm with
  | refl a=>exact ⟨[a],rfl,rfl,fun i hi=>False.elim (by omega),hc⟩
  | step h _ ih=>exact can_cons h (by omega) (ih hc)
theorem can_moves (k:Nat) (n:Int) (a:List Int) (hc:CanPlaceIn n k a):∃b,Moves n k a b ∧ SameColor b := by
  induction k generalizing a with
  | zero=>
    obtain ⟨states,hlen,hstart,hsteps,hend⟩:=hc
    change SameColor (Znth 0 states []) at hend
    rw[hstart] at hend
    exact ⟨a,Moves.refl a,hend⟩
  | succ k ih=>
    obtain ⟨a',hm,hc'⟩:=can_uncons (by omega) hc
    have hcast:((k+1:Nat):Int)-1=k:=by omega
    rw[hcast] at hc'
    obtain ⟨b,hb,hcolor⟩:=ih a' hc'
    exact ⟨b,Moves.step hm hb,hcolor⟩
theorem reach_original (positions sorted:List Int) (half first:Int) (hh:0 ≤ half) (hf:first=1 ∨ first=2)
    (hl:Zlength sorted=half) (hb:∀x∈sorted,1 ≤ x ∧ x ≤ 2*half)
    (hs:mono_inc sorted) (hp:positions.Perm sorted):CanPlaceIn (2*half) (Cost sorted (Targets first half.toNat)) positions := by
  have hlen:sorted.length=half.toNat:=by change (sorted.length:Int)=half at hl;omega
  have hcost:=cost_nonnegative sorted (Targets first half.toNat)
  have hm:=reach_targets (Cost sorted (Targets first half.toNat)).toNat half.toNat sorted first (2*half) 1 hlen hs hb (by omega)
    (by rcases hf with rfl|rfl <;> omega) (by rcases hf with rfl|rfl <;> omega) (by omega)
  obtain ⟨fin,hm',hp'⟩:=moves_transport hm hp
  have hc:=moves_can hm' (color_perm hp'.symm (targets_color first half.toNat))
  simpa only[Int.toNat_of_nonneg hcost] using hc
theorem reachable_lower (positions sorted:List Int) (half d:Int) (hh:0 ≤ half)
    (hl:Zlength positions=half) (hb:∀x∈positions,1 ≤ x ∧ x ≤ 2*half)
    (hs:mono_inc sorted) (hp:positions.Perm sorted) (hd:0 ≤ d) (hc:CanPlaceIn (2*half) d positions):
    min (Cost sorted (Targets 1 half.toNat)) (Cost sorted (Targets 2 half.toNat)) ≤ d := by
  have hc':CanPlaceIn (2*half) (d.toNat:Int) positions:=by simpa only[Int.toNat_of_nonneg hd] using hc
  obtain ⟨fin,hm,hcolor⟩:=can_moves d.toNat (2*half) positions hc'
  obtain ⟨fin',hm',hp'⟩:=moves_transport hm hp.symm
  have hb':=moves_bounds hm' (fun x hx=>hb x (hp.mem_iff.mpr hx))
  have hs':=moves_inc hm' hs
  have hcolor':=color_perm hp'.symm hcolor
  have hlen:fin'.length=half.toNat:=by
    have ht:=moves_length hm';have hpLen:=hp.length_eq
    change (positions.length:Int)=half at hl;omega
  have hfinal:=final_targets fin' hs' hcolor' (fun x hx=>by have ht:=hb' x hx;rw[hlen];omega)
  rw[hlen] at hfinal
  rcases hfinal with he|he
  · have ht:=moves_cost hm' (Targets 1 half.toNat) (by rw[targets_length,←hlen,moves_length hm'])
    rw[←he,cost_self,he] at ht
    have hmin:=min_le_left (Cost sorted (Targets 1 half.toNat)) (Cost sorted (Targets 2 half.toNat));omega
  · have ht:=moves_cost hm' (Targets 2 half.toNat) (by rw[targets_length,←hlen,moves_length hm'])
    rw[←he,cost_self,he] at ht
    have hmin:=min_le_right (Cost sorted (Targets 1 half.toNat)) (Cost sorted (Targets 2 half.toNat));omega
theorem targets_read (f:Int) (k:Nat) (i:Int) (hi:0 ≤ i ∧ i < k):Znth i (Targets f k) 0=f+2*i := by
  induction k generalizing f i with
  | zero=>omega
  | succ k ih=>
    change Znth i (f::Targets (f+2) k) 0=f+2*i
    by_cases hz:i=0
    · subst i;rw[Znth0_cons];ring
    · rw[Znth_cons 0 i f (Targets (f+2) k) (by omega),ih (f+2) (i-1) (by omega)];ring
theorem cost_zip (a b:List Int):Cost a b=AUXLib.sum ((a.zip b).map (fun p=>|p.1-p.2|)) := by
  induction a generalizing b with
  | nil=>rfl
  | cons x xs ih=>cases b with
    | nil=>rfl
    | cons y ys=>change |x-y|+Cost xs ys=|x-y|+AUXLib.sum ((xs.zip ys).map (fun p=>|p.1-p.2|));rw[ih]
theorem cost_range (s:List Int) (f:Int):Cost s (Targets f s.length)=
    SumLib.sum (fun i:Int=>0 ≤ i ∧ i < Zlength s) (fun i=>|Znth i s 0-(f+2*i)|) := by
  rw[cost_zip,SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun x y=>|x-y|)]
  have hl:Zlength (Targets f s.length)=Zlength s:=by change ((Targets f s.length).length:Int)=(s.length:Int);rw[targets_length]
  rw[hl,min_self]
  apply SumLib.sum_Z_range_ext
  intro i hi
  rw[targets_read f s.length i (by exact hi)]
theorem prefix_zero (s:List Int):ChessCostPrefix s 0 0 0 := by
  constructor <;> exact (SumLib.sum_Z_range_empty 0 0 _ (by omega)).symm
theorem prefix_step (s:List Int) (i odd even:Int) (hi:0 ≤ i) (hp:ChessCostPrefix s i odd even):
    ChessCostPrefix s (i+1) (odd+|Znth i s 0-(2*i+1)|) (even+|Znth i s 0-(2*i+2)|) := by
  rcases hp with ⟨ho,he⟩
  constructor <;> rw[SumLib.sum_Z_range_extend_right 0 i _ hi]
  · rw[←ho];rfl
  · rw[←he];rfl
theorem distance_bounds (x i half:Int) (hi:0 ≤ i ∧ i < half) (hx:1 ≤ x ∧ x ≤ 2*half) (hh:2*half ≤ 100):
    (0 ≤ |x-(2*i+1)| ∧ |x-(2*i+1)| ≤ 100) ∧ (0 ≤ |x-(2*i+2)| ∧ |x-(2*i+2)| ≤ 100) := by
  exact ⟨⟨abs_nonneg _,abs_le.mpr ⟨by omega,by omega⟩⟩,⟨abs_nonneg _,abs_le.mpr ⟨by omega,by omega⟩⟩⟩
theorem prefix_cost (s:List Int) (half odd even:Int) (hl:Zlength s=half) (hp:ChessCostPrefix s half odd even):
    odd=Cost s (Targets 1 half.toNat) ∧ even=Cost s (Targets 2 half.toNat) := by
  have hn:s.length=half.toNat:=by change (s.length:Int)=half at hl;omega
  rw[←hn,cost_range,cost_range]
  constructor
  · rw[hl, hp.1];apply SumLib.sum_Z_range_ext;intro i hi;unfold OddTarget;congr 2 <;> ring
  · rw[hl, hp.2];apply SumLib.sum_Z_range_ext;intro i hi;unfold EvenTarget;congr 2 <;> ring
theorem prefix_spec (positions sorted:List Int) (half odd even:Int) (hh:0 ≤ half)
    (hl:Zlength positions=half) (hb:∀i,0 ≤ i ∧ i < half → 1 ≤ Znth i positions 0 ∧ Znth i positions 0 ≤ 2*half)
    (hn:positions.Nodup) (hp:positions.Perm sorted) (hs:mono_nondec sorted) (hc:ChessCostPrefix sorted half odd even):
    Spec (2*half) positions (min odd even) := by
  have hlen:Zlength sorted=half:=by change (sorted.length:Int)=half;rw[←hp.length_eq];exact hl
  have hs':mono_inc sorted:=nondec_nodup_inc sorted hs (hp.nodup_iff.mp hn)
  have hb':Forall (fun x=>1 ≤ x ∧ x ≤ 2*half) positions:=
    (Forall_Znth _ 0 positions).mpr (fun i hi=>hb i (by rw[hl] at hi;exact hi))
  have hbMem:∀x∈positions,1 ≤ x ∧ x ≤ 2*half:=fun x hx=>hb'.mem hx
  have hbSorted:∀x∈sorted,1 ≤ x ∧ x ≤ 2*half:=fun x hx=>hbMem x (hp.mem_iff.mpr hx)
  obtain ⟨ho,he⟩:=prefix_cost sorted half odd even hlen hc
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw[ho,he];exact le_min (cost_nonnegative _ _) (cost_nonnegative _ _)
  · by_cases h:odd ≤ even
    · rw[min_eq_left h,ho];exact reach_original positions sorted half 1 hh (Or.inl rfl) hlen hbSorted hs' hp
    · rw[min_eq_right (by omega),he];exact reach_original positions sorted half 2 hh (Or.inr rfl) hlen hbSorted hs' hp
  · intro d hd
    rw[ho,he];exact reachable_lower positions sorted half d hh hl hbMem hs' hp hd.1 hd.2
theorem perm_length {a b:List Int} (hp:a.Perm b):Zlength b=Zlength a := by
  change (b.length:Int)=(a.length:Int);rw[hp.length_eq]
theorem perm_bounds {a b:List Int} (hp:a.Perm b) (n lo hi:Int) (hl:Zlength a=n)
    (hb:∀i,0 ≤ i ∧ i < n → lo ≤ Znth i a 0 ∧ Znth i a 0 ≤ hi):
    ∀i,0 ≤ i ∧ i < n → lo ≤ Znth i b 0 ∧ Znth i b 0 ≤ hi := by
  have ha:Forall (fun x=>lo ≤ x ∧ x ≤ hi) a:=(Forall_Znth _ 0 a).mpr (fun i hi=>hb i (by rw[hl] at hi;exact hi))
  have hb':Forall (fun x=>lo ≤ x ∧ x ≤ hi) b:=Forall.iff_forall_mem.mpr (fun x hx=>ha.mem (hp.mem_iff.mpr hx))
  intro i hi'
  apply (Forall_Znth _ 0 b).mp hb' i
  rw[perm_length hp,hl];exact hi'
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib
