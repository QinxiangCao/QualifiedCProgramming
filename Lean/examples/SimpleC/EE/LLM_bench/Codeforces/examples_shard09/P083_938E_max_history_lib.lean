import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Init.Data.Int.Bitwise.Lemmas
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_lib
open AUXLib SumLib

def RecordStep (a order leaders add : List Int) (i : Int) : Prop :=
  (Znth (Znth (i-1) leaders 1-1) a 0 < Znth (Znth i order 1-1) a 0 ∧
   Znth i leaders 0 = Znth i order 1 ∧ Znth i add 0 = Znth (Znth (i-1) leaders 1-1) a 0) ∨
  (Znth (Znth (i-1) leaders 1-1) a 0 ≥ Znth (Znth i order 1-1) a 0 ∧
   Znth i leaders 0 = Znth (i-1) leaders 0 ∧ Znth i add 0 = 0)
def RecordRun (a order leaders add : List Int) : Prop :=
  Zlength leaders = Zlength a ∧ Zlength add = Zlength a ∧
  Znth 0 leaders 0 = Znth 0 order 1 ∧ Znth 0 add 0 = 0 ∧
  ∀ i, 1 ≤ i ∧ i < Zlength a → RecordStep a order leaders add i
def HistoryValue (a order : List Int) (v : Int) : Prop :=
  order.Perm (Zrange 1 (Zlength a+1)) ∧
  ∃ leaders add : List Int, RecordRun a order leaders add ∧ v = add.foldr (·+·) 0
def AllPermutations (n : Int) (ps : List (List Int)) : Prop :=
  ps.Nodup ∧ ∀ p, p ∈ ps ↔ p.Perm (Zrange 1 (n+1))
def Pre (_ : List Int) : Prop := True
def Spec (a : List Int) (out : Int) : Prop :=
  ∃ ps f, AllPermutations (Zlength a) ps ∧
    (∀ p, p ∈ ps → HistoryValue a p (f p)) ∧ out = ((ps.map f).foldr (·+·) 0)%1000000007
def ModPower (base exponent result : Int) : Prop := result = Z.pow base exponent%1000000007
def PowerLoopState (base exponent acc cur remaining : Int) : Prop :=
  (acc*Z.pow cur remaining)%1000000007 = Z.pow base exponent%1000000007
def Zfact (n : Int) : Int := n.toNat.factorial
def FactorialModState (i value : Int) : Prop := value = Zfact (i-1)%1000000007
def GroupBoundary (l : List Int) (i : Int) : Prop :=
  i=0 ∨ i=Zlength l ∨ (0 < i ∧ i < Zlength l) ∧ Znth (i-1) l 0 < Znth i l 0
def count_ge (l : List Int) (v : Int) : Int := Zlength (l.filter (fun w => decide (v ≤ w)))
def contrib (l : List Int) (v : Int) : Int :=
  if l.any (fun w => decide (v < w)) then v*(Zfact (Zlength l)/count_ge l v) else 0
def contrib_list (l : List Int) : List Int := l.map (contrib l)
def ContribPrefixSum (l : List Int) (i total : Int) : Prop :=
  total = ((sublist 0 i (contrib_list l)).foldr (·+·) 0)%1000000007

def scan_aux (a : List Int) : List Int → Int → List Int × List Int
  | [], _ => ([],[])
  | x::t, lead =>
    if Znth (lead-1) a 0 < Znth (x-1) a 0 then
      let r := scan_aux a t x
      (x::r.1, Znth (lead-1) a 0::r.2)
    else
      let r := scan_aux a t lead
      (lead::r.1, 0::r.2)
def scan_run (a : List Int) : List Int → List Int × List Int
  | [] => ([],[])
  | x::t => let r := scan_aux a t x; (x::r.1,0::r.2)

theorem zfact_succ (n : Int) (hn : 0 ≤ n) : Zfact (n+1) = (n+1)*Zfact n := by
  unfold Zfact
  rw[show (n+1).toNat=n.toNat+1 by omega, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  omega

theorem count_ge_perm (l l' : List Int) (v : Int) (hp : l.Perm l') : count_ge l v = count_ge l' v := by
  exact congrArg Int.ofNat (hp.filter _).length_eq

theorem contrib_perm (l l' : List Int) (v : Int) (hp : l.Perm l') : contrib l v = contrib l' v := by
  unfold contrib
  rw[count_ge_perm l l' v hp]
  have hl : Zlength l = Zlength l' := congrArg Int.ofNat hp.length_eq
  have ha : l.any (fun w => decide (v < w)) = l'.any (fun w => decide (v < w)) := by
    apply Bool.eq_iff_iff.mpr
    simp only[List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨w,hw,hv⟩ => ⟨w,hp.mem_iff.mp hw,hv⟩,
           fun ⟨w,hw,hv⟩ => ⟨w,hp.mem_iff.mpr hw,hv⟩⟩
  rw[hl,ha]

theorem scan_aux_lengths (a t : List Int) (lead : Int) :
    (scan_aux a t lead).1.length = t.length ∧ (scan_aux a t lead).2.length = t.length := by
  induction t generalizing lead with
  | nil => exact ⟨rfl,rfl⟩
  | cons x t ih =>
    simp only[scan_aux]
    split
    · exact ⟨congrArg Nat.succ (ih x).1,congrArg Nat.succ (ih x).2⟩
    · exact ⟨congrArg Nat.succ (ih lead).1,congrArg Nat.succ (ih lead).2⟩

theorem scan_run_lengths (a p : List Int) :
    (scan_run a p).1.length = p.length ∧ (scan_run a p).2.length = p.length := by
  cases p with
  | nil => exact ⟨rfl,rfl⟩
  | cons x t => exact ⟨congrArg Nat.succ (scan_aux_lengths a t x).1,
                       congrArg Nat.succ (scan_aux_lengths a t x).2⟩

theorem scan_aux_steps (a t : List Int) (lead first z i : Int)
    (hi : 1 ≤ i ∧ i ≤ Zlength t) :
    RecordStep a (first::t) (lead::(scan_aux a t lead).1) (z::(scan_aux a t lead).2) i := by
  induction t generalizing lead first z i with
  | nil => simp only[Zlength_nil] at hi; omega
  | cons x t ih =>
    by_cases he : i=1
    · subst i
      unfold RecordStep
      simp only[Int.sub_self, Znth0_cons, Znth_cons 1 1 first (x::t) (by omega),
        Znth_cons 0 1 z (scan_aux a (x::t) lead).2 (by omega),
        Znth_cons 0 1 lead (scan_aux a (x::t) lead).1 (by omega), scan_aux]
      split
      · rename_i h; exact Or.inl ⟨h,rfl,rfl⟩
      · rename_i h; exact Or.inr ⟨by omega,rfl,rfl⟩
    · have hip : 0 < i-1 := by omega
      have hib : 1 ≤ i-1 ∧ i-1 ≤ Zlength t := by rw[Zlength_cons] at hi; omega
      unfold RecordStep
      simp only[Znth_cons 1 (i-1) lead (scan_aux a (x::t) lead).1 hip,
        Znth_cons 0 (i-1) lead (scan_aux a (x::t) lead).1 hip,
        Znth_cons 1 i first (x::t) (by omega),
        Znth_cons 0 i lead (scan_aux a (x::t) lead).1 (by omega),
        Znth_cons 0 i z (scan_aux a (x::t) lead).2 (by omega)]
      simp only[scan_aux]
      split
      · exact ih x x (Znth (lead-1) a 0) (i-1) hib
      · exact ih lead x 0 (i-1) hib

theorem index_length (a : List Int) : (Zrange 1 (Zlength a+1)).length = a.length := by
  have hr (n : Nat) (lo : Int) : (Zrange_aux lo n).length=n := by
    induction n generalizing lo with
    | zero => rfl
    | succ n ih => simp only[Zrange_aux,List.length_cons,ih]
  rw[Zrange,hr]
  simp only[Int.add_sub_cancel,Zlength]
  rfl

theorem scan_is_run (a p : List Int) (hp : p.Perm (Zrange 1 (Zlength a+1)))
    (ha : 1 ≤ Zlength a) : RecordRun a p (scan_run a p).1 (scan_run a p).2 := by
  have hl : p.length=a.length := hp.length_eq.trans (index_length a)
  have hz : Zlength p=Zlength a := congrArg Int.ofNat hl
  cases p with
  | nil => simp only[Zlength_nil] at hz; omega
  | cons x t =>
    refine ⟨congrArg Int.ofNat ((scan_run_lengths a (x::t)).1.trans hl),
      congrArg Int.ofNat ((scan_run_lengths a (x::t)).2.trans hl),rfl,rfl,?_⟩
    intro i hi
    exact scan_aux_steps a t x x 0 i (by rw[Zlength_cons] at hz; omega)

theorem scan_history (a p : List Int) (hp : p.Perm (Zrange 1 (Zlength a+1)))
    (ha : 1 ≤ Zlength a) : HistoryValue a p ((scan_run a p).2.foldr (·+·) 0) :=
  ⟨hp,(scan_run a p).1,(scan_run a p).2,scan_is_run a p hp ha,rfl⟩

theorem permutations_complete (a : List Int) :
    AllPermutations (Zlength a) (Zrange 1 (Zlength a+1)).permutations :=
  ⟨List.nodup_permutations _ (NoDup_Zrange _ _), fun _ => List.mem_permutations⟩

open scoped BigOperators

def firstIn (C : Finset Int) (p : List Int) : Int :=
  (p.filter (fun x => decide (x ∈ C))).headD 0
def firstCount (L : List Int) (C : Finset Int) (k : Int) : Nat :=
  (L.permutations.toFinset.filter (fun p => firstIn C p=k)).card

theorem swap_mem (C : Finset Int) (x y z : Int) (hx : x ∈ C) (hy : y ∈ C) :
    Equiv.swap x y z ∈ C ↔ z ∈ C := by
  by_cases hzx : z=x
  · subst z; simp only[Equiv.swap_apply_left,hx,hy]
  by_cases hzy : z=y
  · subst z; simp only[Equiv.swap_apply_right,hx,hy]
  rw[Equiv.swap_apply_of_ne_of_ne hzx hzy]

theorem swap_list (L : List Int) (x y : Int) (hL : L.Nodup) (hx : x ∈ L) (hy : y ∈ L) :
    (L.map (Equiv.swap x y)).Perm L := by
  apply (List.perm_ext_iff_of_nodup (hL.map (Equiv.swap x y).injective) hL).mpr
  intro z
  simp only[List.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact List.mem_toFinset.mp ((swap_mem L.toFinset x y w (List.mem_toFinset.mpr hx)
      (List.mem_toFinset.mpr hy)).mpr (List.mem_toFinset.mpr hw))
  · intro hz
    refine ⟨Equiv.swap x y z,?_,Equiv.swap_apply_self x y z⟩
    exact List.mem_toFinset.mp ((swap_mem L.toFinset x y z (List.mem_toFinset.mpr hx)
      (List.mem_toFinset.mpr hy)).mpr (List.mem_toFinset.mpr hz))

theorem swap_first (C : Finset Int) (p : List Int) (x y : Int)
    (hx : x ∈ C) (hy : y ∈ C) (h0 : 0 ∉ C) :
    firstIn C (p.map (Equiv.swap x y)) = Equiv.swap x y (firstIn C p) := by
  have hf : (p.map (Equiv.swap x y)).filter (fun z => decide (z ∈ C)) =
      (p.filter (fun z => decide (z ∈ C))).map (Equiv.swap x y) := by
    induction p with
    | nil => rfl
    | cons z p ih =>
      simp only[List.map_cons,List.filter_cons,decide_eq_true_eq,swap_mem C x y z hx hy]
      split <;> simp only[List.map_cons,ih]
  unfold firstIn
  rw[hf]
  have hs0 : Equiv.swap x y 0=0 := Equiv.swap_apply_of_ne_of_ne
    (fun h => h0 (h ▸ hx)) (fun h => h0 (h ▸ hy))
  cases p.filter (fun z => decide (z ∈ C)) <;>
    simp only[List.map_nil,List.map_cons,List.headD_nil,List.headD_cons,hs0]

theorem swap_permutation (L p : List Int) (x y : Int) (hL : L.Nodup)
    (hx : x ∈ L) (hy : y ∈ L) (hp : p.Perm L) : (p.map (Equiv.swap x y)).Perm L :=
  (hp.map _).trans (swap_list L x y hL hx hy)

theorem first_count_eq (L : List Int) (C : Finset Int) (x y : Int)
    (hL : L.Nodup) (hC : ∀ z ∈ C, z ∈ L) (hx : x ∈ C) (hy : y ∈ C) (h0 : 0 ∉ C) :
    firstCount L C x = firstCount L C y := by
  unfold firstCount
  apply Finset.card_bij (fun p _ => p.map (Equiv.swap x y))
  · intro p hp
    simp only[Finset.mem_filter,List.mem_toFinset,List.mem_permutations] at hp ⊢
    exact ⟨swap_permutation L p x y hL (hC x hx) (hC y hy) hp.1,
      by rw[swap_first C p x y hx hy h0,hp.2,Equiv.swap_apply_left]⟩
  · intro p hp q hq he
    exact (List.map_injective_iff.mpr (Equiv.swap x y).injective) he
  · intro p hp
    refine ⟨p.map (Equiv.swap x y),?_,?_⟩
    · simp only[Finset.mem_filter,List.mem_toFinset,List.mem_permutations] at hp ⊢
      exact ⟨swap_permutation L p x y hL (hC x hx) (hC y hy) hp.1,
        by rw[swap_first C p x y hx hy h0,hp.2,Equiv.swap_apply_right]⟩
    · simp only[List.map_map,Function.comp_def,Equiv.swap_apply_self,List.map_id_fun,List.map_id,List.map_id']

theorem first_mem (L p : List Int) (C : Finset Int) (hC : ∀ z ∈ C, z ∈ L)
    (hne : C.Nonempty) (hp : p.Perm L) : firstIn C p ∈ C := by
  obtain ⟨x,hx⟩ := hne
  have hm : x ∈ p.filter (fun z => decide (z ∈ C)) :=
    List.mem_filter.mpr ⟨hp.mem_iff.mpr (hC x hx),by simpa only[decide_eq_true_eq] using hx⟩
  have hh : (p.filter (fun z => decide (z ∈ C))).headD 0 ∈ p.filter (fun z => decide (z ∈ C)) := by
    generalize p.filter (fun z => decide (z ∈ C)) = l at *
    cases l with
    | nil => exact False.elim (List.not_mem_nil hm)
    | cons a l => exact List.mem_cons_self
  exact of_decide_eq_true (List.mem_filter.mp hh).2

theorem first_count_partition (L : List Int) (C : Finset Int)
    (hC : ∀ z ∈ C, z ∈ L) (hne : C.Nonempty) :
    ∑ k ∈ C, firstCount L C k = L.permutations.toFinset.card := by
  simp only[firstCount,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hm := first_mem L p C hC hne (List.mem_permutations.mp (List.mem_toFinset.mp hp))
  simp only[Finset.sum_ite_eq,if_pos hm]

theorem first_count_factorial (L : List Int) (C : Finset Int) (k : Int)
    (hL : L.Nodup) (hC : ∀ z ∈ C, z ∈ L) (hk : k ∈ C) (h0 : 0 ∉ C) :
    C.card * firstCount L C k = L.length.factorial := by
  have hp := first_count_partition L C hC ⟨k,hk⟩
  have he : (∑ x ∈ C, firstCount L C x) = C.card*firstCount L C k := by
    calc
      _ = ∑ _ ∈ C, firstCount L C k := Finset.sum_congr rfl
        (fun x hx => first_count_eq L C x k hL hC hx hk h0)
      _ = _ := by simp only[Finset.sum_const,Nat.nsmul_eq_mul]
  rw[he,List.toFinset_card_of_nodup (List.nodup_permutations L hL),List.length_permutations] at hp
  exact hp


def val (a : List Int) (k : Int) : Int := Znth (k-1) a 0
theorem val_def (a : List Int) (k : Int) : val a k = Znth (k-1) a 0 := rfl
def greater (a : List Int) (k : Int) (p : List Int) : Bool :=
  p.any (fun y => decide (val a k < val a y))
def geFirst (a : List Int) (k : Int) (p : List Int) : Int :=
  (p.filter (fun y => decide (val a k ≤ val a y))).headD 0
def paid (a p : List Int) (k : Int) : Int :=
  if geFirst a k p=k ∧ greater a k p then val a k else 0
def tailPaid (a : List Int) (lead : Int) (p : List Int) (k : Int) : Int :=
  if val a lead < val a k then paid a p k else 0

theorem greater_cons (a t : List Int) (x k : Int) :
    greater a k (x::t) = (decide (val a k < val a x) || greater a k t) := rfl

theorem paid_head (a t : List Int) (x : Int) :
    paid a (x::t) x = if greater a x t then val a x else 0 := by
  simp only[paid,geFirst,List.filter_cons,decide_eq_true_eq,le_refl,if_true,List.headD_cons,
    greater_cons,lt_self_iff_false,decide_false,Bool.false_or,true_and]

theorem paid_tail (a t : List Int) (x k : Int) (hk : k ≠ x) :
    paid a (x::t) k = if val a x < val a k then paid a t k else 0 := by
  by_cases h : val a x < val a k
  · have he : ¬ val a k ≤ val a x := by omega
    have he' : ¬ val a k < val a x := by omega
    simp only[paid,geFirst,List.filter_cons,decide_eq_true_eq,he,if_false,
      greater_cons,he',decide_false,Bool.false_or,Bool.false_eq_true,if_pos h]
  · have he : val a k ≤ val a x := by omega
    simp only[paid,geFirst,List.filter_cons,decide_eq_true_eq,he,if_true,
      List.headD_cons,Ne.symm hk,false_and,if_false,h]

theorem scan_aux_indicator (a t : List Int) (lead : Int) (ht : t.Nodup) :
    (scan_aux a t lead).2.sum = (if greater a lead t then val a lead else 0) +
      (t.map (tailPaid a lead t)).sum := by
  induction t generalizing lead with
  | nil => simp only[scan_aux,List.sum_nil,greater,List.any_nil,Bool.false_eq_true,if_false,
      List.map_nil,Int.add_zero]
  | cons x t ih =>
    obtain ⟨hxt,hnd⟩ := List.nodup_cons.mp ht
    have hne (k : Int) (hk : k ∈ t) : k ≠ x := by intro h; subst k; exact hxt hk
    by_cases h : val a lead < val a x
    · have hs : (t.map (tailPaid a lead (x::t))).sum = (t.map (tailPaid a x t)).sum := by
        congr 1
        apply List.map_congr_left
        intro k hk
        unfold tailPaid
        rw[paid_tail a t x k (hne k hk)]
        by_cases hxk : val a x < val a k
        · rw[if_pos hxk,if_pos (show val a lead < val a k by omega)]
        · rw[if_neg hxk]; split <;> rfl
      change (scan_aux a (x::t) lead).2.sum = _
      rw[scan_aux]
      simp only[←val_def,if_pos h]
      simp only[List.sum_cons,ih x hnd,List.map_cons,tailPaid,if_pos h,paid_head,
        greater_cons,h,decide_true,Bool.true_or,if_true]
      change val a lead + ((if greater a x t then val a x else 0) + (t.map (tailPaid a x t)).sum) =
        val a lead + ((if greater a x t then val a x else 0) + (t.map (tailPaid a lead (x::t))).sum)
      rw[hs]
    · have hs : (t.map (tailPaid a lead (x::t))).sum = (t.map (tailPaid a lead t)).sum := by
        congr 1
        apply List.map_congr_left
        intro k hk
        unfold tailPaid
        rw[paid_tail a t x k (hne k hk)]
        by_cases hlk : val a lead < val a k
        · simp only[if_pos hlk,if_pos (show val a x < val a k by omega)]
        · simp only[if_neg hlk]
      rw[scan_aux]
      simp only[←val_def,if_neg h]
      simp only[List.sum_cons,Int.zero_add,ih lead hnd,List.map_cons,tailPaid,if_neg h,
        greater_cons,h,decide_false,Bool.false_or,if_false]
      exact congrArg (fun z => (if greater a lead t then val a lead else 0)+z) hs.symm

theorem scan_indicator (a p : List Int) (hp : p.Nodup) :
    (scan_run a p).2.sum = (p.map (paid a p)).sum := by
  cases p with
  | nil => rfl
  | cons x t =>
    have hnd := List.nodup_cons.mp hp
    have hm : t.map (tailPaid a x t) = t.map (paid a (x::t)) := by
      apply List.map_congr_left
      intro k hk
      rw[paid_tail a t x k (by intro h; subst k; exact hnd.1 hk)]
      rfl
    change (0::(scan_aux a t x).2).sum = _
    rw[List.sum_cons,Int.zero_add,scan_aux_indicator a t x hnd.2,List.map_cons,List.sum_cons,
      paid_head,hm]



def indices (a : List Int) : List Int := Zrange 1 (Zlength a+1)

theorem indices_values (a : List Int) : (indices a).map (val a) = a := by
  have hr (n : Nat) (lo : Int) : Zrange_aux lo n =
      (List.range n).map (fun (k:Nat) => lo+(k:Int)) := by
    induction n generalizing lo with
    | zero => rfl
    | succ n ih =>
      rw[Zrange_aux,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
      congr 1
      · omega
      · apply List.map_congr_left; intro k hk
        simp only[Function.comp_apply,Nat.cast_add,Nat.cast_one]; omega
  unfold indices Zrange
  rw[hr,show (Zlength a+1-1).toNat=a.length by simp only[Int.add_sub_cancel,Zlength];rfl,
    List.map_map]
  apply List.ext_getElem
  · simp only[List.length_map,List.length_range]
  · intro i hi hj
    simp only[List.getElem_map,List.getElem_range,Function.comp_apply,val,
      show (1+(i:Int)-1)=(i:Int) by omega,Znth,Int.toNat_natCast]
    simp only[List.getD,List.getElem?_eq_getElem hj,Option.getD_some]

def classIndices (a : List Int) (k : Int) : Finset Int :=
  ((indices a).filter (fun j => decide (val a k ≤ val a j))).toFinset

theorem class_member (a : List Int) (k j : Int) :
    j ∈ classIndices a k ↔ j ∈ indices a ∧ val a k ≤ val a j := by
  simp only[classIndices,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]

theorem class_size (a : List Int) (k : Int) :
    ((classIndices a k).card : Int) = count_ge a (val a k) := by
  unfold classIndices
  have hL : (indices a).Nodup := NoDup_Zrange _ _
  rw[List.toFinset_card_of_nodup (hL.filter _)]
  have he : ((indices a).filter (fun j => decide (val a k ≤ val a j))).map (val a) =
      a.filter (fun v => decide (val a k ≤ v)) := by
    have hh:=congrArg (fun l : List Int => l.filter (fun v => decide (val a k ≤ v))) (indices_values a)
    simpa only[List.filter_map,Function.comp_apply] using hh
  have hl:=congrArg List.length he
  simp only[List.length_map] at hl
  exact congrArg Int.ofNat hl

theorem class_zero (a : List Int) (k : Int) : 0 ∉ classIndices a k := by
  intro h
  have hm: 0 ∈ Zrange 1 (Zlength a+1) := (class_member a k 0).mp h |>.1
  have := (In_Zrange 1 (Zlength a+1) 0).mpr hm
  omega

theorem first_class (a p : List Int) (k : Int) (hp : p.Perm (indices a)) :
    firstIn (classIndices a k) p = geFirst a k p := by
  unfold firstIn geFirst
  congr 1
  apply List.filter_congr
  intro j hj
  have hm := hp.mem_iff.mp hj
  simp only[class_member,hm,true_and]

theorem greater_perm (a p q : List Int) (k : Int) (hp : p.Perm q) :
    greater a k p = greater a k q := by
  apply Bool.eq_iff_iff.mpr
  simp only[greater,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨x,hx,h⟩ => ⟨x,hp.mem_iff.mp hx,h⟩,
         fun ⟨x,hx,h⟩ => ⟨x,hp.mem_iff.mpr hx,h⟩⟩

theorem greater_values (a : List Int) (k : Int) :
    greater a k (indices a) = a.any (fun v => decide (val a k < v)) := by
  have he:=congrArg (fun l : List Int => l.any (fun v => decide (val a k < v))) (indices_values a)
  simpa only[List.any_map,Function.comp_apply,greater] using he

theorem first_quotient (a : List Int) (k : Int) (hk : k ∈ indices a) :
    (firstCount (indices a) (classIndices a k) k : Int) = Zfact (Zlength a)/count_ge a (val a k) := by
  have hself : k ∈ classIndices a k := (class_member a k k).mpr ⟨hk,le_refl _⟩
  have he := first_count_factorial (indices a) (classIndices a k) k (NoDup_Zrange _ _)
    (fun z hz => (class_member a k z).mp hz |>.1) hself (class_zero a k)
  have hc : 0 < (classIndices a k).card := Finset.card_pos.mpr ⟨k,hself⟩
  have hei := congrArg (fun n : Nat => (n:Int)) he
  dsimp only at hei
  have hlen : (indices a).length=a.length := index_length a
  rw[Nat.cast_mul,class_size,hlen] at hei
  have hz : ((a.length.factorial : Nat) : Int) = Zfact (Zlength a) := rfl
  rw[hz] at hei
  rw[←hei,Int.mul_ediv_cancel_left _ (by rw[←class_size];omega)]

theorem paid_sum (a : List Int) (k : Int) (hk : k ∈ indices a) :
    (∑ p ∈ (indices a).permutations.toFinset, paid a p k) = contrib a (val a k) := by
  have hp (p : List Int) (hp : p ∈ (indices a).permutations.toFinset) : p.Perm (indices a) :=
    List.mem_permutations.mp (List.mem_toFinset.mp hp)
  have he (p : List Int) (hm : p ∈ (indices a).permutations.toFinset) :
      paid a p k = if firstIn (classIndices a k) p=k ∧ greater a k (indices a) then val a k else 0 := by
    unfold paid
    rw[first_class a p k (hp p hm),greater_perm a p (indices a) k (hp p hm)]
  rw[Finset.sum_congr rfl he]
  unfold contrib
  rw[←greater_values]
  by_cases hg : greater a k (indices a)=true
  · simp only[hg,and_true,if_true]
    rw[←Finset.sum_filter]
    simp only[Finset.sum_const,nsmul_eq_mul]
    change (firstCount (indices a) (classIndices a k) k:Int)*val a k = _
    rw[first_quotient a k hk,mul_comm]
  · simp only[hg,Bool.false_eq_true,and_false,if_false,Finset.sum_const_zero]

theorem sum_permutations (a : List Int) :
    ((indices a).permutations.map (fun p => (scan_run a p).2.sum)).sum = (contrib_list a).sum := by
  have hL : (indices a).Nodup := NoDup_Zrange _ _
  have hP := List.nodup_permutations (indices a) hL
  rw[←List.sum_toFinset _ hP]
  calc
    _ = ∑ p ∈ (indices a).permutations.toFinset, ∑ k ∈ (indices a).toFinset, paid a p k := by
      apply Finset.sum_congr rfl
      intro p hp
      have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hp)
      rw[scan_indicator a p (hperm.symm.nodup hL),List.sum_toFinset _ hL]
      exact (hperm.map (paid a p)).sum_eq
    _ = ∑ k ∈ (indices a).toFinset, ∑ p ∈ (indices a).permutations.toFinset, paid a p k :=
      Finset.sum_comm
    _ = ∑ k ∈ (indices a).toFinset, contrib a (val a k) :=
      Finset.sum_congr rfl (fun k hk => paid_sum a k (List.mem_toFinset.mp hk))
    _ = (contrib_list a).sum := by
      rw[List.sum_toFinset _ hL]
      change ((indices a).map (contrib a ∘ val a)).sum = _
      rw[←List.map_map,indices_values]
      rfl

theorem contrib_sum_perm (l l' : List Int) (hp : l.Perm l') :
    (contrib_list l).sum = (contrib_list l').sum := by
  unfold contrib_list
  have hm : l.map (contrib l) = l.map (contrib l') := by
    apply List.map_congr_left
    intro v hv
    exact contrib_perm l l' v hp
  rw[hm]
  exact (hp.map (contrib l')).sum_eq

theorem spec_of_prefix (a l : List Int) (out : Int) (ha : 1 ≤ Zlength a)
    (hp : a.Perm l) (hs : ContribPrefixSum l (Zlength l) out) : Spec a out := by
  refine ⟨(indices a).permutations,fun p => (scan_run a p).2.sum,permutations_complete a,?_,?_⟩
  · intro p hm
    exact scan_history a p (List.mem_permutations.mp hm) ha
  · change out = ((indices a).permutations.map (fun p => (scan_run a p).2.sum)).sum%1000000007
    rw[sum_permutations,contrib_sum_perm a l hp]
    have hl : Zlength (contrib_list l)=Zlength l := congrArg Int.ofNat (List.length_map _)
    unfold ContribPrefixSum at hs
    rw[sublist_self (contrib_list l) (Zlength l) (by rw[hl])] at hs
    exact hs



def modulus : Int := 1000000007
theorem modulus_prime : Nat.Prime 1000000007 := by norm_num
local instance : Fact (Nat.Prime 1000000007):=⟨modulus_prime⟩

theorem mod_bounds (x:Int) : 0 ≤ x%modulus ∧ x%modulus < modulus :=
  ⟨Int.emod_nonneg x (by decide),Int.emod_lt_of_pos x (by decide)⟩

theorem pow_as_nat (x e:Int) (he:0 ≤ e) : Z.pow x e=x^e.toNat := by
  cases e with
  | ofNat e =>  rfl
  | negSucc e =>  omega

abbrev F := ZMod 1000000007

theorem cast_mod (x:Int):((x%modulus:Int):F)=(x:F) := ZMod.intCast_mod x 1000000007

theorem cast_pow (x e:Int) (he:0 ≤ e):((Z.pow x e:Int):F)=(x:F)^e.toNat := by
  rw[pow_as_nat x e he,Int.cast_pow]

theorem cast_mod_eq (x y:Int): (x:F)=(y:F) ↔ x%modulus=y%modulus :=
  ZMod.intCast_eq_intCast_iff' x y 1000000007

theorem inverse_mul (d:Int) (hd:1 ≤ d ∧ d < 1000000007):
    ((Z.pow d 1000000005%modulus)*d)%modulus=1 := by
  have hz:(d:F)≠0 := by
    intro h
    have hh: d%modulus=0%modulus := (cast_mod_eq d 0).mp (by simpa only[Int.cast_zero] using h)
    change d%1000000007=0 at hh
    rw[Int.emod_eq_of_lt (by omega) hd.2] at hh
    omega
  have hu:=pow_card_eq_one (x:=Units.mk0 (d:F) hz)
  have hcard:Fintype.card Fˣ=1000000006 := by
    rw[Fintype.card_units,ZMod.card]
  rw[hcard] at hu
  have hp:(d:F)^1000000006=1 := by
    simpa only[Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one] using congrArg Units.val hu
  have hc:(((Z.pow d 1000000005%modulus)*d:Int):F)=(1:F) := by
    rw[Int.cast_mul,cast_mod,cast_pow d 1000000005 (by omega)]
    change (d:F)^1000000005*(d:F)=1
    rw[←pow_succ]
    exact hp
  have he:((Z.pow d 1000000005%modulus)*d)%modulus=(1:Int)%modulus :=
    (cast_mod_eq _ 1).mp (by simpa only[Int.cast_one] using hc)
  exact he

theorem power_initial (base e:Int) (he:0 ≤ e):PowerLoopState base e 1 (base%modulus) e := by
  unfold PowerLoopState
  apply (cast_mod_eq _ _).mp
  rw[Int.cast_mul,Int.cast_one,one_mul,cast_pow _ e he,cast_mod,cast_pow base e he]

theorem pow_even (base q:Int) (hq:0 ≤ q):Z.pow base (2*q)=Z.pow (base*base) q := by
  rw[pow_as_nat base (2*q) (by omega),pow_as_nat (base*base) q hq]
  rw[show (2*q).toNat=2*q.toNat by omega,pow_mul,pow_two]

theorem pow_odd (base q:Int) (hq:0 ≤ q):Z.pow base (2*q+1)=base*Z.pow (base*base) q := by
  rw[pow_as_nat base (2*q+1) (by omega),pow_as_nat (base*base) q hq]
  rw[show (2*q+1).toNat=2*q.toNat+1 by omega,pow_succ,pow_mul,pow_two,mul_comm]

theorem power_even_step (base e acc cur q:Int) (hq:0 ≤ q)
    (hs:PowerLoopState base e acc cur (2*q)) : PowerLoopState base e acc ((cur*cur)%modulus) q := by
  unfold PowerLoopState at *
  rw[pow_even cur q hq] at hs
  have hh: (acc*Z.pow ((cur*cur)%modulus) q)%modulus=(acc*Z.pow (cur*cur) q)%modulus := by
    apply (cast_mod_eq _ _).mp
    rw[Int.cast_mul,Int.cast_mul,cast_pow _ q hq,cast_mod,cast_pow _ q hq]
  exact hh.trans hs

theorem power_odd_step (base e acc cur q:Int) (hq:0 ≤ q)
    (hs:PowerLoopState base e acc cur (2*q+1)) : PowerLoopState base e ((acc*cur)%modulus) ((cur*cur)%modulus) q := by
  unfold PowerLoopState at *
  rw[pow_odd cur q hq] at hs
  have hh: (((acc*cur)%modulus)*Z.pow ((cur*cur)%modulus) q)%modulus=(acc*(cur*Z.pow (cur*cur) q))%modulus := by
    apply (cast_mod_eq _ _).mp
    simp only[Int.cast_mul,cast_mod,cast_pow _ q hq]
    ring
  exact hh.trans hs

theorem power_final (base e acc cur:Int) (ha:0 ≤ acc ∧ acc < modulus)
    (hs:PowerLoopState base e acc cur 0) : ModPower base e acc := by
  unfold PowerLoopState at hs
  change (acc*1)%modulus=Z.pow base e%modulus at hs
  rw[Int.mul_one,Int.emod_eq_of_lt ha.1 ha.2] at hs
  exact hs


theorem rem_eq_mod (a:Int) (ha:0 ≤ a): Z.rem a 1000000007=a%1000000007 := Int.tmod_eq_emod_of_nonneg ha
theorem rem_bounds (a:Int) (ha:0 ≤ a): 0 ≤ Z.rem a 1000000007 ∧ Z.rem a 1000000007 < 1000000007 := by rw[rem_eq_mod a ha];exact mod_bounds a
theorem shift_one (x:Int):Z.shiftr x 1=x/2:=by
  change x >>> 1=x/2;rw[Int.shiftRight_eq_div_pow];rfl
theorem land_one (x:Int):Z.land x 1=x%2:=by
  have h:=Z.land_ones x 1 (by omega)
  change Z.land x 1=Int.fmod x 2 at h
  rw[Int.fmod_eq_emod_of_nonneg x (by omega)] at h;exact h
theorem shift_bounds (x:Int) (hx:0 ≤ x):0 ≤ Z.shiftr x 1 ∧ Z.shiftr x 1 ≤ x:=by rw[shift_one];omega
theorem shift_odd (x:Int) (h:Z.land x 1≠0):x=2*Z.shiftr x 1+1:=by rw[land_one] at h;rw[shift_one];omega
theorem shift_even (x:Int) (h:Z.land x 1=0):x=2*Z.shiftr x 1:=by rw[land_one] at h;rw[shift_one];omega


theorem nth_mem (xs : List Int) (i : Int) (hi : 0 ≤ i ∧ i < Zlength xs) : Znth i xs 0 ∈ xs :=
  (Forall_Znth (fun x => x ∈ xs) 0 xs).mp (Forall.iff_forall_mem.mpr (fun _ h => h)) i hi

theorem mem_index (xs : List Int) (x : Int) (hx : x ∈ xs) :
    ∃ i, (0 ≤ i ∧ i < Zlength xs) ∧ Znth i xs 0=x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he|hy
    · subst x
      exact ⟨0,⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg ys;omega⟩,Znth0_cons 0 y ys⟩
    · obtain ⟨i,hi,hv⟩:=ih hy
      refine ⟨i+1,⟨by omega,by rw[Zlength_cons];omega⟩,?_⟩
      rw[Znth_cons 0 (i+1) y ys (by omega),Int.add_sub_cancel];exact hv

theorem perm_bounds (a l : List Int) (hp : a.Perm l)
    (hb : ∀ i, 0 ≤ i ∧ i < Zlength a → 1 ≤ Znth i a 0 ∧ Znth i a 0 ≤ 1000000000) :
    ∀ i, 0 ≤ i ∧ i < Zlength l → 1 ≤ Znth i l 0 ∧ Znth i l 0 ≤ 1000000000 := by
  intro i hi
  obtain ⟨j,hj,hv⟩ := mem_index a (Znth i l 0) (hp.mem_iff.mpr (nth_mem l i hi))
  rw[←hv]
  exact hb j hj

theorem sublist_zlength (l : List Int) (lo hi : Int) (hlo : 0 ≤ lo ∧ lo ≤ hi)
    (hhi : hi ≤ Zlength l) : Zlength (sublist lo hi l)=hi-lo := by
  unfold Zlength
  rw[sublist_length lo hi l hlo hhi]
  exact Int.toNat_of_nonneg (by omega)

theorem count_ge_group (l : List Int) (i : Int) (hm : mono_nondec l)
    (hb : GroupBoundary l i) (hi : 0 ≤ i ∧ i < Zlength l) :
    count_ge l (Znth i l 0)=Zlength l-i := by
  have hs : l=sublist 0 i l++sublist i (Zlength l) l := by
    rw[←sublist_split 0 (Zlength l) i l ⟨by omega,by omega⟩ ⟨by omega,by omega⟩]
    exact (sublist_self l (Zlength l) rfl).symm
  have hpre : (sublist 0 i l).filter (fun v => decide (Znth i l 0 ≤ v))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    obtain ⟨j,hj,he⟩ := mem_index (sublist 0 i l) v hv
    rw[sublist_zlength l 0 i ⟨by omega,hi.1⟩ (by omega)] at hj
    rw[Znth_sublist 0 0 j i l (by omega) (by omega),Int.add_zero] at he
    rw[←he,decide_eq_true_eq]
    rcases hb with h0|hend|⟨hbi,hlt⟩
    · omega
    · omega
    · have h:=hm j (i-1) hj.1 (by omega) (by omega); omega
  have hpost : (sublist i (Zlength l) l).filter (fun v => decide (Znth i l 0 ≤ v)) =
      sublist i (Zlength l) l := by
    apply List.filter_eq_self.mpr
    intro v hv
    obtain ⟨j,hj,he⟩ := mem_index (sublist i (Zlength l) l) v hv
    rw[sublist_zlength l i (Zlength l) ⟨hi.1,by omega⟩ (by omega)] at hj
    rw[Znth_sublist 0 i j (Zlength l) l hi.1 hj] at he
    rw[←he,decide_eq_true_eq]
    exact hm i (j+i) hi.1 (by omega) (by omega)
  unfold count_ge
  conv_lhs => arg 1; arg 2; rw[hs]
  rw[List.filter_append,hpre,hpost,List.nil_append]
  exact sublist_zlength l i (Zlength l) ⟨hi.1,by omega⟩ (by omega)

theorem prefix_extend (l : List Int) (i j : Int) (hi : 0 ≤ i ∧ i ≤ j) (hj : j ≤ Zlength l)
    (hc : ∀ q, i ≤ q ∧ q < j → Znth q l 0=Znth i l 0) :
    (sublist 0 j (contrib_list l)).sum = (sublist 0 i (contrib_list l)).sum +
      (j-i)*contrib l (Znth i l 0) := by
  have hl : Zlength (contrib_list l)=Zlength l := congrArg Int.ofNat (List.length_map _)
  rw[sublist_split 0 j i (contrib_list l) ⟨by omega,hi.1⟩ ⟨hi.2,by omega⟩,List.sum_append]
  congr 1
  have hm : sublist i j (contrib_list l)=(sublist i j l).map (contrib l) := by
    simp only[contrib_list,sublist,List.map_drop,List.map_take]
  rw[hm]
  have he : (sublist i j l).map (contrib l) = (sublist i j l).map (fun _ => contrib l (Znth i l 0)) := by
    apply List.map_congr_left
    intro v hv
    obtain ⟨q,hq,hv⟩ := mem_index (sublist i j l) v hv
    rw[sublist_zlength l i j hi hj] at hq
    rw[Znth_sublist 0 i q j l hi.1 hq] at hv
    rw[←hv,hc (q+i) (by omega)]
  rw[he,List.map_const',List.sum_replicate,nsmul_eq_mul]
  have hz := sublist_zlength l i j hi hj
  change ((sublist i j l).length:Int)*_= _
  rw[show ((sublist i j l).length:Int)=j-i from hz]

theorem max_group_zero (l : List Int) (i : Int) (hm : mono_nondec l)
    (hi : 0 ≤ i ∧ i < Zlength l)
    (hc : ∀ q, i ≤ q ∧ q < Zlength l → Znth q l 0=Znth i l 0) : contrib l (Znth i l 0)=0 := by
  have hn : ¬ l.any (fun v => decide (Znth i l 0 < v))=true := by
    intro h
    obtain ⟨v,hv,hgt⟩ := List.any_eq_true.mp h
    obtain ⟨q,hq,he⟩ := mem_index l v hv
    have hvlt := of_decide_eq_true hgt
    by_cases hqi : q < i
    · have hh:=hm q i hq.1 (by omega) hi.2; omega
    · have hh:=hc q (by omega); omega
  unfold contrib
  rw[if_neg hn]

theorem group_boundary_next (l : List Int) (i j : Int) (hm : mono_nondec l)
    (hi : 0 ≤ i ∧ i < Zlength l) (hj : i ≤ j ∧ j ≤ Zlength l)
    (hc : ∀ q, i ≤ q ∧ q < j → Znth q l 0=Znth i l 0)
    (hne : j < Zlength l → Znth j l 0 ≠ Znth i l 0) : GroupBoundary l j := by
  by_cases he : j=Zlength l
  · exact Or.inr (Or.inl he)
  have hjlt : j < Zlength l := by omega
  have hjgt : i < j := by by_contra h;have hh:i=j:=(by omega);subst j;exact hne hjlt rfl
  have hv:=hm i j hi.1 (by omega) hjlt
  have hlast:=hc (j-1) (by omega)
  exact Or.inr (Or.inr ⟨⟨by omega,hjlt⟩,by have := hne hjlt;omega⟩)

theorem greater_at_group_end (l : List Int) (i j : Int) (hm : mono_nondec l)
    (hi : 0 ≤ i ∧ i ≤ j) (hj : j < Zlength l) (hne : Znth j l 0 ≠ Znth i l 0) :
    l.any (fun v => decide (Znth i l 0 < v))=true := by
  apply List.any_eq_true.mpr
  refine ⟨Znth j l 0,nth_mem l j ⟨by omega,hj⟩,?_⟩
  apply decide_eq_true
  have := hm i j hi.1 hi.2 hj
  omega

theorem quotient_inverse (n g : Int) (hg : 1 ≤ g ∧ g ≤ n) (hn : n ≤ 1000000) :
    (Zfact n/g)%1000000007 =
      ((Zfact n%1000000007)*(Z.pow g 1000000005%1000000007))%1000000007 := by
  have hd : g ∣ Zfact n := by
    have h:=Nat.dvd_factorial (show 0 < g.toNat by omega) (show g.toNat ≤ n.toNat by omega)
    have h': (g.toNat:Int) ∣ (n.toNat.factorial:Int) := Int.natCast_dvd_natCast.mpr h
    rw[Int.toNat_of_nonneg (by omega : 0 ≤ g)] at h'
    exact h'
  obtain ⟨q,hq⟩:=hd
  have hi:=inverse_mul g ⟨hg.1,by omega⟩
  change ((Z.pow g 1000000005%1000000007)*g)%1000000007=1 at hi
  rw[hq,Int.mul_ediv_cancel_left _ (by omega)]
  generalize Z.pow g 1000000005 = inv at hi ⊢
  have he : ((g*q)%1000000007*(inv%1000000007))%1000000007 =
      (q*((inv%1000000007)*g))%1000000007 := by
    rw[Int.mul_emod,Int.emod_emod,←Int.mul_emod]
    congr 1
    ring
  rw[he,Int.mul_emod,hi,Int.mul_one,Int.emod_emod]


theorem factorial_step (i fact : Int) (hi : 1 ≤ i) (hf : 0 ≤ fact)
    (hs : FactorialModState i fact) : FactorialModState (i+1) (Z.rem (fact*i) 1000000007) := by
  unfold FactorialModState at hs ⊢
  rw[Int.add_sub_cancel,rem_eq_mod _ (mul_nonneg hf (by omega)),hs]
  have he : Zfact i = i*Zfact (i-1) := by
    have hh:=zfact_succ (i-1) (by omega)
    simpa only[Int.sub_add_cancel] using hh
  rw[he]
  simp only[Int.mul_emod,Int.emod_emod]
  congr 1
  ring

theorem prefix_update (l : List Int) (i j total share value : Int)
    (hi : 0 ≤ i ∧ i ≤ j) (hj : j ≤ Zlength l)
    (hc : ∀ q, i ≤ q ∧ q < j → Znth q l 0=Znth i l 0)
    (hs : ContribPrefixSum l i total) (hv : value=Znth i l 0)
    (hshare : (value*share)%1000000007=contrib l (Znth i l 0)%1000000007) :
    ContribPrefixSum l j ((total + ((j-i)%1000000007*(value%1000000007))%1000000007*share)%1000000007) := by
  unfold ContribPrefixSum at hs ⊢
  change total=(sublist 0 i (contrib_list l)).sum%1000000007 at hs
  change _=(sublist 0 j (contrib_list l)).sum%1000000007
  rw[prefix_extend l i j hi hj hc]
  have modself (x:Int):Int.ModEq 1000000007 (x%1000000007) x := Int.emod_emod x 1000000007
  have hn: Int.ModEq 1000000007 (((j-i)%1000000007*(value%1000000007))%1000000007) ((j-i)*value) :=
    (modself _).trans ((modself (j-i)).mul (modself value))
  have ht:=hn.mul (show Int.ModEq 1000000007 share share from rfl)
  have he : ((((j-i)%1000000007*(value%1000000007))%1000000007)*share)%1000000007 =
      ((j-i)*contrib l (Znth i l 0))%1000000007 := by
    exact ht.trans ((congrArg (fun z:Int=>z%1000000007) (mul_assoc (j-i) value share)).trans
      ((show Int.ModEq 1000000007 (j-i) (j-i) from rfl).mul hshare))
  rw[Int.add_emod,he]
  rw[hs]
  simp only[Int.add_emod,Int.emod_emod]

theorem share_value (n i fact inv : Int) (hi : 0 ≤ i ∧ i < n) (hn : n ≤ 1000000)
    (hf : 0 ≤ fact) (hinv : 0 ≤ inv) (hs : FactorialModState (n+1) fact)
    (hm : ModPower (Z.rem (n-i) 1000000007) (1000000007-2) inv) :
    Z.rem (Z.rem fact 1000000007*inv) 1000000007=(Zfact n/(n-i))%1000000007 := by
  have hb := rem_bounds fact hf
  rw[rem_eq_mod _ (mul_nonneg hb.1 hinv),rem_eq_mod fact hf]
  have he : Z.rem (n-i) 1000000007=n-i := by
    rw[rem_eq_mod _ (by omega),Int.emod_eq_of_lt (by omega) (by omega)]
  unfold ModPower at hm
  rw[he] at hm
  unfold FactorialModState at hs
  rw[Int.add_sub_cancel] at hs
  rw[hs,Int.emod_emod,hm]
  exact (quotient_inverse n (n-i) ⟨by omega,by omega⟩ hn).symm

theorem product_bounds (a b : Int) (ha : 0 ≤ a ∧ a < 1000000007)
    (hb : 0 ≤ b ∧ b < 1000000007) : 0 ≤ a*b ∧ a*b ≤ 1000000012000000036 := by
  refine ⟨mul_nonneg ha.1 hb.1,?_⟩
  have h := Int.mul_le_mul (show a ≤ 1000000006 by omega) (show b ≤ 1000000006 by omega)
    hb.1 (by omega : 0 ≤ (1000000006:Int))
  exact h

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_lib
