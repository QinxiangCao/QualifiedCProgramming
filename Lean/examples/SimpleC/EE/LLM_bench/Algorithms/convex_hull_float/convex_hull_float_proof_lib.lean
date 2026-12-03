import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib
import Mathlib.Data.List.Perm.Basic

namespace SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_proof_lib
open AUXLib SimpleC.SL.FloatLib
open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

private theorem forall2_eq_iff {A:Type} (xs ys:List A) : Forall2 Eq xs ys ↔ xs=ys := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih => rw [h,ih]
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons a xs ih => exact .cons rfl ih

theorem pointf_same_outside_range_unfold (before cur:List PointF) (lo hi:Int) :
    pointf_same_outside_range before cur lo hi ↔ Zlength before=Zlength cur ∧
    ∀k,(0≤k ∧ k<Zlength before) → (k<lo ∨ hi<k) → Znth k cur default_pointf=Znth k before default_pointf := by
  unfold pointf_same_outside_range
  rw [forall2_eq_iff,List.map_inj_left]
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    intro k hk ho
    apply h k
    apply List.mem_filter.mpr
    refine ⟨(SumLib.In_Zrange 0 (Zlength before) k).mp hk,?_⟩
    simpa only [Bool.or_eq_true,decide_eq_true_eq] using ho
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    intro k hk
    rcases List.mem_filter.mp hk with ⟨hk,ho⟩
    apply h k ((SumLib.In_Zrange 0 (Zlength before) k).mpr hk)
    simpa only [Bool.or_eq_true,decide_eq_true_eq] using ho

theorem pointf_same_outside_range_refl (l:List PointF) (lo hi:Int) : pointf_same_outside_range l l lo hi :=
  (pointf_same_outside_range_unfold l l lo hi).mpr ⟨rfl,by intros; rfl⟩

theorem pointf_same_outside_range_trans (a b c:List PointF) (lo hi:Int)
    (hab:pointf_same_outside_range a b lo hi) (hbc:pointf_same_outside_range b c lo hi):
    pointf_same_outside_range a c lo hi := by
  rcases (pointf_same_outside_range_unfold a b lo hi).mp hab with ⟨hl,h⟩
  rcases (pointf_same_outside_range_unfold b c lo hi).mp hbc with ⟨hl',h'⟩
  apply (pointf_same_outside_range_unfold a c lo hi).mpr
  refine ⟨hl.trans hl',?_⟩
  intro k hk ho
  exact (h' k (by simpa only [←hl] using hk) ho).trans (h k hk ho)

theorem pointf_same_outside_range_weaken (a b:List PointF) (lo hi lo' hi':Int)
    (hl:lo'≤lo) (hh:hi≤hi') (h:pointf_same_outside_range a b lo hi):
    pointf_same_outside_range a b lo' hi' := by
  rcases (pointf_same_outside_range_unfold a b lo hi).mp h with ⟨hlen,h⟩
  exact (pointf_same_outside_range_unfold a b lo' hi').mpr ⟨hlen,by intro k hk ho;exact h k hk (by omega)⟩

theorem pointf_finite_fields (l:List PointF) : pointsf_finite l ↔
    Forall fp32_isFinite (l.map pointf_get_x) ∧ Forall fp32_isFinite (l.map pointf_get_y) := by
  simp only [pointsf_finite,Forall.iff_forall_mem,List.mem_map]
  constructor
  · intro h
    constructor <;> rintro x ⟨p,hp,rfl⟩
    · exact (h p hp).1
    · exact (h p hp).2
  · rintro ⟨hx,hy⟩ p hp
    exact ⟨hx _ ⟨p,hp,rfl⟩,hy _ ⟨p,hp,rfl⟩⟩

theorem pointsf_finite_permutation (a b:List PointF) (h:pointf_permutation a b) (ha:pointsf_finite a) : pointsf_finite b := ha.perm h

theorem all_pointf_cross_finite_permutation (a b:List PointF) (h:pointf_permutation a b) (ha:all_pointf_cross_finite a) : all_pointf_cross_finite b := by
  intro x y z hx hy hz
  exact ha x y z (h.mem_iff.mpr hx) (h.mem_iff.mpr hy) (h.mem_iff.mpr hz)

attribute [local instance] lexOrd
private def fp_key : fp32 → Int × (Int × Int)
  | .B754_zero _ => (0,0,0)
  | .B754_finite false m e _ => (1,e,m.toInt)
  | .B754_finite true m e _ => (-1,-e,-m.toInt)
  | _ => (0,0,0)

private theorem compare_nat_int (m n:Nat) : compare (m:Int) (n:Int) = compare m n := by
  rw [Int.compare_eq_ite_lt,Nat.compare_eq_ite_lt]
  simp only [Int.ofNat_lt]

private theorem compare_neg (a b:Int) : compare (-a) (-b) = (compare a b).swap := by
  rw [Int.compare_swap,Int.compare_eq_ite_lt,Int.compare_eq_ite_lt]
  simp only [neg_lt_neg_iff]

private theorem swap_match (c d:Ordering) :
    (match c with | .eq=>d | x=>x).swap = (match c.swap with | .eq=>d.swap | x=>x) := by
  cases c <;> rfl

private theorem compare_finite_key (a b:fp32) (ha:fp32_isFinite a) (hb:fp32_isFinite b) :
    fp32_compare a b = some (compare (fp_key a) (fp_key b)) := by
  cases a <;> cases b <;> simp only [fp32_isFinite,Flocq.IEEE754.Binary.is_finite,Bool.false_eq_true] at ha hb
  all_goals casesm* Bool
  all_goals simp only [fp32_compare,Flocq.IEEE754.Binary.Bcompare,Flocq.IEEE754.Binary.B2BSN,
    Flocq.IEEE754.BinarySingleNaN.Bcompare,Flocq.IEEE754.BinarySingleNaN.B2SF,
    Coq.Floats.SpecFloat.SFcompare,fp_key,lexOrd,compareLex,compareOn,
    Bool.false_bne,Bool.true_bne,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_false,ite_true,Ordering.then,
    Coq.Numbers.BinNums.positive.toInt,compare_nat_int,compare_neg]
  all_goals norm_num only [Int.reduceNeg,Ordering.swap_lt,Ordering.swap_eq,Ordering.swap_gt]
  all_goals try simp only [Std.ReflOrd.compare_self,Ordering.swap_eq]
  all_goals first | rfl | exact congrArg some (swap_match _ _)

private theorem compare_finite_refl (a:fp32) (ha:fp32_isFinite a) : fp32_compare a a=some .eq := by
  rw [compare_finite_key a a ha ha,Std.ReflOrd.compare_self]

private theorem compare_finite_swap (a b:fp32) (ha:fp32_isFinite a) (hb:fp32_isFinite b) :
    fp32_compare b a = (fp32_compare a b).map Ordering.swap := by
  rw [compare_finite_key a b ha hb,compare_finite_key b a hb ha]
  exact congrArg some (Std.OrientedOrd.eq_swap (a:=fp_key b) (b:=fp_key a))


private theorem replace_nth_set {A:Type} (l:List A) (i:Nat) (v:A): replace_nth i l v=l.set i v := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (List.cons a) (ih i)

private theorem swap_head_perm {A:Type} (a:A) (l:List A) (j:Nat) (d:A) (hj:j<l.length):
    (a::l).Perm (l.getD j d :: replace_nth j l a) := by
  rw [replace_nth_set]
  have hg : l.getD j d=l[j] := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  rw [hg]
  exact ((List.getElem_cons_eraseIdx_perm hj).symm.cons a).trans
    ((List.Perm.swap l[j] a (l.eraseIdx j)).trans ((List.set_perm_cons_eraseIdx hj a).symm.cons l[j]))

private theorem nat_swap_perm {A:Type} (l:List A) (i j:Nat) (d:A)
    (hi:i<l.length) (hj:j<l.length):
    l.Perm (replace_nth j (replace_nth i l (l.getD j d)) (l.getD i d)) := by
  induction l generalizing i j with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a l ih =>
    cases i with
    | zero => cases j with
      | zero => simp only [replace_nth,List.getD_cons_zero];exact List.Perm.refl _
      | succ j =>
        simpa only [replace_nth,List.getD_cons_zero,List.getD_cons_succ] using swap_head_perm a l j d (by simp only [List.length_cons] at hj; omega)
    | succ i => cases j with
      | zero =>
        simpa only [replace_nth,List.getD_cons_zero,List.getD_cons_succ] using swap_head_perm a l i d (by simp only [List.length_cons] at hi; omega)
      | succ j =>
        simpa only [replace_nth,List.getD_cons_succ] using (ih i j (by simp only [List.length_cons] at hi; omega) (by simp only [List.length_cons] at hj; omega)).cons a

theorem pointf_swap_permutation (l:List PointF) (i j:Int)
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l):pointf_permutation l (pointf_swap l i j) := by
  exact nat_swap_perm l i.toNat j.toNat default_pointf (by change 0≤i ∧ i<(l.length:Int) at hi; omega) (by change 0≤j ∧ j<(l.length:Int) at hj; omega)

theorem pointf_swap_length (l:List PointF) (i j:Int):Zlength (pointf_swap l i j)=Zlength l := by
  simp only [pointf_swap,Zlength_replace_Znth]

theorem pointf_swap_same (l:List PointF) (i:Int):pointf_swap l i i=l := by
  simp only [pointf_swap,replace_Znth_Znth]

theorem pointf_swap_other (l:List PointF) (i j k:Int)
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l) (hk:0≤k ∧ k<Zlength l)
    (hki:i≠k) (hkj:j≠k):Znth k (pointf_swap l i j) default_pointf=Znth k l default_pointf := by
  unfold pointf_swap
  rw [Znth_replace_Znth_Diff default_pointf _ j k _ (by simpa only [Zlength_replace_Znth] using hj) (by simpa only [Zlength_replace_Znth] using hk) hkj,
    Znth_replace_Znth_Diff default_pointf l i k _ hi hk hki]

theorem pointf_same_outside_range_swap (before cur:List PointF) (lo hi i j:Int)
    (hs:pointf_same_outside_range before cur lo hi) (hi':lo≤i ∧ i≤hi) (hj':lo≤j ∧ j≤hi)
    (hir:0≤i ∧ i<Zlength cur) (hjr:0≤j ∧ j<Zlength cur):
    pointf_same_outside_range before (pointf_swap cur i j) lo hi := by
  rcases (pointf_same_outside_range_unfold before cur lo hi).mp hs with ⟨hl,hs⟩
  apply (pointf_same_outside_range_unfold before (pointf_swap cur i j) lo hi).mpr
  refine ⟨by rw [pointf_swap_length];exact hl,?_⟩
  intro k hk ho
  rw [pointf_swap_other cur i j k hir hjr (by omega) (by omega) (by omega)]
  exact hs k hk ho

theorem pointsf_finite_Znth (l:List PointF) (i:Int) (h:pointsf_finite l) (hi:0≤i ∧ i<Zlength l):pointf_finite (Znth i l default_pointf) := by
  apply h.mem
  have hn:i.toNat<l.length := by change 0≤i ∧ i<(l.length:Int) at hi;omega
  simpa only [Znth,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn,Option.getD_some] using List.getElem_mem hn


private def point_key (p:PointF) := (fp_key p.pointf_x,fp_key p.pointf_y)
private def order_int : Ordering → Int | .lt=> -1 | .eq=>0 | .gt=>1
private theorem point_compare_key (a b:PointF) (ha:pointf_finite a) (hb:pointf_finite b):
    pointf_cmp_xy a b=order_int (compare (point_key a) (point_key b)) := by
  unfold pointf_cmp_xy
  rw [compare_finite_key _ _ ha.1 hb.1,compare_finite_key _ _ ha.2 hb.2]
  change _ = order_int ((compare (fp_key a.pointf_x) (fp_key b.pointf_x)).then (compare (fp_key a.pointf_y) (fp_key b.pointf_y)))
  cases hx:compare (fp_key a.pointf_x) (fp_key b.pointf_x) <;>
    cases hy:compare (fp_key a.pointf_y) (fp_key b.pointf_y) <;> rfl


private theorem point_compare_le (a b:PointF) (ha:pointf_finite a) (hb:pointf_finite b):
    pointf_cmp_xy a b≤0 ↔ (compare (point_key a) (point_key b)).isLE := by
  rw [point_compare_key a b ha hb]
  cases compare (point_key a) (point_key b) <;> decide

theorem pointf_cmp_xy_le_trans (a b c:PointF) (ha:pointf_finite a) (hb:pointf_finite b) (hc:pointf_finite c)
    (hab:pointf_cmp_xy a b≤0) (hbc:pointf_cmp_xy b c≤0):pointf_cmp_xy a c≤0 := by
  exact (point_compare_le a c ha hc).mpr (Std.TransOrd.isLE_trans ((point_compare_le a b ha hb).mp hab) ((point_compare_le b c hb hc).mp hbc))

theorem pointf_cmp_xy_refl (a:PointF) (ha:pointf_finite a):pointf_cmp_xy a a=0 := by
  rw [point_compare_key a a ha ha,Std.ReflOrd.compare_self];rfl

theorem pointf_cmp_xy_gt_flip (a b:PointF) (ha:pointf_finite a) (hb:pointf_finite b)
    (h:0<pointf_cmp_xy a b):pointf_cmp_xy b a<0 := by
  rw [point_compare_key a b ha hb] at h
  rw [point_compare_key b a hb ha,Std.OrientedOrd.eq_swap (a:=point_key b) (b:=point_key a)]
  cases he:compare (point_key a) (point_key b) <;> simp only [he,order_int,Ordering.swap_lt,Ordering.swap_eq,Ordering.swap_gt] at * <;> omega

theorem pointf_xy_sorted_range_base (l:List PointF) (lo hi:Int) (hf:pointsf_finite l)
    (hl:0≤lo) (hh:hi<Zlength l) (hb:hi≤lo):pointf_xy_sorted_range l lo hi := by
  intro i j hij hj
  have he:i=j := by omega
  subst j
  rw [pointf_cmp_xy_refl _ (pointsf_finite_Znth l i hf (by omega))]


open Flocq.Core.FLX Flocq.Core.Round_NE Flocq.Core.Raux Flocq.Core.Generic_fmt
open Flocq.Core.Zaux Flocq.Core.Defs Coq.Numbers.BinNums Coq.Floats.SpecFloat Flocq.Calc.Round
open Flocq.Core.Float_prop Flocq.Core.Digits
open Flocq.Calc.Bracket hiding location
open Flocq.IEEE754.BinarySingleNaN

private theorem round_mode_zero_local (mode : mode) : round_mode mode 0 = 0 := by
  have h := round_mode_choice_mode mode 0 0 loc_Exact
    (inbetween_Exact _ _ _ (by simp only [abs_zero, Int.cast_zero]))
  rw [Rlt_bool_false 0 0 (le_refl _)] at h
  cases mode <;> simpa only [choice_mode, round_sign_DN, round_sign_UP, round_N,
    cond_incr, cond_Zopp, Bool.false_eq_true, ↓reduceIte] using h

theorem fp32_of_real_zero : fp32_of_real 0 = fp32_zero := by
  have hr : rounded32 mode_NE 0=0 := by
    unfold rounded32 Flocq.Core.Generic_fmt.round scaled_mantissa
    rw [zero_mul,round_mode_zero_local,F2R_0]
  unfold fp32_of_real
  simp only [hr]
  rw [scaled_mantissa_0]
  rw [show Ztrunc 0=0 by simpa only [Int.cast_zero] using Ztrunc_IZR 0]
  rw [Rlt_bool_false 0 0 (le_refl _)]
  rfl

theorem fp32_of_real_zero_finite : fp32_isFinite (fp32_of_real 0) := by
  rw [fp32_of_real_zero]
  rfl

theorem forall_sublist_iff (P:PointF→Prop) (l:List PointF) (lo hi:Int)
    (hl:0≤lo) (hh:hi≤Zlength l) (ho:lo≤hi):
    Forall P (sublist lo hi l) ↔ ∀i,lo≤i ∧ i<hi → P (Znth i l default_pointf) := by
  have hlen:Zlength (sublist lo hi l)=hi-lo := by
    unfold Zlength
    rw [sublist_length lo hi l ⟨hl,ho⟩ hh]
    exact Int.toNat_of_nonneg (by omega)
  rw [Forall_Znth P default_pointf]
  constructor
  · intro h i hi'
    have hv:=h (i-lo) (by rw [hlen];omega)
    rw [Znth_sublist default_pointf lo (i-lo) hi l hl (by omega)] at hv
    simpa only [sub_add_cancel] using hv
  · intro h i hi'
    rw [hlen] at hi'
    rw [Znth_sublist default_pointf lo i hi l hl hi']
    exact h (i+lo) (by omega)

theorem pointf_partition_init (l:List PointF) (lo hi:Int):
    pointf_xy_partition_scan_inv l l lo hi (Znth hi l default_pointf) (lo-1) lo := by
  unfold pointf_xy_partition_scan_inv
  refine ⟨List.Perm.refl _,pointf_same_outside_range_refl _ _ _,rfl,?_,?_⟩ <;>
    simp only [Int.sub_add_cancel,Zsublist_nil l lo lo (le_refl _)] <;> exact .nil

theorem pointf_partition_step_gt (before cur:List PointF) (lo hi split scan:Int) (pivot:PointF)
    (hl:0≤lo) (hs:lo-1≤split) (hsc:split<scan) (hh:scan<hi) (hn:hi<Zlength cur)
    (hinv:pointf_xy_partition_scan_inv before cur lo hi pivot split scan)
    (hcmp:pointf_cmp_xy pivot (Znth scan cur default_pointf)<0):
    pointf_xy_partition_scan_inv before cur lo hi pivot split (scan+1) := by
  rcases hinv with ⟨hp,ho,hpiv,hleft,hright⟩
  refine ⟨hp,ho,hpiv,hleft,?_⟩
  apply (forall_sublist_iff _ cur (split+1) (scan+1) (by omega) (by omega) (by omega)).mpr
  intro i hi'
  by_cases he:i=scan
  · subst i;exact hcmp
  · exact (forall_sublist_iff _ cur (split+1) scan (by omega) (by omega) (by omega)).mp hright i (by omega)


theorem pointf_swap_at_left (l:List PointF) (i j:Int) (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l):
    Znth i (pointf_swap l i j) default_pointf=Znth j l default_pointf := by
  by_cases he:i=j
  · subst j;rw [pointf_swap_same]
  · unfold pointf_swap
    rw [Znth_replace_Znth_Diff default_pointf _ j i _ (by simpa only [Zlength_replace_Znth] using hj) (by simpa only [Zlength_replace_Znth] using hi) (Ne.symm he),Znth_replace_Znth_Same _ _ _ _ hi]

theorem pointf_swap_at_right (l:List PointF) (i j:Int) (hj:0≤j ∧ j<Zlength l):
    Znth j (pointf_swap l i j) default_pointf=Znth i l default_pointf := by
  unfold pointf_swap
  rw [Znth_replace_Znth_Same _ _ _ _ (by simpa only [Zlength_replace_Znth] using hj)]

theorem pointf_partition_step_le (before cur:List PointF) (lo hi split scan:Int) (pivot:PointF)
    (hl:0≤lo) (hs:lo-1≤split) (hsc:split<scan) (hh:scan<hi) (hn:hi<Zlength cur)
    (hinv:pointf_xy_partition_scan_inv before cur lo hi pivot split scan)
    (hcmp:pointf_cmp_xy (Znth scan cur default_pointf) pivot≤0):
    pointf_xy_partition_scan_inv before (pointf_swap cur (split+1) scan) lo hi pivot (split+1) (scan+1) := by
  rcases hinv with ⟨hp,ho,hpiv,hleft,hright⟩
  have his:0≤split+1 ∧ split+1<Zlength cur := by omega
  have hjs:0≤scan ∧ scan<Zlength cur := by omega
  refine ⟨hp.trans (pointf_swap_permutation _ _ _ his hjs),
    pointf_same_outside_range_swap _ _ _ _ _ _ ho (by omega) (by omega) his hjs,?_,?_,?_⟩
  · rw [pointf_swap_other cur (split+1) scan hi his hjs (by omega) (by omega) (by omega)]
    exact hpiv
  · apply (forall_sublist_iff _ _ lo (split+1+1) hl (by rw [pointf_swap_length];omega) (by omega)).mpr
    intro k hk
    by_cases he:k=split+1
    · subst k;rw [pointf_swap_at_left _ _ _ his hjs];exact hcmp
    · rw [pointf_swap_other cur (split+1) scan k his hjs (by omega) (by omega) (by omega)]
      exact (forall_sublist_iff _ cur lo (split+1) hl (by omega) (by omega)).mp hleft k (by omega)
  · apply (forall_sublist_iff _ _ (split+1+1) (scan+1) (by omega) (by rw [pointf_swap_length];omega) (by omega)).mpr
    intro k hk
    by_cases he:k=scan
    · subst k;rw [pointf_swap_at_right _ _ _ hjs]
      exact (forall_sublist_iff _ cur (split+1) scan (by omega) (by omega) (by omega)).mp hright (split+1) (by omega)
    · rw [pointf_swap_other cur (split+1) scan k his hjs (by omega) (by omega) (by omega)]
      exact (forall_sublist_iff _ cur (split+1) scan (by omega) (by omega) (by omega)).mp hright k (by omega)


theorem pointf_list_ext (l r:List PointF) (d:PointF) (hl:Zlength l=Zlength r)
    (h:∀i,0≤i ∧ i<Zlength l → Znth i l d=Znth i r d):l=r := by
  apply List.ext_getElem (by change (l.length:Int)=(r.length:Int) at hl;omega)
  intro i hi hj
  have hv:=h (i:Int) (by change 0≤(i:Int) ∧ (i:Int)<(l.length:Int);omega)
  simpa only [Znth,Int.toNat_natCast,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using hv

theorem pointf_Znth_replace (l:List PointF) (i j:Int) (d v:PointF)
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l):
    Znth j (replace_Znth i v l) d=if i=j then v else Znth j l d := by
  split
  · rename_i he;subst j;exact Znth_replace_Znth_Same d l i v hi
  · rename_i he;exact Znth_replace_Znth_Diff d l i j v hi hj he


theorem pointf_partition_final (before cur:List PointF) (lo hi split:Int) (pivot:PointF)
    (hl:0≤lo) (hs:lo-1≤split) (hsc:split<hi) (hn:hi<Zlength cur)
    (hinv:pointf_xy_partition_scan_inv before cur lo hi pivot split hi):
    pointf_xy_partitioned_at (pointf_swap cur (split+1) hi) lo hi (split+1) := by
  rcases hinv with ⟨hp,ho,hpiv,hleft,hright⟩
  have his:0≤split+1 ∧ split+1<Zlength cur := by omega
  have hjs:0≤hi ∧ hi<Zlength cur := by omega
  unfold pointf_xy_partitioned_at
  rw [pointf_swap_at_left _ _ _ his hjs,hpiv]
  refine ⟨⟨by omega,by omega⟩,?_,?_⟩
  · apply (forall_sublist_iff _ _ lo (split+1) hl (by rw [pointf_swap_length];omega) (by omega)).mpr
    intro k hk
    rw [pointf_swap_other cur (split+1) hi k his hjs (by omega) (by omega) (by omega)]
    exact (forall_sublist_iff _ cur lo (split+1) hl (by omega) (by omega)).mp hleft k hk
  · apply (forall_sublist_iff _ _ (split+1+1) (hi+1) (by omega) (by rw [pointf_swap_length];omega) (by omega)).mpr
    intro k hk
    by_cases he:k=hi
    · subst k;rw [pointf_swap_at_right _ _ _ hjs]
      exact (forall_sublist_iff _ cur (split+1) hi (by omega) (by omega) (by omega)).mp hright (split+1) (by omega)
    · rw [pointf_swap_other cur (split+1) hi k his hjs (by omega) (by omega) (by omega)]
      exact (forall_sublist_iff _ cur (split+1) hi (by omega) (by omega) (by omega)).mp hright k (by omega)

theorem pointf_xy_sorted_range_ext (a b:List PointF) (lo hi:Int)
    (h:∀k,lo≤k ∧ k≤hi → Znth k a default_pointf=Znth k b default_pointf)
    (hs:pointf_xy_sorted_range a lo hi):pointf_xy_sorted_range b lo hi := by
  intro i j hij hj
  rw [←h i (by omega),←h j (by omega)]
  exact hs i j hij hj

theorem pointf_xy_sorted_range_from_partition (l:List PointF) (lo hi pivot:Int)
    (hf:pointsf_finite l) (hl:0≤lo) (hh:hi<Zlength l)
    (hp:pointf_xy_partitioned_at l lo hi pivot)
    (hleft:pointf_xy_sorted_range l lo (pivot-1))
    (hright:pointf_xy_sorted_range l (pivot+1) hi):pointf_xy_sorted_range l lo hi := by
  rcases hp with ⟨hpr,hpl,hpg⟩
  have leftle:∀i,lo≤i ∧ i≤pivot → pointf_cmp_xy (Znth i l default_pointf) (Znth pivot l default_pointf)≤0 := by
    intro i hi'
    by_cases he:i=pivot
    · subst i;rw [pointf_cmp_xy_refl _ (pointsf_finite_Znth l pivot hf (by omega))]
    · exact (forall_sublist_iff _ l lo pivot hl (by omega) (by omega)).mp hpl i (by omega)
  have rightle:∀j,pivot≤j ∧ j≤hi → pointf_cmp_xy (Znth pivot l default_pointf) (Znth j l default_pointf)≤0 := by
    intro j hj
    by_cases he:j=pivot
    · subst j;rw [pointf_cmp_xy_refl _ (pointsf_finite_Znth l pivot hf (by omega))]
    · have ht := (forall_sublist_iff _ l (pivot+1) (hi+1) (by omega) (by omega) (by omega)).mp hpg j (by omega)
      omega
  intro i j hij hj
  by_cases hji:j<pivot
  · exact hleft i j hij (by omega)
  · by_cases hip:pivot<i
    · exact hright i j (by omega) hj
    · exact pointf_cmp_xy_le_trans _ _ _ (pointsf_finite_Znth l i hf (by omega)) (pointsf_finite_Znth l pivot hf (by omega)) (pointsf_finite_Znth l j hf (by omega)) (leftle i (by omega)) (rightle j (by omega))


theorem pointf_pop_trace_subset (p:PointF) (before after:List PointF)
    (h:pointf_pop_trace p before after):after⊆before := by
  induction h with
  | refl => exact fun _ h=>h
  | @tail b c ht hs ih =>
    rcases hs with ⟨_,_,rfl⟩
    exact fun _ h=>ih (List.dropLast_subset b h)

theorem pointf_pop_trace_positive (p:PointF) (before after:List PointF)
    (hb:0<Zlength before) (h:pointf_pop_trace p before after):0<Zlength after := by
  induction h with
  | refl => exact hb
  | @tail b c ht hs ih =>
    rcases hs with ⟨h2,_,rfl⟩
    change (0:Int)<(b.dropLast.length:Int)
    rw [List.length_dropLast]
    change 2≤(b.length:Int) at h2
    omega

theorem pointf_upper_trace_subset (bound:Int) (p:PointF) (before after:List PointF)
    (h:pointf_upper_pop_trace bound p before after):after⊆before := by
  induction h with
  | refl => exact fun _ h=>h
  | @tail b c ht hs ih =>
    rcases hs with ⟨_,_,_,rfl⟩
    exact fun _ h=>ih (List.dropLast_subset b h)

theorem pointf_upper_trace_length (bound:Int) (p:PointF) (before after:List PointF)
    (h:pointf_upper_pop_trace bound p before after):Zlength after≤Zlength before := by
  induction h with
  | refl => exact le_refl _
  | @tail b c ht hs ih =>
    rcases hs with ⟨_,_,_,rfl⟩
    change (b.dropLast.length:Int)≤_ 
    rw [List.length_dropLast]
    change (b.length:Int)≤_ at ih
    omega

private theorem scan_subset (step:List PointF→PointF→List PointF→Prop)
    (hstep:∀before p after,step before p after → after⊆before++[p])
    (initial:List PointF) (state:List PointF×List PointF)
    (h:Relation.ReflTransGen (pointf_scan_transition step) ([],initial) state):
    state.2⊆initial++state.1 := by
  induction h with
  | refl => simpa only [List.append_nil] using (show initial⊆initial from fun _ h=>h)
  | @tail b c ht hs ih =>
    rcases hs with ⟨p,hc,hp⟩
    intro x hx
    rcases List.mem_append.mp (hstep _ _ _ hp hx) with hb | hp
    · rcases List.mem_append.mp (ih hb) with hi | hb
      · exact List.mem_append_left _ hi
      · rw [hc];exact List.mem_append_right _ (List.mem_append_left _ hb)
    · rw [hc];exact List.mem_append_right _ (List.mem_append_right _ hp)

theorem pointf_scan_from_subset (initial input after:List PointF)
    (h:pointf_scan_from initial input after):after⊆initial++input := by
  apply scan_subset pointf_scan_step _ initial (input,after) h
  rintro before p after ⟨reduced,⟨ht,_⟩,rfl⟩ x hx
  rcases List.mem_append.mp hx with hr | hp
  · exact List.mem_append_left _ (pointf_pop_trace_subset p before reduced ht hr)
  · exact List.mem_append_right _ hp

theorem pointf_upper_scan_from_subset (bound:Int) (initial input after:List PointF)
    (h:pointf_upper_scan_from bound initial input after):after⊆initial++input := by
  apply scan_subset (pointf_upper_scan_step bound) _ initial (input,after) h
  rintro before p after ⟨reduced,⟨ht,_⟩,rfl⟩ x hx
  rcases List.mem_append.mp hx with hr | hp
  · exact List.mem_append_left _ (pointf_upper_trace_subset bound p before reduced ht hr)
  · exact List.mem_append_right _ hp

theorem pointf_scan_from_snoc (initial input before after:List PointF) (p:PointF)
    (h:pointf_scan_from initial input before) (hs:pointf_scan_step before p after):
    pointf_scan_from initial (input++[p]) after := h.tail ⟨p,rfl,hs⟩

theorem pointf_upper_scan_from_snoc (bound:Int) (initial input before after:List PointF) (p:PointF)
    (h:pointf_upper_scan_from bound initial input before) (hs:pointf_upper_scan_step bound before p after):
    pointf_upper_scan_from bound initial (input++[p]) after := h.tail ⟨p,rfl,hs⟩

theorem pointf_lower_scan_append (sorted before chain:List PointF) (read top:Int)
    (hr:0≤read ∧ read<Zlength sorted)
    (h:pointf_lower_pop_inv sorted before chain read top)
    (hs:pointf_pop_stopped (Znth read sorted default_pointf) chain):
    pointf_lower_scan_inv sorted (chain++[Znth read sorted default_pointf]) (read+1) (top+1) := by
  unfold pointf_lower_scan_inv
  rw [sublist_split 0 (read+1) read sorted (by omega) (by omega),sublist_single default_pointf read sorted hr]
  exact pointf_scan_from_snoc [] _ before _ _ h.1 ⟨chain,⟨h.2,hs⟩,rfl⟩


theorem pointf_scan_length (input after:List PointF) (h:pointf_scan_from [] input after):
    min 2 (Zlength input)≤Zlength after := by
  have general (state:List PointF×List PointF)
      (ht:Relation.ReflTransGen (pointf_scan_transition pointf_scan_step) ([],[]) state):
      min 2 (Zlength state.1)≤Zlength state.2 := by
    induction ht with
    | refl => simp only [Zlength_nil,min_self];omega
    | @tail b c ht hs ih =>
      rcases hs with ⟨p,hinput,reduced,⟨hpop,hstop⟩,hout⟩
      rw [hinput,hout,Zlength_app,Zlength_app,Zlength_cons,Zlength_nil]
      have hb:=Zlength_nonneg b.1
      have hr:=Zlength_nonneg reduced
      by_cases he:Zlength b.1=0
      · rw [he];omega
      · have hpos:0<Zlength b.2 := by omega
        have hpos':=pointf_pop_trace_positive p b.2 reduced hpos hpop
        omega
  exact general (input,after) h

theorem pointf_lower_pop_member (sorted before chain:List PointF) (read top:Int)
    (h:pointf_lower_pop_inv sorted before chain read top):chain⊆sorted := by
  intro p hp
  have hb:=pointf_pop_trace_subset _ before chain h.2 hp
  have hs:=pointf_scan_from_subset [] _ before h.1 hb
  simp only [List.nil_append] at hs
  exact (List.take_sublist read.toNat sorted).subset ((List.drop_sublist 0 _).subset hs)

theorem pointf_lower_pop_positive (sorted before chain:List PointF) (read top:Int)
    (hr:0<read) (hh:read≤Zlength sorted)
    (h:pointf_lower_pop_inv sorted before chain read top):0<Zlength chain := by
  have hl:Zlength (sublist 0 read sorted)=read := by
    unfold Zlength
    rw [sublist_length 0 read sorted (by omega) hh]
    simpa only [Int.sub_zero] using Int.toNat_of_nonneg (show 0≤read by omega)
  have hs:=pointf_scan_length _ before h.1
  rw [hl] at hs
  exact pointf_pop_trace_positive _ before chain (by omega) h.2


theorem pointf_sublist_length (l:List PointF) (lo hi:Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength l):
    Zlength (sublist lo hi l)=hi-lo := by
  unfold Zlength
  rw [sublist_length lo hi l hl hh]
  exact Int.toNat_of_nonneg (by omega)

theorem pointf_sublist_ext (a b:List PointF) (lo hi:Int)
    (hlen:Zlength a=Zlength b) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength a)
    (he:∀k,lo≤k ∧ k<hi → Znth k a default_pointf=Znth k b default_pointf):
    sublist lo hi a=sublist lo hi b := by
  apply pointf_list_ext _ _ default_pointf
  · rw [pointf_sublist_length a lo hi hl hh,pointf_sublist_length b lo hi hl (by omega)]
  · intro k hk
    rw [pointf_sublist_length a lo hi hl hh] at hk
    rw [Znth_sublist default_pointf lo k hi a hl.1 hk,Znth_sublist default_pointf lo k hi b hl.1 hk]
    exact he (k+lo) (by omega)

theorem pointf_list_decompose (l:List PointF) (lo hi:Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength l):
    l=sublist 0 lo l++(sublist lo hi l++sublist hi (Zlength l) l) := by
  rw [←sublist_split lo (Zlength l) hi l hl ⟨hh,le_refl _⟩,
      ←sublist_split 0 (Zlength l) lo l ⟨by omega,hl.1⟩ ⟨by omega,le_refl _⟩]
  exact (sublist_self l (Zlength l) rfl).symm

theorem pointf_middle_permutation (a b:List PointF) (lo hi:Int)
    (hp:pointf_permutation a b) (hs:pointf_same_outside_range a b lo hi)
    (hl:0≤lo ∧ lo≤hi+1) (hh:hi+1≤Zlength a):
    pointf_permutation (sublist lo (hi+1) a) (sublist lo (hi+1) b) := by
  rcases (pointf_same_outside_range_unfold a b lo hi).mp hs with ⟨hlen,he⟩
  have hpre:sublist 0 lo a=sublist 0 lo b := pointf_sublist_ext a b 0 lo hlen (by omega) (by omega) (by intro k hk;exact (he k (by omega) (by omega)).symm)
  have hsuf:sublist (hi+1) (Zlength a) a=sublist (hi+1) (Zlength b) b := by
    rw [←hlen]
    exact pointf_sublist_ext a b (hi+1) (Zlength a) hlen (by omega) (le_refl _) (by intro k hk;exact (he k (by omega) (by omega)).symm)
  have hpa:=pointf_list_decompose a lo (hi+1) hl hh
  have hpb:=pointf_list_decompose b lo (hi+1) hl (by omega)
  unfold pointf_permutation at *
  conv at hp => lhs;rw [hpa]
  conv at hp => rhs;rw [hpb]
  rw [hpre,hsuf,List.perm_append_left_iff,List.perm_append_right_iff] at hp
  exact hp

theorem pointf_partition_preserved_left (a b:List PointF) (lo hi pivot:Int)
    (hp:pointf_permutation a b) (hs:pointf_same_outside_range a b lo (pivot-1))
    (hl:0≤lo) (hh:hi<Zlength a) (hpart:pointf_xy_partitioned_at a lo hi pivot):
    pointf_xy_partitioned_at b lo hi pivot := by
  rcases (pointf_same_outside_range_unfold a b lo (pivot-1)).mp hs with ⟨hlen,he⟩
  rcases hpart with ⟨hr,hleft,hright⟩
  have heq:=he pivot (by omega) (by omega)
  have hmid:=pointf_middle_permutation a b lo (pivot-1) hp hs (by omega) (by omega)
  simp only [Int.sub_add_cancel] at hmid
  unfold pointf_xy_partitioned_at
  rw [heq]
  refine ⟨hr,hleft.perm hmid,?_⟩
  have hsuf:sublist (pivot+1) (hi+1) b=sublist (pivot+1) (hi+1) a :=
    pointf_sublist_ext b a (pivot+1) (hi+1) hlen.symm (by omega) (by omega) (by intro k hk;exact he k (by omega) (by omega))
  rw [hsuf];exact hright

theorem pointf_partition_preserved_right (a b:List PointF) (lo hi pivot:Int)
    (hp:pointf_permutation a b) (hs:pointf_same_outside_range a b (pivot+1) hi)
    (hl:0≤lo) (hh:hi<Zlength a) (hpart:pointf_xy_partitioned_at a lo hi pivot):
    pointf_xy_partitioned_at b lo hi pivot := by
  rcases (pointf_same_outside_range_unfold a b (pivot+1) hi).mp hs with ⟨hlen,he⟩
  rcases hpart with ⟨hr,hleft,hright⟩
  have heq:=he pivot (by omega) (by omega)
  have hmid:=pointf_middle_permutation a b (pivot+1) hi hp hs (by omega) (by omega)
  unfold pointf_xy_partitioned_at
  rw [heq]
  refine ⟨hr,?_,hright.perm hmid⟩
  have hpre:sublist lo pivot b=sublist lo pivot a :=
    pointf_sublist_ext b a lo pivot hlen.symm (by omega) (by omega) (by intro k hk;exact he k (by omega) (by omega))
  rw [hpre];exact hleft


theorem pointf_Znth_mem (l:List PointF) (i:Int) (d:PointF) (hi:0≤i ∧ i<Zlength l):Znth i l d∈l := by
  have hn:i.toNat<l.length := by change 0≤i ∧ i<(l.length:Int) at hi;omega
  simpa only [Znth,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn,Option.getD_some] using List.getElem_mem hn

theorem pointf_Znth_mem_prefix (l:List PointF) (i k:Int) (d:PointF)
    (hi:0≤i ∧ i<k) (hk:k≤Zlength l):Znth i l d∈sublist 0 k l := by
  have hm:=pointf_Znth_mem (sublist 0 k l) i d (by rw [pointf_sublist_length l 0 k (by omega) hk];omega)
  rw [Znth_sublist d 0 i k l (le_refl _) (by omega),Int.add_zero] at hm
  exact hm

theorem pointf_upper_pop_member (sorted lower before chain:List PointF) (read top lower_n:Int)
    (h:pointf_upper_pop_inv sorted lower before chain read top lower_n):chain⊆sorted := by
  intro p hp
  have hb:=pointf_upper_trace_subset lower_n _ before chain h.2.1 hp
  have hs:=pointf_upper_scan_from_subset lower_n lower _ before h.1.2.2 hb
  rcases List.mem_append.mp hs with hl | hr
  · have hi:=pointf_scan_from_subset [] sorted lower h.1.2.1 hl
    simpa only [List.nil_append] using hi
  · have hi:=List.mem_reverse.mp hr
    exact (List.take_sublist _ sorted).subset ((List.drop_sublist _ _).subset hi)

theorem pointsf_finite_replace (l:List PointF) (i:Int) (v:PointF)
    (hl:pointsf_finite l) (hv:pointf_finite v):pointsf_finite (replace_Znth i v l) := by
  unfold pointsf_finite at *
  apply (Forall_Znth pointf_finite default_pointf _).mpr
  intro k hk
  simp only [Zlength_replace_Znth] at hk
  by_cases hi:i.toNat<l.length
  · have hix:0≤(i.toNat:Int) ∧ (i.toNat:Int)<Zlength l := by change 0≤(i.toNat:Int) ∧ (i.toNat:Int)<(l.length:Int);omega
    have he:replace_Znth i v l=replace_Znth (i.toNat:Int) v l := by simp only [replace_Znth,Int.toNat_natCast]
    rw [he,pointf_Znth_replace l (i.toNat:Int) k default_pointf v hix hk]
    split
    · exact hv
    · exact (Forall_Znth pointf_finite default_pointf l).mp hl k hk
  · have he:replace_Znth i v l=l := by
      change replace_nth i.toNat l v=l
      rw [replace_nth_set,List.set_eq_of_length_le (by omega)]
    rw [he]
    exact (Forall_Znth pointf_finite default_pointf l).mp hl k hk


theorem pointf_prefix_prefix (l:List PointF) (i j:Int) (hi:0≤i) (hij:i≤j):
    sublist 0 i (sublist 0 j l)=sublist 0 i l := by
  simp only [sublist,Int.toNat_zero,List.drop_zero,List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem pointf_prefix_append (a b:List PointF) (i:Int) (hi:0≤i ∧ i≤Zlength a):
    sublist 0 i (a++b)=sublist 0 i a := by
  simp only [sublist,Int.toNat_zero,List.drop_zero]
  apply List.take_append_of_le_length
  change 0≤i ∧ i≤(a.length:Int) at hi
  omega

theorem pointf_prefix_dropLast (l:List PointF) (k:Int) (hk:0<k ∧ k≤Zlength l):
    (sublist 0 k l).dropLast=sublist 0 (k-1) l := by
  simp only [sublist,Int.toNat_zero,List.drop_zero,List.dropLast_eq_take,List.take_take,List.length_take]
  have hkn:k.toNat≤l.length := by change 0<k ∧ k≤(l.length:Int) at hk;omega
  rw [Nat.min_eq_left hkn,Nat.min_eq_left (Nat.sub_le _ _)]
  congr 1
  omega

theorem pointf_replace_twice (l:List PointF) (k:Int) (a b:PointF):
    replace_Znth k b (replace_Znth k a l)=replace_Znth k b l := by
  simp only [replace_Znth,replace_nth_set,List.set_set]

theorem pointf_store_pair (l:List PointF) (k:Int) (v d:PointF) (hk:0≤k ∧ k<Zlength l):
    replace_Znth k (pointf_mk (pointf_get_x (Znth k (replace_Znth k (pointf_mk (pointf_get_x v) (pointf_get_y (Znth k l d))) l) d)) (pointf_get_y v))
      (replace_Znth k (pointf_mk (pointf_get_x v) (pointf_get_y (Znth k l d))) l)=replace_Znth k v l := by
  rw [Znth_replace_Znth_Same d l k _ hk]
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_replace_twice]

theorem pointf_sublist_replace_prefix (l:List PointF) (k:Int) (v:PointF):
    sublist 0 k (replace_Znth k v l)=sublist 0 k l := by
  simp only [sublist,Int.toNat_zero,List.drop_zero,replace_Znth,replace_nth_set]
  exact List.take_set_of_le (le_refl _)

theorem pointf_prefix_store_snoc (l:List PointF) (k:Int) (v:PointF) (hk:0≤k ∧ k<Zlength l):
    sublist 0 (k+1) (replace_Znth k v l)=sublist 0 k l++[v] := by
  rw [sublist_split 0 (k+1) k _ (by omega) (by rw [Zlength_replace_Znth];omega),
    pointf_sublist_replace_prefix,sublist_single default_pointf k _ (by rw [Zlength_replace_Znth];omega),
    Znth_replace_Znth_Same default_pointf l k v hk]

theorem pointf_real_literal_zero:fp32_of_real (0.0:Real)=fp32_zero := by
  convert fp32_of_real_zero using 1 <;> norm_num

theorem fp32_le_not_gt (a b:fp32) (h:fp32_le a b):¬fp32_gt a b := by
  unfold fp32_le fp32_gt at *
  cases hc:fp32_compare a b with
  | none => simp only [hc] at h
  | some c => cases c <;> simp only [hc] at h ⊢ <;> first | contradiction | decide

theorem pointf_cross_prefix (sorted hull:List PointF) (i k:Int) (d:PointF)
    (hi:0≤i ∧ i<Zlength sorted) (hk:2≤k ∧ k≤Zlength hull):
    pointf_cross (Znth (Zlength (sublist 0 k hull)-2) (sublist 0 k hull) default_pointf)
      (Znth (Zlength (sublist 0 k hull)-1) (sublist 0 k hull) default_pointf) (Znth i sorted default_pointf)=
    pointf_cross (Znth (k-2) hull d) (Znth (k-1) hull d) (Znth i sorted d) := by
  rw [pointf_sublist_length hull 0 k (by omega) hk.2,Int.sub_zero]
  rw [Znth_sublist default_pointf 0 (k-2) k hull (le_refl _) (by omega),
    Znth_sublist default_pointf 0 (k-1) k hull (le_refl _) (by omega)]
  simp only [Int.add_zero]
  rw [Znth_indep hull (k-2) default_pointf d (by omega),Znth_indep hull (k-1) default_pointf d (by omega),Znth_indep sorted i default_pointf d hi]

theorem pointf_lower_pop_drop (sorted before hull:List PointF) (i k:Int)
    (hk:2≤k ∧ k≤Zlength hull) (h:pointf_lower_pop_inv sorted before (sublist 0 k hull) i k)
    (hc:¬pointf_ccw (Znth (k-2) hull default_pointf) (Znth (k-1) hull default_pointf) (Znth i sorted default_pointf)):
    pointf_lower_pop_inv sorted before (sublist 0 (k-1) hull) i (k-1) := by
  refine ⟨h.1,h.2.tail ?_⟩
  refine ⟨?_,?_,?_⟩
  · rw [pointf_sublist_length hull 0 k (by omega) hk.2];omega
  · rw [pointf_sublist_length hull 0 k (by omega) hk.2,Int.sub_zero]
    rw [Znth_sublist default_pointf 0 (k-2) k hull (le_refl _) (by omega),Znth_sublist default_pointf 0 (k-1) k hull (le_refl _) (by omega)]
    simpa only [Int.add_zero] using hc
  · exact (pointf_prefix_dropLast hull k (by omega)).symm

theorem pointf_reverse_sublist_snoc (l:List PointF) (i hi:Int) (hr:0≤i ∧ i<hi) (hh:hi≤Zlength l):
    (sublist i hi l).reverse=(sublist (i+1) hi l).reverse++[Znth i l default_pointf] := by
  rw [sublist_split i hi (i+1) l (by omega) (by omega),sublist_single default_pointf i l (by omega),List.reverse_append,List.reverse_singleton]

theorem pointf_upper_scan_append (sorted lower before chain:List PointF) (i top bound:Int)
    (hi:0≤i ∧ i<Zlength sorted-1) (hb:0≤bound ∧ bound≤Zlength chain)
    (h:pointf_upper_pop_inv sorted lower before chain i top bound)
    (hs:pointf_upper_pop_stopped bound (Znth i sorted default_pointf) chain):
    pointf_upper_scan_inv sorted lower (chain++[Znth i sorted default_pointf]) i (top+1) bound := by
  refine ⟨?_,h.1.2.1,?_⟩
  · rw [pointf_prefix_append chain _ bound hb];exact h.2.2
  · rw [pointf_reverse_sublist_snoc sorted i (Zlength sorted-1) hi (by omega)]
    exact pointf_upper_scan_from_snoc bound lower _ before _ _ h.1.2.2 ⟨chain,⟨h.2.1,hs⟩,rfl⟩


theorem pointf_upper_pop_drop (sorted lower before hull:List PointF) (i k bound:Int)
    (hk:2≤k ∧ k≤Zlength hull) (hb:0≤bound ∧ bound<k)
    (h:pointf_upper_pop_inv sorted lower before (sublist 0 k hull) i k bound)
    (hc:¬pointf_ccw (Znth (k-2) hull default_pointf) (Znth (k-1) hull default_pointf) (Znth i sorted default_pointf)):
    pointf_upper_pop_inv sorted lower before (sublist 0 (k-1) hull) i (k-1) bound := by
  refine ⟨h.1,h.2.1.tail ?_,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · rw [pointf_sublist_length hull 0 k (by omega) hk.2];omega
    · rw [pointf_sublist_length hull 0 k (by omega) hk.2];omega
    · rw [pointf_sublist_length hull 0 k (by omega) hk.2,Int.sub_zero]
      rw [Znth_sublist default_pointf 0 (k-2) k hull (le_refl _) (by omega),Znth_sublist default_pointf 0 (k-1) k hull (le_refl _) (by omega)]
      simpa only [Int.add_zero] using hc
    · exact (pointf_prefix_dropLast hull k (by omega)).symm
  · rw [pointf_prefix_prefix hull bound (k-1) hb.1 (by omega)]
    have he:=h.2.2
    rw [pointf_prefix_prefix hull bound k hb.1 (by omega)] at he
    exact he


end SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_proof_lib
