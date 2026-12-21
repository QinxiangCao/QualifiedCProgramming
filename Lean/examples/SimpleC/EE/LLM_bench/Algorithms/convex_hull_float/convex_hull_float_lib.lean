import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program
import SimpleC.SL.CNotation
import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import AUXLib.MonotonicList
import Mathlib.Logic.Relation

namespace SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic SimpleC.SL.FloatLib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

structure PointF where
  pointf_x : fp32
  pointf_y : fp32

def pointf_mk : fp32 → fp32 → PointF := PointF.mk
def pointf_get_x (p : PointF) : fp32 := p.pointf_x
def pointf_get_y (p : PointF) : fp32 := p.pointf_y
def default_pointf : PointF := pointf_mk fp32_zero fp32_zero
instance : Inhabited PointF := ⟨default_pointf⟩

class PointFSize [env : CEnv] [arch : SacArchContext] : Prop where
  size_eq : @sizeof_front_end_type? env arch (FET_struct "PointF") = some 8

instance (va : String → addr) (vt : String → c_object_type) :
    @PointFSize (convex_hull_float_def_h_program.ProgramCEnv va vt) ⟨SimpleC.SL.CArch.Arch32⟩ :=
  @PointFSize.mk (convex_hull_float_def_h_program.ProgramCEnv va vt) ⟨SimpleC.SL.CArch.Arch32⟩
    (convex_hull_float_def_h_program.sizeof_struct_PointF_1 va vt)

instance (va : String → addr) (vt : String → c_object_type) :
    @PointFSize (convex_hull_float_c_program.ProgramCEnv va vt) ⟨SimpleC.SL.CArch.Arch32⟩ :=
  @PointFSize.mk (convex_hull_float_c_program.ProgramCEnv va vt) ⟨SimpleC.SL.CArch.Arch32⟩
    (convex_hull_float_c_program.sizeof_struct_PointF_1 va vt)

variable [CEnv] [SacArchContext] [PointFSize]


theorem sizeof_PointF : sizeof(struct "PointF") = 8 := by
  change (sizeof_front_end_type? (FET_struct "PointF")).getD 0 = 8
  rw [PointFSize.size_eq]
  rfl

noncomputable def store_pointf (p : Int) (pt : PointF) : Assertion :=
  (&(p # struct "PointF" ->ₛ "x") # Float |-> pt.pointf_x) **
  (&(p # struct "PointF" ->ₛ "y") # Float |-> pt.pointf_y)
noncomputable def undef_pointf (p : Int) : Assertion :=
  (&(p # struct "PointF" ->ₛ "x") # Float |->_) **
  (&(p # struct "PointF" ->ₛ "y") # Float |->_)
noncomputable def store_pointf_x_bits (p bits : Int) : Assertion :=
  (p # Float |-> fp32_of_bits bits)
noncomputable def store_pointf_y_bits (p bits : Int) : Assertion :=
  (p # Float |-> fp32_of_bits bits)

theorem fp32_of_bits_of_fp32 (v : fp32) : fp32_of_bits (bits_of_fp32 v) = v := by
  exact Flocq.IEEE754.Bits.binary_float_of_bits_of_binary_float 23 8 (by decide) (by decide) (by decide) v

private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }

noncomputable def StorePointFAsElement :
    SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ELEMENT_CELL
      SacContext.arch SacContext.endian SacContext.rules proofRules.derivedPredSig proofRules.storeLibSig where
  A := PointF
  sizeA := sizeof(struct "PointF")
  cell := store_pointf
  undef_cell := undef_pointf
  cell_to_undef := by
    intro base pt
    unfold store_pointf undef_pointf
    sep_apply proofRules.store_float_undef_store_float
    sep_apply proofRules.store_float_undef_store_float
    cancel
  cell_to_align := by
    intro base pt
    unfold store_pointf
    rw [sizeof_PointF]
    sep_apply proofRules.store_float_align4
    sep_apply proofRules.store_float_align4
    sep_apply (proofRules.store_align4_merge 1 1)
    exact proofRules.store_align4_to_store_align (1+1)
  undef_cell_to_align := by
    intro base
    unfold undef_pointf
    rw [sizeof_PointF]
    sep_apply proofRules.undef_store_float_align4
    sep_apply proofRules.undef_store_float_align4
    sep_apply (proofRules.store_align4_merge 1 1)
    exact proofRules.store_align4_to_store_align (1+1)

noncomputable abbrev PointFArray : SimpleC.SL.ArrayLib.ArrayLibSig.ArrayFacade
    SacContext.arch SacContext.endian SacContext.rules proofRules.derivedPredSig proofRules.storeLibSig :=
  ⟨StorePointFAsElement⟩

theorem pointf_full_split_to_missing_i (p i n : Int) (l : List PointF) (a : PointF)
    (hi : 0 ≤ i ∧ i < n) : PointFArray.full p n l |--
      store_pointf (p+i*sizeof(struct "PointF")) (Znth i l a) ** PointFArray.missing_i p i 0 n l :=
  PointFArray.full_split_to_missing_i p i n l a hi

theorem pointf_seg_split_to_missing_i (p lo i hi : Int) (l : List PointF) (a : PointF)
    (hb : lo ≤ i ∧ i < hi) : PointFArray.seg p lo hi l |--
      store_pointf (p+i*sizeof(struct "PointF")) (Znth (i-lo) l a) ** PointFArray.missing_i p i lo hi l :=
  PointFArray.seg_split_to_missing_i p lo i hi l a hb

theorem pointf_missing_i_merge_to_full (p i n : Int) (a : PointF) (l : List PointF)
    (hi : 0 ≤ i ∧ i < n) :
    store_pointf (p+i*sizeof(struct "PointF")) a ** PointFArray.missing_i p i 0 n l |--
      PointFArray.full p n (replace_Znth i a l) :=
  PointFArray.missing_i_merge_to_full p i n a l hi

theorem pointf_missing_i_merge_to_seg (p lo i hi : Int) (a : PointF) (l : List PointF)
    (hb : lo ≤ i ∧ i < hi) :
    store_pointf (p+i*sizeof(struct "PointF")) a ** PointFArray.missing_i p i lo hi l |--
      PointFArray.seg p lo hi (replace_Znth (i-lo) a l) :=
  PointFArray.missing_i_merge_to_seg p lo i hi a l hb

theorem pointf_array_seg_snoc_store (p lo hi : Int) (l : List PointF) (a : PointF)
    (hb : lo ≤ hi) : PointFArray.seg p lo hi l ** store_pointf (p+hi*sizeof(struct "PointF")) a |--
      PointFArray.seg p lo (hi+1) (l++[a]) := by
  have hs := PointFArray.seg_single p hi a
  change store_pointf (p+hi*sizeof(struct "PointF")) a |-- PointFArray.seg p hi (hi+1) [a] at hs
  sep_apply hs
  sep_apply (PointFArray.seg_merge_to_seg p lo hi (hi+1) l [a] (by omega))
  exact fun _ h=>h

theorem pointf_array_store_undef_tail_to_undef_seg (p lo hi : Int) (a : PointF)
    (hb : lo < hi) : store_pointf (p+lo*sizeof(struct "PointF")) a ** PointFArray.undef_seg p (lo+1) hi |--
      PointFArray.undef_seg p lo hi := by
  have hu := StorePointFAsElement.cell_to_undef (p+lo*sizeof(struct "PointF")) a
  change store_pointf (p+lo*sizeof(struct "PointF")) a |-- undef_pointf (p+lo*sizeof(struct "PointF")) at hu
  sep_apply hu
  have hs := PointFArray.undef_seg_single p lo
  change undef_pointf (p+lo*sizeof(struct "PointF")) |-- PointFArray.undef_seg p lo (lo+1) at hs
  sep_apply hs
  sep_apply (PointFArray.undef_seg_merge_to_undef_seg p lo (lo+1) hi (by omega))
  exact fun _ h=>h

noncomputable section
export PointF (pointf_x pointf_y)
inductive FlatPointFs : List fp32 → List PointF → Prop where
  | nil : FlatPointFs [] []
  | cons (vx vy:fp32) (flat:List fp32) (pts:List PointF) : FlatPointFs flat pts →
      FlatPointFs (vx::vy::flat) (pointf_mk vx vy::pts)
def pointf_finite (p:PointF):Prop := fp32_isFinite p.pointf_x ∧ fp32_isFinite p.pointf_y
def pointsf_finite (l:List PointF):Prop := Forall pointf_finite l
def pointf_cmp_xy (a b:PointF):Int :=
  match fp32_compare a.pointf_x b.pointf_x with
  | some .lt => -1
  | some .gt => 1
  | some .eq => match fp32_compare a.pointf_y b.pointf_y with
    | some .lt => -1
    | some .gt => 1
    | _ => 0
  | _ => 0
def pointf_cross (a b c:PointF):fp32 :=
  fp32_sub (fp32_mul (fp32_sub b.pointf_x a.pointf_x) (fp32_sub c.pointf_y a.pointf_y))
    (fp32_mul (fp32_sub b.pointf_y a.pointf_y) (fp32_sub c.pointf_x a.pointf_x))
def pointf_cross_finite (a b c:PointF):Prop :=
  fp32_isFinite (fp32_sub b.pointf_x a.pointf_x) ∧
  fp32_isFinite (fp32_sub c.pointf_y a.pointf_y) ∧
  fp32_isFinite (fp32_sub b.pointf_y a.pointf_y) ∧
  fp32_isFinite (fp32_sub c.pointf_x a.pointf_x) ∧
  fp32_isFinite (fp32_mul (fp32_sub b.pointf_x a.pointf_x) (fp32_sub c.pointf_y a.pointf_y)) ∧
  fp32_isFinite (fp32_mul (fp32_sub b.pointf_y a.pointf_y) (fp32_sub c.pointf_x a.pointf_x)) ∧
  fp32_isFinite (pointf_cross a b c)
def all_pointf_cross_finite (l:List PointF):Prop := ∀a b c,a∈l → b∈l → c∈l → pointf_cross_finite a b c
def pointf_swap (l:List PointF) (i j:Int):List PointF :=
  replace_Znth j (Znth i l default_pointf) (replace_Znth i (Znth j l default_pointf) l)
def pointf_permutation : List PointF → List PointF → Prop := List.Perm
def pointf_xy_sorted_range (l:List PointF) (lo hi:Int):Prop :=
  ∀i j,(lo≤i ∧ i≤j) → j≤hi → pointf_cmp_xy (Znth i l default_pointf) (Znth j l default_pointf)≤0
def pointf_xy_sorted (l:List PointF):Prop := pointf_xy_sorted_range l 0 (Zlength l-1)
def pointf_same_outside_range (before cur:List PointF) (lo hi:Int):Prop :=
  Zlength before=Zlength cur ∧
  Forall2 Eq
    (((SumLib.Zrange 0 (Zlength before)).filter (fun k=>decide (k<lo) || decide (hi<k))).map (fun k=>Znth k cur default_pointf))
    (((SumLib.Zrange 0 (Zlength before)).filter (fun k=>decide (k<lo) || decide (hi<k))).map (fun k=>Znth k before default_pointf))
def pointf_xy_partitioned_at (l:List PointF) (lo hi pivot:Int):Prop :=
  (lo≤pivot ∧ pivot≤hi) ∧
  Forall (fun p=>pointf_cmp_xy p (Znth pivot l default_pointf)≤0) (sublist lo pivot l) ∧
  Forall (fun p=>pointf_cmp_xy (Znth pivot l default_pointf) p<0) (sublist (pivot+1) (hi+1) l)
def pointf_xy_partition_scan_inv (before cur:List PointF) (lo hi:Int) (pivot:PointF) (split scan:Int):Prop :=
  pointf_permutation before cur ∧ pointf_same_outside_range before cur lo hi ∧
  Znth hi cur default_pointf=pivot ∧
  Forall (fun p=>pointf_cmp_xy p pivot≤0) (sublist lo (split+1) cur) ∧
  Forall (fun p=>pointf_cmp_xy pivot p<0) (sublist (split+1) scan cur)
def pointf_insertion_outer_inv (before cur:List PointF) (i:Int):Prop :=
  pointf_permutation before cur ∧ pointf_xy_sorted_range cur 0 (i-1)
def pointf_insertion_inner_inv (before cur:List PointF) (i j:Int):Prop :=
  pointf_permutation before cur ∧ pointf_xy_sorted_range cur 0 (j-1) ∧ pointf_xy_sorted_range cur j i
def pointf_ccw (a b c:PointF):Prop := fp32_gt (pointf_cross a b c) fp32_zero
def pointf_pop_step (p:PointF) (before after:List PointF):Prop :=
  2≤Zlength before ∧ ¬pointf_ccw (Znth (Zlength before-2) before default_pointf) (Znth (Zlength before-1) before default_pointf) p ∧ after=before.dropLast
def pointf_pop_trace (p:PointF):List PointF → List PointF → Prop := Relation.ReflTransGen (pointf_pop_step p)
def pointf_pop_stopped (p:PointF) (chain:List PointF):Prop :=
  Zlength chain<2 ∨ (2≤Zlength chain ∧ pointf_ccw (Znth (Zlength chain-2) chain default_pointf) (Znth (Zlength chain-1) chain default_pointf) p)
def pointf_pop_until (p:PointF) (before after:List PointF):Prop := pointf_pop_trace p before after ∧ pointf_pop_stopped p after
def pointf_upper_pop_step (bound:Int) (p:PointF) (before after:List PointF):Prop := bound<Zlength before ∧ pointf_pop_step p before after
def pointf_upper_pop_trace (bound:Int) (p:PointF):List PointF → List PointF → Prop := Relation.ReflTransGen (pointf_upper_pop_step bound p)
def pointf_upper_pop_stopped (bound:Int) (p:PointF) (chain:List PointF):Prop :=
  Zlength chain≤bound ∨ Zlength chain<2 ∨ (bound<Zlength chain ∧ 2≤Zlength chain ∧ pointf_ccw (Znth (Zlength chain-2) chain default_pointf) (Znth (Zlength chain-1) chain default_pointf) p)
def pointf_upper_pop_until (bound:Int) (p:PointF) (before after:List PointF):Prop := pointf_upper_pop_trace bound p before after ∧ pointf_upper_pop_stopped bound p after
def pointf_scan_step (before:List PointF) (p:PointF) (after:List PointF):Prop := ∃reduced,pointf_pop_until p before reduced ∧ after=reduced++[p]
def pointf_upper_scan_step (bound:Int) (before:List PointF) (p:PointF) (after:List PointF):Prop := ∃reduced,pointf_upper_pop_until bound p before reduced ∧ after=reduced++[p]
def pointf_scan_transition (step:List PointF → PointF → List PointF → Prop) (before after:List PointF × List PointF):Prop :=
  ∃p,after.1=before.1++[p] ∧ step before.2 p after.2
def pointf_scan_from (initial input after:List PointF):Prop :=
  Relation.ReflTransGen (pointf_scan_transition pointf_scan_step) ([],initial) (input,after)
def pointf_upper_scan_from (bound:Int) (initial input after:List PointF):Prop :=
  Relation.ReflTransGen (pointf_scan_transition (pointf_upper_scan_step bound)) ([],initial) (input,after)
def pointf_lower_scan_inv (sorted chain:List PointF) (read top:Int):Prop := pointf_scan_from [] (sublist 0 read sorted) chain
def pointf_lower_pop_inv (sorted before chain:List PointF) (read top:Int):Prop :=
  pointf_lower_scan_inv sorted before read (Zlength before) ∧ pointf_pop_trace (Znth read sorted default_pointf) before chain
def pointf_upper_scan_inv (sorted lower chain:List PointF) (read top lower_n:Int):Prop :=
  lower=sublist 0 lower_n chain ∧ pointf_scan_from [] sorted lower ∧
  pointf_upper_scan_from lower_n lower (sublist read (Zlength sorted-1) sorted).reverse chain
def pointf_upper_pop_inv (sorted lower before chain:List PointF) (read top lower_n:Int):Prop :=
  pointf_upper_scan_inv sorted lower before (read+1) (Zlength before) lower_n ∧
  pointf_upper_pop_trace lower_n (Znth read sorted default_pointf) before chain ∧ lower=sublist 0 lower_n chain
def pointf_drop_last (l:List PointF):List PointF := l.dropLast
def pointf_upper_capacity (sorted chain:List PointF) (read lower_n:Int):Prop :=
  lower_n≤Zlength sorted ∧ Zlength chain≤lower_n+(Zlength sorted-read) ∧
  (1≤read → Zlength chain<2*Zlength sorted) ∧ (read≤0 → lower_n<Zlength chain)
def is_andrew_hull_float (input sorted hull:List PointF):Prop :=
  pointf_permutation input sorted ∧ pointf_xy_sorted sorted ∧
  if Zlength sorted≤1 then hull=sorted else ∃lower combined,
    pointf_scan_from [] sorted lower ∧
    pointf_upper_scan_from (Zlength lower) lower (sublist 0 (Zlength sorted-1) sorted).reverse combined ∧ hull=pointf_drop_last combined
end

end SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib
