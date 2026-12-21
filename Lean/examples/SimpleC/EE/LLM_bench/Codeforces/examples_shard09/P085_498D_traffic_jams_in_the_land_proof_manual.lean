import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false


set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open SimpleC.SL.StoreAux SimpleC.SL.Array2LibCore.Array2LibCoreSig.Array2Lib
private noncomputable def canonical_pull_safety_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
|--
  “ ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
|--
  “ ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))) ”
)


theorem proof_of_pull_safety_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.pull_safety_wit_5 := by
  change canonical_pull_safety_wit_5
  unfold canonical_pull_safety_wit_5
  left
  intro cells arr lo mid hi v cellsr r left __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hshape:CellsShaped cellsr:=by assumption
  have hperiods:PeriodsOK arr:=by assumption
  have hsl:=node_slice_facts arr lo mid (by omega) hperiods
  have hsr:=node_slice_facts arr (mid+1) hi (by omega) hperiods
  have hleft:RowIs cellsr (2*v) (NodeSlice arr lo mid):=by assumption
  have hright:RowIs cellsr (2*v+1) (NodeSlice arr (mid+1) hi):=by assumption
  have hrem:Z.rem (r+left) 60=(r+left)%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  have hcellR:=row_cell_default cellsr (2*v+1) (Z.rem (r+left) 60) __default (NodeSlice arr (mid+1) hi) hshape (by omega) (by rw[hrem];omega) hright
  have hvalR:=mixed_val_of_some _ _ _ hcellR
  have hboundsR:=delta_bounds (NodeSlice arr (mid+1) hi) (Z.rem (r+left) 60)
  rw[hsr.1] at hboundsR
  have hp0 : ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= (left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_pull_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr)) (PreH9 : (CellsShaped cells)) (PreH10 : (RowIs cells (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH11 : (RowIs cells ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX cellsr : (List (List (Option Int))),
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) (0 : Int)) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) ,
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : (PeriodsOK arr)) (PreH9 : (CellsShaped cells)) (PreH10 : (RowIs cells (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH11 : (RowIs cells ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells cells) ” &&
  “ (RowPrefixIs cells v (NodeSlice (arr) (lo) (hi)) (0 : Int)) ”
  &&  emp
)


theorem proof_of_pull_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.pull_entail_wit_1 := by
  change canonical_pull_entail_wit_1
  unfold canonical_pull_entail_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr lo mid hi v H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have hframe:RowsAgreeExcept v cells cells:=by intro u hu;rfl
  have hempty:RowPrefixIs cells v (NodeSlice arr lo hi) 0:=by intro j hj;omega
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells)) := by
    cancel
  have hp0 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (((2 * v) + 1) < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (lo <= mid) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (mid < hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (hi <= ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (((@Zlength Int) (arr)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : ((0 : Int) <= 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (CellsShaped (cells)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (RowIs (cells) (2 * v) (NodeSlice (arr) (lo) (mid))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (RowIs (cells) ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (RowPrefixIs (cells) v (NodeSlice (arr) (lo) (hi)) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (RowsAgreeExcept v cells (cells)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cells,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩

private noncomputable def canonical_pull_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)))
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < 60) ” &&
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ” &&
  “ (1 <= ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) ” &&
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) <= (2 * ((mid - lo) + 1))) ” &&
  “ ((0 : Int) <= (Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60)) ” &&
  “ ((Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowIs cellsr_2 (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cellsr_2 ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (hi)) r) ” &&
  “ (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)) ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)) (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr))) ” &&
  “ ((Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60) < 60) ” &&
  “ ((0 : Int) <= (Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60)) ” &&
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) <= (2 * ((mid - lo) + 1))) ” &&
  “ (1 <= ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) ” &&
  “ (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) = (delta ((NodeSlice (arr) (lo) (mid))) (r))) ”
  &&  emp
)


theorem proof_of_pull_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.pull_entail_wit_2 := by
  change canonical_pull_entail_wit_2
  unfold canonical_pull_entail_wit_2
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr lo mid hi v cellsr r __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  intro heap hh
  have hshape:CellsShaped cellsr:=by assumption
  have hperiods:PeriodsOK arr:=by assumption
  have hsl:=node_slice_facts arr lo mid (by omega) hperiods
  have hsr:=node_slice_facts arr (mid+1) hi (by omega) hperiods
  have hleft:RowIs cellsr (2*v) (NodeSlice arr lo mid):=by assumption
  have hright:RowIs cellsr (2*v+1) (NodeSlice arr (mid+1) hi):=by assumption
  have hcellL:=row_cell_default cellsr (2*v) r __default (NodeSlice arr lo mid) hshape (by omega) (by omega) hleft
  have hvalL:=mixed_val_of_some _ _ _ hcellL
  have hboundsL:=delta_bounds (NodeSlice arr lo mid) r
  rw[hsl.1] at hboundsL
  have hremL:Z.rem (r+Array2.mixed_val (Znth (2*v) cellsr __default) r) 60=(r+Array2.mixed_val (Znth (2*v) cellsr __default) r)%60:=Int.tmod_eq_emod_of_nonneg (by rw[hvalL];omega)
  have hrestore:=restore_mixed_cell cellsr (2*v) r _ __default hcellL
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  ((2 * v)) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))))) ((Znth (2 * v) cellsr __default)))) (cellsr)))
    |-- (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cellsr)) := by
    rw[hrestore]
    cancel
  have hp0 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (((2 * v) + 1) < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (lo <= mid) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (mid < hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (hi <= ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (((@Zlength Int) (arr)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : ((0 : Int) <= r) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (r < 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) = (delta ((NodeSlice (arr) (lo) (mid))) (r))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (1 <= ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r)) <= (2 * ((mid - lo) + 1))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : ((0 : Int) <= (Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((Z.rem (r + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth (2 * v) cellsr __default)) (r))) 60) < 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (CellsShaped (cellsr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (RowIs (cellsr) (2 * v) (NodeSlice (arr) (lo) (mid))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : (RowIs (cellsr) ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp18 : (RowPrefixIs (cellsr) v (NodeSlice (arr) (lo) (hi)) r) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp19 : (RowsAgreeExcept v cells (cellsr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cellsr,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp heap hh⟩

private noncomputable def canonical_pull_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))))
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (1 <= v) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid < hi) ” &&
  “ (hi <= ((@Zlength Int) (arr))) ” &&
  “ (((@Zlength Int) (arr)) <= 100000) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowIs cellsr_2 (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (RowIs cellsr_2 ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr))))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))) v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))) ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) ” &&
  “ (RowIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))) (2 * v) (NodeSlice (arr) (lo) (mid))) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr))))) ”
  &&  emp
)


theorem proof_of_pull_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.pull_entail_wit_3 := by
  change canonical_pull_entail_wit_3
  unfold canonical_pull_entail_wit_3
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr lo mid hi v cellsr r left __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hshape:CellsShaped cellsr:=by assumption
  have hperiods:PeriodsOK arr:=by assumption
  have hsl:=node_slice_facts arr lo mid (by omega) hperiods
  have hsr:=node_slice_facts arr (mid+1) hi (by omega) hperiods
  have hleft:RowIs cellsr (2*v) (NodeSlice arr lo mid):=by assumption
  have hright:RowIs cellsr (2*v+1) (NodeSlice arr (mid+1) hi):=by assumption
  have hrem:Z.rem (r+left) 60=(r+left)%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  have hcellR:=row_cell_default cellsr (2*v+1) (Z.rem (r+left) 60) __default (NodeSlice arr (mid+1) hi) hshape (by omega) (by rw[hrem];omega) hright
  have hvalR:=mixed_val_of_some _ _ _ hcellR
  have hboundsR:=delta_bounds (NodeSlice arr (mid+1) hi) (Z.rem (r+left) 60)
  rw[hsr.1] at hboundsR
  have hrestore:=restore_mixed_cell cellsr (2*v+1) (Z.rem (r+left) 60) _ __default hcellR
  have hsum:=pull_value arr lo mid hi r left hperiods (by omega) (by omega) (by assumption)
  have hv:0≤v ∧ v<400020:=by omega
  have hr:0≤r ∧ r<60:=by omega
  have hnewshape:=cells_shaped_write cellsr v r (some (delta (NodeSlice arr lo hi) r)) hshape hv
  have hprefix:=row_prefix_write cellsr v r (NodeSlice arr lo hi) hshape hv hr (by assumption)
  have hframe:=rows_agree_write v r (some (delta (NodeSlice arr lo hi) r)) cells cellsr (by omega) (by assumption)
  have hleftnew:=row_is_write_other cellsr v r (2*v) (some (delta (NodeSlice arr lo hi) r)) (NodeSlice arr lo mid) (by omega) (by omega) hleft
  have hrightnew:=row_is_write_other cellsr v r (2*v+1) (some (delta (NodeSlice arr lo hi) r)) (NodeSlice arr (mid+1) hi) (by omega) (by omega) hright
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) ((left + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60))))))) ((Znth v ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (((2 * v) + 1)) (((@replace_Znth (Option Int)) ((Z.rem (r + left) 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ((2 * v) + 1) cellsr __default)) ((Z.rem (r + left) 60)))))) ((Znth ((2 * v) + 1) cellsr __default)))) (cellsr)))))
    |-- (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (write_cell cellsr v r (some (delta (NodeSlice arr lo hi) r)))) := by
    rw[hrestore,hvalR,hsum,write_cell_default cellsr v r __default _ hshape hv]
    cancel
  have hp0 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (((2 * v) + 1) < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (lo <= mid) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (mid < hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (hi <= ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (((@Zlength Int) (arr)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : ((0 : Int) <= (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : ((r + 1) <= 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (CellsShaped (write_cell cellsr v r (some (delta (NodeSlice arr lo hi) r)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (RowIs (write_cell cellsr v r (some (delta (NodeSlice arr lo hi) r))) (2 * v) (NodeSlice (arr) (lo) (mid))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (RowIs (write_cell cellsr v r (some (delta (NodeSlice arr lo hi) r))) ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (RowPrefixIs (write_cell cellsr v r (some (delta (NodeSlice arr lo hi) r))) v (NodeSlice (arr) (lo) (hi)) (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (RowsAgreeExcept v cells (write_cell cellsr v r (some (delta (NodeSlice arr lo hi) r)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨write_cell cellsr v r (some (delta (NodeSlice arr lo hi) r)),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩

private noncomputable def canonical_pull_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  EX cells1 : (List (List (Option Int))),
  “ (CellsShaped cells1) ” &&
  “ (RowIs cells1 v (NodeSlice (arr) (lo) (hi))) ” &&
  “ (RowsAgreeExcept v cells cells1) ”
  &&  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowIs cellsr v (NodeSlice (arr) (lo) (hi))) ”
  &&  emp
)


theorem proof_of_pull_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.pull_return_wit_1 := by
  change canonical_pull_return_wit_1
  unfold canonical_pull_return_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr lo mid hi v cellsr r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  intro heap hh
  have hshape:CellsShaped cellsr:=by assumption
  have hperiods:PeriodsOK arr:=by assumption
  have hsl:=node_slice_facts arr lo mid (by omega) hperiods
  have hsr:=node_slice_facts arr (mid+1) hi (by omega) hperiods
  have hleft:RowIs cellsr (2*v) (NodeSlice arr lo mid):=by assumption
  have hright:RowIs cellsr (2*v+1) (NodeSlice arr (mid+1) hi):=by assumption
  have hdone:=row_prefix_done cellsr v r (NodeSlice arr lo hi) (by omega) (by assumption)
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
    |-- (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cellsr)) := by
    cancel
  have hp0 : (CellsShaped (cellsr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (RowIs (cellsr) v (NodeSlice (arr) (lo) (hi))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (RowsAgreeExcept v cells (cellsr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cellsr,hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_pull_partial_solve_wit_1_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r < 60)) (PreH2 : (1 <= v)) (PreH3 : (((2 * v) + 1) < 400020)) (PreH4 : (1 <= lo)) (PreH5 : (lo <= mid)) (PreH6 : (mid < hi)) (PreH7 : (hi <= ((@Zlength Int) (arr)))) (PreH8 : (((@Zlength Int) (arr)) <= 100000)) (PreH9 : ((0 : Int) <= r)) (PreH10 : (r <= 60)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cellsr)) (PreH13 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH14 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH15 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH16 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (2 * v) cellsr __default) r) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (r <= INT_MAX)) (PreH2 : (v <= INT_MAX)) (PreH3 : (r >= INT_MIN)) (PreH4 : (v >= INT_MIN)) (PreH5 : (r < 60)) (PreH6 : (1 <= v)) (PreH7 : (((2 * v) + 1) < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= mid)) (PreH10 : (mid < hi)) (PreH11 : (hi <= ((@Zlength Int) (arr)))) (PreH12 : (((@Zlength Int) (arr)) <= 100000)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r <= 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (2 * v) cellsr __default) r) ”
)


theorem proof_of_pull_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.pull_partial_solve_wit_1_pure := by
  change canonical_pull_partial_solve_wit_1_pure
  unfold canonical_pull_partial_solve_wit_1_pure
  left
  intro cells arr lo mid hi v cellsr r __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  intro heap hh
  have hshape:CellsShaped cellsr:=by assumption
  have hperiods:PeriodsOK arr:=by assumption
  have hsl:=node_slice_facts arr lo mid (by omega) hperiods
  have hsr:=node_slice_facts arr (mid+1) hi (by omega) hperiods
  have hleft:RowIs cellsr (2*v) (NodeSlice arr lo mid):=by assumption
  have hright:RowIs cellsr (2*v+1) (NodeSlice arr (mid+1) hi):=by assumption
  have hcellL:=row_cell_default cellsr (2*v) r __default (NodeSlice arr lo mid) hshape (by omega) (by omega) hleft
  have hvalL:=mixed_val_of_some _ _ _ hcellL
  have hboundsL:=delta_bounds (NodeSlice arr lo mid) r
  rw[hsl.1] at hboundsL
  have hremL:Z.rem (r+Array2.mixed_val (Znth (2*v) cellsr __default) r) 60=(r+Array2.mixed_val (Znth (2*v) cellsr __default) r)%60:=Int.tmod_eq_emod_of_nonneg (by rw[hvalL];omega)
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth (2 * v) cellsr __default) r) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact hp0

private noncomputable def canonical_pull_partial_solve_wit_2_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (1 <= v)) (PreH2 : (((2 * v) + 1) < 400020)) (PreH3 : (1 <= lo)) (PreH4 : (lo <= mid)) (PreH5 : (mid < hi)) (PreH6 : (hi <= ((@Zlength Int) (arr)))) (PreH7 : (((@Zlength Int) (arr)) <= 100000)) (PreH8 : ((0 : Int) <= r)) (PreH9 : (r < 60)) (PreH10 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH11 : (1 <= left)) (PreH12 : (left <= (2 * ((mid - lo) + 1)))) (PreH13 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH14 : ((Z.rem (r + left) 60) < 60)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cellsr)) (PreH17 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH18 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ((2 * v) + 1) cellsr __default) (Z.rem (r + left) 60)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (lo : Int) (mid : Int) (hi : Int) (v : Int) (cellsr : (List (List (Option Int)))) (r : Int) (left : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (left <= INT_MAX)) (PreH2 : (r <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : (left >= INT_MIN)) (PreH5 : (r >= INT_MIN)) (PreH6 : (v >= INT_MIN)) (PreH7 : (1 <= v)) (PreH8 : (((2 * v) + 1) < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= mid)) (PreH11 : (mid < hi)) (PreH12 : (hi <= ((@Zlength Int) (arr)))) (PreH13 : (((@Zlength Int) (arr)) <= 100000)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r < 60)) (PreH16 : (left = (delta ((NodeSlice (arr) (lo) (mid))) (r)))) (PreH17 : (1 <= left)) (PreH18 : (left <= (2 * ((mid - lo) + 1)))) (PreH19 : ((0 : Int) <= (Z.rem (r + left) 60))) (PreH20 : ((Z.rem (r + left) 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cellsr)) (PreH23 : (RowIs cellsr (2 * v) (NodeSlice (arr) (lo) (mid)))) (PreH24 : (RowIs cellsr ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi)))) (PreH25 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH26 : (RowsAgreeExcept v cells cellsr)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ((2 * v) + 1) cellsr __default) (Z.rem (r + left) 60)) ”
)


theorem proof_of_pull_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.pull_partial_solve_wit_2_pure := by
  change canonical_pull_partial_solve_wit_2_pure
  unfold canonical_pull_partial_solve_wit_2_pure
  left
  intro cells arr lo mid hi v cellsr r left __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hshape:CellsShaped cellsr:=by assumption
  have hperiods:PeriodsOK arr:=by assumption
  have hsl:=node_slice_facts arr lo mid (by omega) hperiods
  have hsr:=node_slice_facts arr (mid+1) hi (by omega) hperiods
  have hleft:RowIs cellsr (2*v) (NodeSlice arr lo mid):=by assumption
  have hright:RowIs cellsr (2*v+1) (NodeSlice arr (mid+1) hi):=by assumption
  have hrem:Z.rem (r+left) 60=(r+left)%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  have hcellR:=row_cell_default cellsr (2*v+1) (Z.rem (r+left) 60) __default (NodeSlice arr (mid+1) hi) hshape (by omega) (by rw[hrem];omega) hright
  have hvalR:=mixed_val_of_some _ _ _ hcellR
  have hboundsR:=delta_bounds (NodeSlice arr (mid+1) hi) (Z.rem (r+left) 60)
  rw[hsr.1] at hboundsR
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ((2 * v) + 1) cellsr __default) (Z.rem (r + left) 60)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact hp0

private noncomputable def canonical_build_safety_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
)


theorem proof_of_build_safety_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_safety_wit_12 := by
  change canonical_build_safety_wit_12
  unfold canonical_build_safety_wit_12
  left
  intro cells arr n v lo hi H1 H2 H3 H4 H5 H6 H7 H8
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : ((lo + hi) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= (lo + hi)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_build_safety_wit_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
)


theorem proof_of_build_safety_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_safety_wit_14 := by
  change canonical_build_safety_wit_14
  unfold canonical_build_safety_wit_14
  left
  intro cells arr n v lo hi H1 H2 H3 H4 H5 H6 H7 H8
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : ((2 * v) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= (2 * v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_build_safety_wit_16 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
)


theorem proof_of_build_safety_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_safety_wit_16 := by
  change canonical_build_safety_wit_16
  unfold canonical_build_safety_wit_16
  left
  intro cells arr n v lo hi cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_build_safety_wit_17 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”
)


theorem proof_of_build_safety_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_safety_wit_17 := by
  change canonical_build_safety_wit_17
  unfold canonical_build_safety_wit_17
  left
  intro cells arr n v lo hi cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : (((2 * v) + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= ((2 * v) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_build_safety_wit_18 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
)


theorem proof_of_build_safety_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_safety_wit_18 := by
  change canonical_build_safety_wit_18
  unfold canonical_build_safety_wit_18
  left
  intro cells arr n v lo hi cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : ((2 * v) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= (2 * v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_build_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX cellsr : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) (0 : Int)) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells cells) ” &&
  “ (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) (0 : Int)) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (1 <= lo) ” &&
  “ (v < 400020) ” &&
  “ (1 <= v) ”
  &&  emp
)


theorem proof_of_build_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_entail_wit_1 := by
  change canonical_build_entail_wit_1
  unfold canonical_build_entail_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi H1 H2 H3 H4 H5 H6 H7 H8
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hlohi:lo=hi:=by omega
  have hperiod:=periods_znth arr (lo-1) hperiods (by omega)
  have hframe:RowsAgreeExcept v cells cells:=by intro u hu;rfl
  have hempty:RowPrefixIs cells v (NodeSlice arr lo hi) 0:=by intro j hj;omega
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells)) := by
    cancel
  have hp0 : (lo = hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (v < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (lo <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((0 : Int) <= 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (CellsShaped (cells)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (RowPrefixIs (cells) v (NodeSlice (arr) (lo) (hi)) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : (RowsAgreeExcept v cells (cells)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cells,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_build_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1)) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr))) ”
  &&  emp
)


theorem proof_of_build_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_entail_wit_2_1 := by
  change canonical_build_entail_wit_2_1
  unfold canonical_build_entail_wit_2_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi cellsr r __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hlohi:lo=hi:=by omega
  have hperiod:=periods_znth arr (lo-1) hperiods (by omega)
  have hshape:CellsShaped cellsr:=by assumption
  have hv:0≤v ∧ v<400020:=by omega
  have hr:0≤r ∧ r<60:=by omega
  have hrem:Z.rem r (Znth (lo-1) arr 0)=r%(Znth (lo-1) arr 0):=Int.tmod_eq_emod_of_nonneg (by omega)
  have hdelta:delta (NodeSlice arr lo hi) r=2:=by
    rw[←hlohi,leaf_delta arr lo r (by omega)]
    split_ifs <;> omega
  have hprefix:RowPrefixIs (write_cell cellsr v r (some 2)) v (NodeSlice arr lo hi) (r+1):=by
    have hh:=row_prefix_write cellsr v r (NodeSlice arr lo hi) hshape hv hr (by assumption)
    rw[hdelta] at hh;exact hh
  have hnewshape:=cells_shaped_write cellsr v r (some 2) hshape hv
  have hframe:=rows_agree_write v r (some 2) cells cellsr (by omega) (by assumption)
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (write_cell cellsr v r (some 2))) := by
    rw[write_cell_default cellsr v r __default 2 hshape hv]
    cancel
  have hp0 : (lo = hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (v < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (lo <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : ((0 : Int) <= (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((r + 1) <= 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (CellsShaped (write_cell cellsr v r (some 2))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (RowPrefixIs (write_cell cellsr v r (some 2)) v (NodeSlice (arr) (lo) (hi)) (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : (RowsAgreeExcept v cells (write_cell cellsr v r (some 2))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨write_cell cellsr v r (some 2),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_build_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1)) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr))) ”
  &&  emp
)


theorem proof_of_build_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_entail_wit_2_2 := by
  change canonical_build_entail_wit_2_2
  unfold canonical_build_entail_wit_2_2
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi cellsr r __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hlohi:lo=hi:=by omega
  have hperiod:=periods_znth arr (lo-1) hperiods (by omega)
  have hshape:CellsShaped cellsr:=by assumption
  have hv:0≤v ∧ v<400020:=by omega
  have hr:0≤r ∧ r<60:=by omega
  have hrem:Z.rem r (Znth (lo-1) arr 0)=r%(Znth (lo-1) arr 0):=Int.tmod_eq_emod_of_nonneg (by omega)
  have hdelta:delta (NodeSlice arr lo hi) r=1:=by
    rw[←hlohi,leaf_delta arr lo r (by omega)]
    split_ifs <;> omega
  have hprefix:RowPrefixIs (write_cell cellsr v r (some 1)) v (NodeSlice arr lo hi) (r+1):=by
    have hh:=row_prefix_write cellsr v r (NodeSlice arr lo hi) hshape hv hr (by assumption)
    rw[hdelta] at hh;exact hh
  have hnewshape:=cells_shaped_write cellsr v r (some 1) hshape hv
  have hframe:=rows_agree_write v r (some 1) cells cellsr (by omega) (by assumption)
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (write_cell cellsr v r (some 1))) := by
    rw[write_cell_default cellsr v r __default 1 hshape hv]
    cancel
  have hp0 : (lo = hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (v < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (lo <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : ((0 : Int) <= (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((r + 1) <= 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (CellsShaped (write_cell cellsr v r (some 1))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (RowPrefixIs (write_cell cellsr v r (some 1)) v (NodeSlice (arr) (lo) (hi)) (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : (RowsAgreeExcept v cells (write_cell cellsr v r (some 1))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨write_cell cellsr v r (some 1),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hsp heap hh⟩

private noncomputable def canonical_build_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1_2)
|--
  EX cells2 : (List (List (Option Int))),
  “ (NodeFits v lo hi) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.quot (lo + hi) 2) = (Z.quot (lo + hi) 2)) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (TreeOK cells2 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (TreeOK cells2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) (cells1_2 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1_2)) (PreH2 : (TreeOK cells1_2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells1 cells1_2)) (PreH4 : (CellsShaped cells1)) (PreH5 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH6 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH7 : (lo ≠ hi)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1_2) ” &&
  “ (TreeOK cells1_2 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ (1 <= lo) ”
  &&  emp
)


theorem proof_of_build_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_entail_wit_3 := by
  change canonical_build_entail_wit_3
  unfold canonical_build_entail_wit_3
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi cells_2 cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hLold:TreeOK cells_2 arr (2*v) lo ((lo+hi)/2):=by rw[←hmidQ];assumption
  have hRframe:CellsAgreeOutside (2*v+1) ((lo+hi)/2+1) hi cells_2 cells1:=by rw[←hmidQ];assumption
  have hLframe:CellsAgreeOutside (2*v) lo ((lo+hi)/2) cells cells_2:=by rw[←hmidQ];assumption
  have hleftnew:=left_tree_after_right cells_2 cells1 arr v lo hi (by omega) hLold hRframe
  have hframe:=cells_frame_trans cells cells_2 cells1 v lo hi (cells_frame_left cells cells_2 v lo hi (by omega) hLframe) (cells_frame_right cells_2 cells1 v lo hi (by omega) hRframe)
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells1)) := by
    cancel
  have hp0 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (lo <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : ((Z.quot (lo + hi) 2) < hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : ((Z.quot (lo + hi) 2) = (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (((2 * v) + 1) < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (CellsShaped (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (TreeOK (cells1) arr (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (TreeOK (cells1) arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (CellsAgreeOutside v lo hi cells (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cells1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩

private noncomputable def canonical_build_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  EX cells1 : (List (List (Option Int))),
  “ (CellsShaped cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= n)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH13 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH14 : ((0 : Int) <= r)) (PreH15 : (r <= 60)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cellsr)) (PreH18 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH19 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo lo cells cellsr) ” &&
  “ (TreeOK cellsr arr v lo lo) ”
  &&  emp
)


theorem proof_of_build_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_return_wit_1 := by
  change canonical_build_return_wit_1
  unfold canonical_build_return_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi cellsr r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hlohi:lo=hi:=by omega
  have hperiod:=periods_znth arr (lo-1) hperiods (by omega)
  have hrow:=row_prefix_done cellsr v r (NodeSlice arr lo hi) (by omega) (by assumption)
  have htree:TreeOK cellsr arr v lo hi:=by rw[hlohi] at hrow ⊢;exact leaf_tree_ok cellsr arr v hi hrow
  have hframe:CellsAgreeOutside v lo hi cells cellsr:=by rw[hlohi];exact leaf_frame cells cellsr v hi (by assumption)
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cellsr)) := by
    cancel
  have hp0 : (CellsShaped (cellsr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (TreeOK (cellsr) arr v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (CellsAgreeOutside v lo hi cells (cellsr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cellsr,hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_build_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells_2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells_2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (((2 * v) + 1) < 400020)) (PreH14 : (PeriodsOK arr)) (PreH15 : (CellsShaped cells_2)) (PreH16 : (TreeOK cells_2 arr (2 * v) lo mid)) (PreH17 : (TreeOK cells_2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH18 : (CellsAgreeOutside v lo hi cells cells_2)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cells1_2 : (List (List (Option Int))),
  “ (CellsShaped cells1_2) ” &&
  “ (TreeOK cells1_2 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1_2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells_2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells_2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (((2 * v) + 1) < 400020)) (PreH14 : (PeriodsOK arr)) (PreH15 : (CellsShaped cells_2)) (PreH16 : (TreeOK cells_2 arr (2 * v) lo mid)) (PreH17 : (TreeOK cells_2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH18 : (CellsAgreeOutside v lo hi cells cells_2)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ”
  &&  emp
)


theorem proof_of_build_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_return_wit_2 := by
  change canonical_build_return_wit_2
  unfold canonical_build_return_wit_2
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi cells_2 mid cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hm:mid=(lo+hi)/2:=by omega
  have hL:TreeOK cells_2 arr (2*v) lo ((lo+hi)/2):=by rw[←hm];assumption
  have hR:TreeOK cells_2 arr (2*v+1) ((lo+hi)/2+1) hi:=by rw[←hm];assumption
  have htree:=tree_after_pull cells_2 cells1 arr v lo hi (by omega) (by omega) hL hR (by assumption) (by assumption)
  have hframe:=cells_frame_trans cells cells_2 cells1 v lo hi (by assumption) (cells_frame_row cells_2 cells1 v lo hi (by assumption))
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells1)) := by
    cancel
  have hp0 : (CellsShaped (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (TreeOK (cells1) arr v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (CellsAgreeOutside v lo hi cells (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cells1,hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_build_partial_solve_wit_4_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (PeriodsOK arr)) (PreH8 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH9 : (lo ≠ hi)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (PeriodsOK arr)) (PreH16 : (CellsShaped cells)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ”
)


theorem proof_of_build_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_partial_solve_wit_4_pure := by
  change canonical_build_partial_solve_wit_4_pure
  unfold canonical_build_partial_solve_wit_4_pure
  left
  intro cells arr n v lo hi H1 H2 H3 H4 H5 H6 H7 H8
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : ((Z.quot (lo + hi) 2) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp5,hp6⟩

private noncomputable def canonical_build_partial_solve_wit_5_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (lo ≠ hi)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (hi <= n)) (PreH7 : (n = ((@Zlength Int) (arr)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (v <= INT_MAX)) (PreH4 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH5 : (hi >= INT_MIN)) (PreH6 : (lo >= INT_MIN)) (PreH7 : (v >= INT_MIN)) (PreH8 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH9 : (CellsShaped cells1)) (PreH10 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH11 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cells)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)


theorem proof_of_build_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_partial_solve_wit_5_pure := by
  change canonical_build_partial_solve_wit_5_pure
  unfold canonical_build_partial_solve_wit_5_pure
  left
  intro cells arr n v lo hi cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (CellsShaped cells1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact hp6

private noncomputable def canonical_build_partial_solve_wit_6_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Int) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = (Z.quot (lo + hi) 2))) (PreH10 : (((2 * v) + 1) < 400020)) (PreH11 : (PeriodsOK arr)) (PreH12 : (CellsShaped cells2)) (PreH13 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH14 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH15 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ” &&
  “ (1 <= v) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : (mid >= INT_MIN)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (NodeFits v lo hi)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= mid)) (PreH12 : (mid < hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (mid = (Z.quot (lo + hi) 2))) (PreH18 : (((2 * v) + 1) < 400020)) (PreH19 : (PeriodsOK arr)) (PreH20 : (CellsShaped cells2)) (PreH21 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH22 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH23 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (1 <= v) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ” &&
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ”
)


theorem proof_of_build_partial_solve_wit_6_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.build_partial_solve_wit_6_pure := by
  change canonical_build_partial_solve_wit_6_pure
  unfold canonical_build_partial_solve_wit_6_pure
  left
  intro cells arr n v lo hi cells2 mid H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hm:mid=(lo+hi)/2:=by omega
  have hrootL:RowIs cells2 (2*v) (NodeSlice arr lo mid):=by
    have h:TreeOK cells2 arr (2*v) lo mid:=by assumption
    exact h _ _ _ (InSub.self _ _ _)
  have hrootR:RowIs cells2 (2*v+1) (NodeSlice arr (mid+1) hi):=by
    have h:TreeOK cells2 arr (2*v+1) (mid+1) hi:=by assumption
    exact h _ _ _ (InSub.self _ _ _)
  have hp0 : (((2 * v) + 1) < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (lo <= mid) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (mid < hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (hi <= ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (((@Zlength Int) (arr)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (CellsShaped cells2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) (mid))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp10,hp11,hp12⟩

private noncomputable def canonical_update_safety_wit_12 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo ≠ hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”
)


theorem proof_of_update_safety_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_safety_wit_12 := by
  change canonical_update_safety_wit_12
  unfold canonical_update_safety_wit_12
  left
  intro cells arr n v lo hi pos H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : ((lo + hi) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= (lo + hi)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_update_safety_wit_14 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
)


theorem proof_of_update_safety_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_safety_wit_14 := by
  change canonical_update_safety_wit_14
  unfold canonical_update_safety_wit_14
  left
  intro cells arr n v lo hi pos H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : ((2 * v) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= (2 * v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_update_safety_wit_17 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((2 * v) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * v) + 1)) ”
)


theorem proof_of_update_safety_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_safety_wit_17 := by
  change canonical_update_safety_wit_17
  unfold canonical_update_safety_wit_17
  left
  intro cells arr n v lo hi pos H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : (((2 * v) + 1) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= ((2 * v) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_update_safety_wit_18 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ((2 * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * v)) ”
)


theorem proof_of_update_safety_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_safety_wit_18 := by
  change canonical_update_safety_wit_18
  unfold canonical_update_safety_wit_18
  left
  intro cells arr n v lo hi pos H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hp0 : ((2 * v) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= (2 * v)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_update_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX cellsr : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (lo = pos) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr) ” &&
  “ (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) (0 : Int)) ” &&
  “ (RowsAgreeExcept v cells cellsr) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (lo = hi)) (PreH2 : (NodeFits v lo hi)) (PreH3 : (hi <= n)) (PreH4 : (n = ((@Zlength Int) (arr)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (lo <= pos)) (PreH8 : (pos <= hi)) (PreH9 : (PeriodsOK arr)) (PreH10 : (CellsShaped cells)) (PreH11 : (TreeStaleAt cells arr v lo hi pos)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells cells) ” &&
  “ (RowPrefixIs cells v (NodeSlice (arr) (lo) (lo)) (0 : Int)) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (1 <= lo) ” &&
  “ (v < 400020) ” &&
  “ (1 <= v) ”
  &&  emp
)


theorem proof_of_update_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_entail_wit_1 := by
  change canonical_update_entail_wit_1
  unfold canonical_update_entail_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi pos H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hlohi:lo=hi:=by omega
  have hperiod:=periods_znth arr (lo-1) hperiods (by omega)
  have hframe:RowsAgreeExcept v cells cells:=by intro u hu;rfl
  have hempty:RowPrefixIs cells v (NodeSlice arr lo hi) 0:=by intro j hj;omega
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells)) := by
    cancel
  have hp0 : (lo = hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (lo = pos) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (v < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (lo <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : ((0 : Int) <= 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (CellsShaped (cells)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : (RowPrefixIs (cells) v (NodeSlice (arr) (lo) (hi)) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp18 : (RowsAgreeExcept v cells (cells)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cells,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

private noncomputable def canonical_update_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (lo = pos) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) = (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1)) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr))) ”
  &&  emp
)


theorem proof_of_update_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_entail_wit_2_1 := by
  change canonical_update_entail_wit_2_1
  unfold canonical_update_entail_wit_2_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi pos cellsr r __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hlohi:lo=hi:=by omega
  have hperiod:=periods_znth arr (lo-1) hperiods (by omega)
  have hshape:CellsShaped cellsr:=by assumption
  have hv:0≤v ∧ v<400020:=by omega
  have hr:0≤r ∧ r<60:=by omega
  have hrem:Z.rem r (Znth (lo-1) arr 0)=r%(Znth (lo-1) arr 0):=Int.tmod_eq_emod_of_nonneg (by omega)
  have hdelta:delta (NodeSlice arr lo hi) r=2:=by
    rw[←hlohi,leaf_delta arr lo r (by omega)]
    split_ifs <;> omega
  have hprefix:RowPrefixIs (write_cell cellsr v r (some 2)) v (NodeSlice arr lo hi) (r+1):=by
    have hh:=row_prefix_write cellsr v r (NodeSlice arr lo hi) hshape hv hr (by assumption)
    rw[hdelta] at hh;exact hh
  have hnewshape:=cells_shaped_write cellsr v r (some 2) hshape hv
  have hframe:=rows_agree_write v r (some 2) cells cellsr (by omega) (by assumption)
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (2))) ((Znth v cellsr __default)))) (cellsr)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (write_cell cellsr v r (some 2))) := by
    rw[write_cell_default cellsr v r __default 2 hshape hv]
    cancel
  have hp0 : (lo = hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (lo = pos) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (v < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (lo <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((0 : Int) <= (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : ((r + 1) <= 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (CellsShaped (write_cell cellsr v r (some 2))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : (RowPrefixIs (write_cell cellsr v r (some 2)) v (NodeSlice (arr) (lo) (hi)) (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp18 : (RowsAgreeExcept v cells (write_cell cellsr v r (some 2))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨write_cell cellsr v r (some 2),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

private noncomputable def canonical_update_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cellsr_2 : (List (List (Option Int))),
  “ (lo = hi) ” &&
  “ (lo = pos) ” &&
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= n) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cellsr_2) ” &&
  “ (RowPrefixIs cellsr_2 v (NodeSlice (arr) (lo) (hi)) (r + 1)) ” &&
  “ (RowsAgreeExcept v cells cellsr_2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((Z.rem r (Znth (lo - 1) arr (0 : Int))) ≠ (0 : Int))) (PreH2 : (r < 60)) (PreH3 : (lo = hi)) (PreH4 : (lo = pos)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= n)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH15 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r <= 60)) (PreH18 : (PeriodsOK arr)) (PreH19 : (CellsShaped cellsr)) (PreH20 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH21 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (RowsAgreeExcept v cells ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr))) ” &&
  “ (RowPrefixIs ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)) v (NodeSlice (arr) (lo) (lo)) (r + 1)) ” &&
  “ (CellsShaped ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr))) ”
  &&  emp
)


theorem proof_of_update_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_entail_wit_2_2 := by
  change canonical_update_entail_wit_2_2
  unfold canonical_update_entail_wit_2_2
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi pos cellsr r __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hlohi:lo=hi:=by omega
  have hperiod:=periods_znth arr (lo-1) hperiods (by omega)
  have hshape:CellsShaped cellsr:=by assumption
  have hv:0≤v ∧ v<400020:=by omega
  have hr:0≤r ∧ r<60:=by omega
  have hrem:Z.rem r (Znth (lo-1) arr 0)=r%(Znth (lo-1) arr 0):=Int.tmod_eq_emod_of_nonneg (by omega)
  have hdelta:delta (NodeSlice arr lo hi) r=1:=by
    rw[←hlohi,leaf_delta arr lo r (by omega)]
    split_ifs <;> omega
  have hprefix:RowPrefixIs (write_cell cellsr v r (some 1)) v (NodeSlice arr lo hi) (r+1):=by
    have hh:=row_prefix_write cellsr v r (NodeSlice arr lo hi) hshape hv hr (by assumption)
    rw[hdelta] at hh;exact hh
  have hnewshape:=cells_shaped_write cellsr v r (some 1) hshape hv
  have hframe:=rows_agree_write v r (some 1) cells cellsr (by omega) (by assumption)
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) (r) (((@Option.some Int) (1))) ((Znth v cellsr __default)))) (cellsr)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (write_cell cellsr v r (some 1))) := by
    rw[write_cell_default cellsr v r __default 1 hshape hv]
    cancel
  have hp0 : (lo = hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (lo = pos) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (v < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (lo <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((0 : Int) <= (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : ((r + 1) <= 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (CellsShaped (write_cell cellsr v r (some 1))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : (RowPrefixIs (write_cell cellsr v r (some 1)) v (NodeSlice (arr) (lo) (hi)) (r + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp18 : (RowsAgreeExcept v cells (write_cell cellsr v r (some 1))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨write_cell cellsr v r (some 1),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

private noncomputable def canonical_update_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (pos <= (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
|--
  EX cells2 : (List (List (Option Int))),
  “ (NodeFits v lo hi) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.quot (lo + hi) 2) = (Z.quot (lo + hi) 2)) ” &&
  “ (lo <= pos) ” &&
  “ (pos <= hi) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (TreeOK cells2 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (TreeOK cells2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2))) (PreH3 : (CellsAgreeOutside (2 * v) lo (Z.quot (lo + hi) 2) cells cells1)) (PreH4 : (pos <= (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1) ” &&
  “ (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (1 <= lo) ”
  &&  emp
)


theorem proof_of_update_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_entail_wit_3_1 := by
  change canonical_update_entail_wit_3_1
  unfold canonical_update_entail_wit_3_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi pos cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hstale:=stale_right cells arr v lo hi pos (by omega) (by assumption)
  have hbefore:=stale_outside cells arr (2*v+1) ((lo+hi)/2+1) (hi) pos (by omega) (by omega) (by omega) hstale
  have hchildframe:CellsAgreeOutside (2*v) (lo) ((lo+hi)/2) cells cells1:=by rw[←hmidQ];assumption
  have hrightnew:=right_tree_after_left cells cells1 arr v lo hi (by omega) hbefore hchildframe
  have hframe:=cells_frame_left cells cells1 v lo hi (by omega) hchildframe
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells1)) := by
    cancel
  have hp0 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (lo <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : ((Z.quot (lo + hi) 2) < hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : ((Z.quot (lo + hi) 2) = (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (lo <= pos) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (pos <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (((2 * v) + 1) < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (CellsShaped (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (TreeOK (cells1) arr (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (TreeOK (cells1) arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (CellsAgreeOutside v lo hi cells (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cells1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩

private noncomputable def canonical_update_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells cells1)) (PreH4 : (pos > (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
|--
  EX cells2 : (List (List (Option Int))),
  “ (NodeFits v lo hi) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ ((Z.quot (lo + hi) 2) = (Z.quot (lo + hi) 2)) ” &&
  “ (lo <= pos) ” &&
  “ (pos <= hi) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells2) ” &&
  “ (TreeOK cells2 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (TreeOK cells2 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi)) (PreH3 : (CellsAgreeOutside ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi cells cells1)) (PreH4 : (pos > (Z.quot (lo + hi) 2))) (PreH5 : (lo ≠ hi)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (hi <= n)) (PreH8 : (n = ((@Zlength Int) (arr)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (lo <= pos)) (PreH12 : (pos <= hi)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeStaleAt cells arr v lo hi pos)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1) ” &&
  “ (TreeOK cells1 arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (((2 * v) + 1) < 400020) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ (1 <= lo) ”
  &&  emp
)


theorem proof_of_update_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_entail_wit_3_2 := by
  change canonical_update_entail_wit_3_2
  unfold canonical_update_entail_wit_3_2
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi pos cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hstale:=stale_left cells arr v lo hi pos (by omega) (by assumption)
  have hbefore:=stale_outside cells arr (2*v) (lo) ((lo+hi)/2) pos (by omega) (by omega) (by omega) hstale
  have hchildframe:CellsAgreeOutside (2*v+1) ((lo+hi)/2+1) (hi) cells cells1:=by rw[←hmidQ];assumption
  have hleftnew:=left_tree_after_right cells cells1 arr v lo hi (by omega) hbefore hchildframe
  have hframe:=cells_frame_right cells cells1 v lo hi (by omega) hchildframe
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells1)) := by
    cancel
  have hp0 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (lo <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : ((Z.quot (lo + hi) 2) < hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : ((Z.quot (lo + hi) 2) = (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (lo <= pos) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (pos <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (((2 * v) + 1) < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (CellsShaped (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (TreeOK (cells1) arr (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (TreeOK (cells1) arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (CellsAgreeOutside v lo hi cells (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cells1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩

private noncomputable def canonical_update_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
|--
  EX cells1 : (List (List (Option Int))),
  “ (CellsShaped cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cellsr : (List (List (Option Int)))) (r : Int) ,
forall (PreH1 : (r >= 60)) (PreH2 : (lo = hi)) (PreH3 : (lo = pos)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= n)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (2 <= ((@Znth Int) ((lo - 1)) (arr) ((0 : Int))))) (PreH14 : (((@Znth Int) ((lo - 1)) (arr) ((0 : Int))) <= 6)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r <= 60)) (PreH17 : (PeriodsOK arr)) (PreH18 : (CellsShaped cellsr)) (PreH19 : (RowPrefixIs cellsr v (NodeSlice (arr) (lo) (hi)) r)) (PreH20 : (RowsAgreeExcept v cells cellsr)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo lo cells cellsr) ” &&
  “ (TreeOK cellsr arr v lo lo) ”
  &&  emp
)


theorem proof_of_update_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_return_wit_1 := by
  change canonical_update_return_wit_1
  unfold canonical_update_return_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi pos cellsr r H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hlohi:lo=hi:=by omega
  have hperiod:=periods_znth arr (lo-1) hperiods (by omega)
  have hrow:=row_prefix_done cellsr v r (NodeSlice arr lo hi) (by omega) (by assumption)
  have htree:TreeOK cellsr arr v lo hi:=by rw[hlohi] at hrow ⊢;exact leaf_tree_ok cellsr arr v hi hrow
  have hframe:CellsAgreeOutside v lo hi cells cellsr:=by rw[hlohi];exact leaf_frame cells cellsr v hi (by assumption)
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cellsr)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cellsr)) := by
    cancel
  have hp0 : (CellsShaped (cellsr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (TreeOK (cellsr) arr v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (CellsAgreeOutside v lo hi cells (cellsr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cellsr,hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_update_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells_2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells_2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v) + 1) < 400020)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cells_2)) (PreH18 : (TreeOK cells_2 arr (2 * v) lo mid)) (PreH19 : (TreeOK cells_2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH20 : (CellsAgreeOutside v lo hi cells cells_2)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  EX cells1_2 : (List (List (Option Int))),
  “ (CellsShaped cells1_2) ” &&
  “ (TreeOK cells1_2 arr v lo hi) ” &&
  “ (CellsAgreeOutside v lo hi cells cells1_2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1_2)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells_2 : (List (List (Option Int)))) (mid : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (RowIs cells1 v (NodeSlice (arr) (lo) (hi)))) (PreH3 : (RowsAgreeExcept v cells_2 cells1)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= lo)) (PreH6 : (lo <= mid)) (PreH7 : (mid < hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (mid = (Z.quot (lo + hi) 2))) (PreH13 : (lo <= pos)) (PreH14 : (pos <= hi)) (PreH15 : (((2 * v) + 1) < 400020)) (PreH16 : (PeriodsOK arr)) (PreH17 : (CellsShaped cells_2)) (PreH18 : (TreeOK cells_2 arr (2 * v) lo mid)) (PreH19 : (TreeOK cells_2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH20 : (CellsAgreeOutside v lo hi cells cells_2)) ,
  TT && emp 
|--
  “ (CellsAgreeOutside v lo hi cells cells1) ” &&
  “ (TreeOK cells1 arr v lo hi) ”
  &&  emp
)


theorem proof_of_update_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_return_wit_2 := by
  change canonical_update_return_wit_2
  unfold canonical_update_return_wit_2
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi pos cells_2 mid cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hm:mid=(lo+hi)/2:=by omega
  have hL:TreeOK cells_2 arr (2*v) lo ((lo+hi)/2):=by rw[←hm];assumption
  have hR:TreeOK cells_2 arr (2*v+1) ((lo+hi)/2+1) hi:=by rw[←hm];assumption
  have htree:=tree_after_pull cells_2 cells1 arr v lo hi (by omega) (by omega) hL hR (by assumption) (by assumption)
  have hframe:=cells_frame_trans cells cells_2 cells1 v lo hi (by assumption) (cells_frame_row cells_2 cells1 v lo hi (by assumption))
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells1)) := by
    cancel
  have hp0 : (CellsShaped (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (TreeOK (cells1) arr v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (CellsAgreeOutside v lo hi cells (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cells1,hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_update_partial_solve_wit_4_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeStaleAt cells arr (2 * v) lo (Z.quot (lo + hi) 2) pos) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH11 : (pos <= (Z.quot (lo + hi) 2))) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (TreeStaleAt cells arr (2 * v) lo (Z.quot (lo + hi) 2) pos) ”
)


theorem proof_of_update_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_partial_solve_wit_4_pure := by
  change canonical_update_partial_solve_wit_4_pure
  unfold canonical_update_partial_solve_wit_4_pure
  left
  intro cells arr n v lo hi pos H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hstaleL:=stale_left cells arr v lo hi pos (by omega) (by assumption)
  have hstaleR:=stale_right cells arr v lo hi pos (by omega) (by assumption)
  have hp0 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (lo <= pos) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (pos <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (TreeStaleAt cells arr (2 * v) lo (Z.quot (lo + hi) 2) pos) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : ((Z.quot (lo + hi) 2) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp7,hp8,hp9⟩

private noncomputable def canonical_update_partial_solve_wit_5_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos > (Z.quot (lo + hi) 2))) (PreH2 : (lo ≠ hi)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (hi <= n)) (PreH5 : (n = ((@Zlength Int) (arr)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (lo <= pos)) (PreH9 : (pos <= hi)) (PreH10 : (PeriodsOK arr)) (PreH11 : (CellsShaped cells)) (PreH12 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeStaleAt cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi pos) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) ,
forall (PreH1 : (pos <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (v <= INT_MAX)) (PreH5 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH6 : (pos >= INT_MIN)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH11 : (pos > (Z.quot (lo + hi) 2))) (PreH12 : (lo ≠ hi)) (PreH13 : (NodeFits v lo hi)) (PreH14 : (hi <= n)) (PreH15 : (n = ((@Zlength Int) (arr)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (lo <= pos)) (PreH19 : (pos <= hi)) (PreH20 : (PeriodsOK arr)) (PreH21 : (CellsShaped cells)) (PreH22 : (TreeStaleAt cells arr v lo hi pos)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (TreeStaleAt cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi pos) ”
)


theorem proof_of_update_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_partial_solve_wit_5_pure := by
  change canonical_update_partial_solve_wit_5_pure
  unfold canonical_update_partial_solve_wit_5_pure
  left
  intro cells arr n v lo hi pos H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hstaleL:=stale_left cells arr v lo hi pos (by omega) (by assumption)
  have hstaleR:=stale_right cells arr v lo hi pos (by omega) (by assumption)
  have hp0 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (((Z.quot (lo + hi) 2) + 1) <= pos) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (pos <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (TreeStaleAt cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi pos) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp8,hp9⟩

private noncomputable def canonical_update_partial_solve_wit_6_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (1 <= lo)) (PreH3 : (lo <= mid)) (PreH4 : (mid < hi)) (PreH5 : (hi <= n)) (PreH6 : (n = ((@Zlength Int) (arr)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (mid = (Z.quot (lo + hi) 2))) (PreH10 : (lo <= pos)) (PreH11 : (pos <= hi)) (PreH12 : (((2 * v) + 1) < 400020)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells2)) (PreH15 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH16 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH17 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ” &&
  “ (1 <= v) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (pos : Int) (cells2 : (List (List (Option Int)))) (mid : Int) ,
forall (PreH1 : (mid <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (mid >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (v >= INT_MIN)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= mid)) (PreH14 : (mid < hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (mid = (Z.quot (lo + hi) 2))) (PreH20 : (lo <= pos)) (PreH21 : (pos <= hi)) (PreH22 : (((2 * v) + 1) < 400020)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells2)) (PreH25 : (TreeOK cells2 arr (2 * v) lo mid)) (PreH26 : (TreeOK cells2 arr ((2 * v) + 1) (mid + 1) hi)) (PreH27 : (CellsAgreeOutside v lo hi cells cells2)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells2)
|--
  “ (1 <= v) ” &&
  “ (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) ” &&
  “ (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) ”
)


theorem proof_of_update_partial_solve_wit_6_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_partial_solve_wit_6_pure := by
  change canonical_update_partial_solve_wit_6_pure
  unfold canonical_update_partial_solve_wit_6_pure
  left
  intro cells arr n v lo hi pos cells2 mid H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hchildL:=node_fits_bounds (2*v) lo ((lo+hi)/2) hchild.1
  try have hchildR:=node_fits_bounds (2*v+1) ((lo+hi)/2+1) hi hchild.2
  have hm:mid=(lo+hi)/2:=by omega
  have hrootL:RowIs cells2 (2*v) (NodeSlice arr lo mid):=by
    have h:TreeOK cells2 arr (2*v) lo mid:=by assumption
    exact h _ _ _ (InSub.self _ _ _)
  have hrootR:RowIs cells2 (2*v+1) (NodeSlice arr (mid+1) hi):=by
    have h:TreeOK cells2 arr (2*v+1) (mid+1) hi:=by assumption
    exact h _ _ _ (InSub.self _ _ _)
  have hp0 : (((2 * v) + 1) < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (lo <= mid) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (mid < hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (hi <= ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (((@Zlength Int) (arr)) <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (CellsShaped cells2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) (mid))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) ((mid + 1)) (hi))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (RowIs cells2 ((2 * v) + 1) (NodeSlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (RowIs cells2 (2 * v) (NodeSlice (arr) (lo) ((Z.quot (lo + hi) 2)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp10,hp11,hp12⟩

private noncomputable def canonical_query_safety_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ”
)


theorem proof_of_query_safety_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_safety_wit_1 := by
  change canonical_query_safety_wit_1
  unfold canonical_query_safety_wit_1
  left
  intro cells arr n v lo hi ql qr t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hcell:=root_row_cell cells arr v lo hi (Z.rem t 60) __default (by rw[hshape.1];omega) htree (by omega)
  have hval:=mixed_val_of_some _ _ _ hcell
  have hb:=delta_bounds (NodeSlice arr lo hi) (Z.rem t 60)
  have hslice:=node_slice_facts arr lo hi (by omega) hperiods
  rw[hslice.1] at hb
  have hp0 : ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= INT_MAX) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : ((INT_MIN) <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1⟩

private noncomputable def canonical_query_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits v lo hi) ” &&
  “ (1 <= v) ” &&
  “ (v < 400020) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ (n = ((@Zlength Int) (arr))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= ql) ” &&
  “ (ql <= qr) ” &&
  “ (qr <= n) ” &&
  “ (lo <= qr) ” &&
  “ (ql <= hi) ” &&
  “ ((0 : Int) <= t) ” &&
  “ ((t + (2 * ((hi - lo) + 1))) <= 400000) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ ((Z.rem t 60) < 60) ” &&
  “ (PeriodsOK arr) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr v lo hi) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (NodeFits v lo hi)) (PreH2 : (hi <= n)) (PreH3 : (n = ((@Zlength Int) (arr)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= ql)) (PreH7 : (ql <= qr)) (PreH8 : (qr <= n)) (PreH9 : (lo <= qr)) (PreH10 : (ql <= hi)) (PreH11 : ((0 : Int) <= t)) (PreH12 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH13 : (PeriodsOK arr)) (PreH14 : (CellsShaped cells)) (PreH15 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ ((Z.rem t 60) < 60) ” &&
  “ ((0 : Int) <= (Z.rem t 60)) ” &&
  “ (lo <= hi) ” &&
  “ (1 <= lo) ” &&
  “ (v < 400020) ” &&
  “ (1 <= v) ”
  &&  emp
)


theorem proof_of_query_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_entail_wit_1 := by
  change canonical_query_entail_wit_1
  unfold canonical_query_entail_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi ql qr t H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells) := by
    cancel
  have hp0 : (NodeFits v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= v) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (v < 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (1 <= lo) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (lo <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (1 <= ql) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (ql <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (qr <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (lo <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (ql <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : ((t + (2 * ((hi - lo) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : ((0 : Int) <= (Z.rem t 60)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : ((Z.rem t 60) < 60) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp18 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp19 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp20 : (TreeOK cells arr v lo hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hsp heap hh⟩

private noncomputable def canonical_query_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : ((0 : Int) <= t)) (PreH25 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH26 : ((0 : Int) <= (Z.rem t 60))) (PreH27 : ((Z.rem t 60) < 60)) (PreH28 : (PeriodsOK arr)) (PreH29 : (CellsShaped cells)) (PreH30 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval_2 = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval_2) ” &&
  “ (retval_2 <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (ql > lo)) (PreH10 : (NodeFits v lo hi)) (PreH11 : (1 <= v)) (PreH12 : (v < 400020)) (PreH13 : (1 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= n)) (PreH16 : (n = ((@Zlength Int) (arr)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (1 <= ql)) (PreH20 : (ql <= qr)) (PreH21 : (qr <= n)) (PreH22 : (lo <= qr)) (PreH23 : (ql <= hi)) (PreH24 : ((0 : Int) <= t)) (PreH25 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH26 : ((0 : Int) <= (Z.rem t 60))) (PreH27 : ((Z.rem t 60) < 60)) (PreH28 : (PeriodsOK arr)) (PreH29 : (CellsShaped cells)) (PreH30 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (t <= (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval))) ” &&
  “ ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)


theorem proof_of_query_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_return_wit_1 := by
  change canonical_query_return_wit_1
  unfold canonical_query_return_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi ql qr t retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hsem:retval_2=cross (QuerySlice arr lo hi ql qr) t:=by
    rw[query_slice_split arr lo (Z.quot (lo+hi) 2) hi ql qr (by omega) (by omega),cross_app,←H4]
    exact H1
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells) := by
    cancel
  have hp0 : (retval_2 = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (t <= retval_2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (retval_2 <= (t + (2 * ((hi - lo) + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_query_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Int) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : ((0 : Int) <= t)) (PreH26 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH27 : ((0 : Int) <= (Z.rem t 60))) (PreH28 : ((Z.rem t 60) < 60)) (PreH29 : (PeriodsOK arr)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval_2 = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval_2) ” &&
  “ (retval_2 <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)))) (PreH2 : (retval <= retval_2)) (PreH3 : (retval_2 <= (retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH5 : (t <= retval)) (PreH6 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH7 : (ql <= (Z.quot (lo + hi) 2))) (PreH8 : (qr > (Z.quot (lo + hi) 2))) (PreH9 : (hi > qr)) (PreH10 : (ql <= lo)) (PreH11 : (NodeFits v lo hi)) (PreH12 : (1 <= v)) (PreH13 : (v < 400020)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= n)) (PreH17 : (n = ((@Zlength Int) (arr)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 100000)) (PreH20 : (1 <= ql)) (PreH21 : (ql <= qr)) (PreH22 : (qr <= n)) (PreH23 : (lo <= qr)) (PreH24 : (ql <= hi)) (PreH25 : ((0 : Int) <= t)) (PreH26 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH27 : ((0 : Int) <= (Z.rem t 60))) (PreH28 : ((Z.rem t 60) < 60)) (PreH29 : (PeriodsOK arr)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (t <= (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval))) ” &&
  “ ((cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (retval)) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)


theorem proof_of_query_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_return_wit_2 := by
  change canonical_query_return_wit_2
  unfold canonical_query_return_wit_2
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi ql qr t retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hsem:retval_2=cross (QuerySlice arr lo hi ql qr) t:=by
    rw[query_slice_split arr lo (Z.quot (lo+hi) 2) hi ql qr (by omega) (by omega),cross_app,←H4]
    exact H1
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells) := by
    cancel
  have hp0 : (retval_2 = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (t <= retval_2) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (retval_2 <= (t + (2 * ((hi - lo) + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_query_return_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)


theorem proof_of_query_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_return_wit_3 := by
  change canonical_query_return_wit_3
  unfold canonical_query_return_wit_3
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi ql qr t retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hsem:retval=cross (QuerySlice arr lo hi ql qr) t:=by
    rw[query_slice_right arr lo (Z.quot (lo+hi) 2) hi ql qr (by omega) (by omega)]
    exact H1
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells) := by
    cancel
  have hp0 : (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (t <= retval) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (retval <= (t + (2 * ((hi - lo) + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_query_return_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (((Z.quot (lo + hi) 2) + 1)) (hi) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))))) (PreH4 : (ql > (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)


theorem proof_of_query_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_return_wit_4 := by
  change canonical_query_return_wit_4
  unfold canonical_query_return_wit_4
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi ql qr t retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hsem:retval=cross (QuerySlice arr lo hi ql qr) t:=by
    rw[query_slice_right arr lo (Z.quot (lo+hi) 2) hi ql qr (by omega) (by omega)]
    exact H1
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells) := by
    cancel
  have hp0 : (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (t <= retval) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (retval <= (t + (2 * ((hi - lo) + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_query_return_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : ((0 : Int) <= t)) (PreH21 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH22 : ((0 : Int) <= (Z.rem t 60))) (PreH23 : ((Z.rem t 60) < 60)) (PreH24 : (PeriodsOK arr)) (PreH25 : (CellsShaped cells)) (PreH26 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (ql > lo)) (PreH6 : (NodeFits v lo hi)) (PreH7 : (1 <= v)) (PreH8 : (v < 400020)) (PreH9 : (1 <= lo)) (PreH10 : (lo <= hi)) (PreH11 : (hi <= n)) (PreH12 : (n = ((@Zlength Int) (arr)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (1 <= ql)) (PreH16 : (ql <= qr)) (PreH17 : (qr <= n)) (PreH18 : (lo <= qr)) (PreH19 : (ql <= hi)) (PreH20 : ((0 : Int) <= t)) (PreH21 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH22 : ((0 : Int) <= (Z.rem t 60))) (PreH23 : ((Z.rem t 60) < 60)) (PreH24 : (PeriodsOK arr)) (PreH25 : (CellsShaped cells)) (PreH26 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)


theorem proof_of_query_return_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_return_wit_5 := by
  change canonical_query_return_wit_5
  unfold canonical_query_return_wit_5
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi ql qr t retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hsem:retval=cross (QuerySlice arr lo hi ql qr) t:=by
    rw[query_slice_left arr lo (Z.quot (lo+hi) 2) hi ql qr (by omega) (by omega)]
    exact H1
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells) := by
    cancel
  have hp0 : (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (t <= retval) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (retval <= (t + (2 * ((hi - lo) + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_query_return_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= retval) ” &&
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (qr <= (Z.quot (lo + hi) 2))) (PreH5 : (hi > qr)) (PreH6 : (ql <= lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  TT && emp 
|--
  “ (retval <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  emp
)


theorem proof_of_query_return_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_return_wit_6 := by
  change canonical_query_return_wit_6
  unfold canonical_query_return_wit_6
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi ql qr t retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hsem:retval=cross (QuerySlice arr lo hi ql qr) t:=by
    rw[query_slice_left arr lo (Z.quot (lo+hi) 2) hi ql qr (by omega) (by omega)]
    exact H1
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells) := by
    cancel
  have hp0 : (retval = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (t <= retval) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (retval <= (t + (2 * ((hi - lo) + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_query_return_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ” &&
  “ (t <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ” &&
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= (t + (2 * ((hi - lo) + 1)))) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
|--
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= (t + (2 * ((hi - lo) + 1)))) ” &&
  “ (t <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) ” &&
  “ ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) ”
  &&  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
)


theorem proof_of_query_return_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_return_wit_7 := by
  change canonical_query_return_wit_7
  unfold canonical_query_return_wit_7
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro cells arr n v lo hi ql qr t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hcell:=root_row_cell cells arr v lo hi (Z.rem t 60) __default (by rw[hshape.1];omega) htree (by omega)
  have hval:=mixed_val_of_some _ _ _ hcell
  have hb:=delta_bounds (NodeSlice arr lo hi) (Z.rem t 60)
  have hslice:=node_slice_facts arr lo hi (by omega) hperiods
  rw[hslice.1] at hb
  have hsem:t+Array2.mixed_val (Znth v cells __default) (Z.rem t 60)=cross (QuerySlice arr lo hi ql qr) t:=by
    rw[hval,query_slice_full arr lo hi ql qr (by omega) (by omega)]
    exact (cross_as_table (NodeSlice arr lo hi) t hslice.2 (by omega)).symm
  have hrestore:=restore_mixed_cell cells v (Z.rem t 60) _ __default hcell
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (v) (((@replace_Znth (Option Int)) ((Z.rem t 60)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))))) ((Znth v cells __default)))) (cells)))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
    |-- (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells) := by
    rw[hrestore]
    cancel
  have hp0 : ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) = (cross ((QuerySlice (arr) (lo) (hi) (ql) (qr))) (t))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (t <= (t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : ((t + ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth v cells __default)) ((Z.rem t 60)))) <= (t + (2 * ((hi - lo) + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_query_partial_solve_wit_1_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (hi <= qr)) (PreH2 : (ql <= lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth v cells __default) (Z.rem t 60)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (t >= INT_MIN)) (PreH8 : (qr >= INT_MIN)) (PreH9 : (ql >= INT_MIN)) (PreH10 : (hi >= INT_MIN)) (PreH11 : (lo >= INT_MIN)) (PreH12 : (v >= INT_MIN)) (PreH13 : (hi <= qr)) (PreH14 : (ql <= lo)) (PreH15 : (NodeFits v lo hi)) (PreH16 : (1 <= v)) (PreH17 : (v < 400020)) (PreH18 : (1 <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi <= n)) (PreH21 : (n = ((@Zlength Int) (arr)))) (PreH22 : (1 <= n)) (PreH23 : (n <= 100000)) (PreH24 : (1 <= ql)) (PreH25 : (ql <= qr)) (PreH26 : (qr <= n)) (PreH27 : (lo <= qr)) (PreH28 : (ql <= hi)) (PreH29 : ((0 : Int) <= t)) (PreH30 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH31 : ((0 : Int) <= (Z.rem t 60))) (PreH32 : ((Z.rem t 60) < 60)) (PreH33 : (PeriodsOK arr)) (PreH34 : (CellsShaped cells)) (PreH35 : (TreeOK cells arr v lo hi)) ,
  ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth v cells __default) (Z.rem t 60)) ”
)


theorem proof_of_query_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_partial_solve_wit_1_pure := by
  change canonical_query_partial_solve_wit_1_pure
  unfold canonical_query_partial_solve_wit_1_pure
  left
  intro cells arr n v lo hi ql qr t __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hcell:=root_row_cell cells arr v lo hi (Z.rem t 60) __default (by rw[hshape.1];omega) htree (by omega)
  have hval:=mixed_val_of_some _ _ _ hcell
  have hb:=delta_bounds (NodeSlice arr lo hi) (Z.rem t 60)
  have hslice:=node_slice_facts arr lo hi (by omega) hperiods
  rw[hslice.1] at hb
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth v cells __default) (Z.rem t 60)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact hp0

private noncomputable def canonical_query_partial_solve_wit_2_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (ql > lo)) (PreH3 : (NodeFits v lo hi)) (PreH4 : (1 <= v)) (PreH5 : (v < 400020)) (PreH6 : (1 <= lo)) (PreH7 : (lo <= hi)) (PreH8 : (hi <= n)) (PreH9 : (n = ((@Zlength Int) (arr)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (1 <= ql)) (PreH13 : (ql <= qr)) (PreH14 : (qr <= n)) (PreH15 : (lo <= qr)) (PreH16 : (ql <= hi)) (PreH17 : ((0 : Int) <= t)) (PreH18 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH19 : ((0 : Int) <= (Z.rem t 60))) (PreH20 : ((Z.rem t 60) < 60)) (PreH21 : (PeriodsOK arr)) (PreH22 : (CellsShaped cells)) (PreH23 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (ql > lo)) (PreH17 : (NodeFits v lo hi)) (PreH18 : (1 <= v)) (PreH19 : (v < 400020)) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : (n = ((@Zlength Int) (arr)))) (PreH24 : (1 <= n)) (PreH25 : (n <= 100000)) (PreH26 : (1 <= ql)) (PreH27 : (ql <= qr)) (PreH28 : (qr <= n)) (PreH29 : (lo <= qr)) (PreH30 : (ql <= hi)) (PreH31 : ((0 : Int) <= t)) (PreH32 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH33 : ((0 : Int) <= (Z.rem t 60))) (PreH34 : ((Z.rem t 60) < 60)) (PreH35 : (PeriodsOK arr)) (PreH36 : (CellsShaped cells)) (PreH37 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”
)


theorem proof_of_query_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_partial_solve_wit_2_pure := by
  change canonical_query_partial_solve_wit_2_pure
  unfold canonical_query_partial_solve_wit_2_pure
  left
  intro cells arr n v lo hi ql qr t H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hp0 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (1 <= ql) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (ql <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (qr <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (lo <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (ql <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((Z.quot (lo + hi) 2) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp11,hp12,hp13,hp14⟩

private noncomputable def canonical_query_partial_solve_wit_3_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (qr <= (Z.quot (lo + hi) 2))) (PreH2 : (hi > qr)) (PreH3 : (ql <= lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (qr <= (Z.quot (lo + hi) 2))) (PreH16 : (hi > qr)) (PreH17 : (ql <= lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) <= n) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”
)


theorem proof_of_query_partial_solve_wit_3_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_partial_solve_wit_3_pure := by
  change canonical_query_partial_solve_wit_3_pure
  unfold canonical_query_partial_solve_wit_3_pure
  left
  intro cells arr n v lo hi ql qr t H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hp0 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (1 <= ql) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (ql <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (qr <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (lo <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (ql <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((Z.quot (lo + hi) 2) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp11,hp12,hp13,hp14⟩

private noncomputable def canonical_query_partial_solve_wit_4_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)


theorem proof_of_query_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_partial_solve_wit_4_pure := by
  change canonical_query_partial_solve_wit_4_pure
  unfold canonical_query_partial_solve_wit_4_pure
  left
  intro cells arr n v lo hi ql qr t H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hp0 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (1 <= ql) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (ql <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (qr <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((Z.quot (lo + hi) 2) + 1) <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (ql <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp12,hp13,hp14⟩

private noncomputable def canonical_query_partial_solve_wit_5_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql > (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql > (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi)) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Int) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : ((0 : Int) <= t)) (PreH34 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH35 : ((0 : Int) <= (Z.rem t 60))) (PreH36 : ((Z.rem t 60) < 60)) (PreH37 : (PeriodsOK arr)) (PreH38 : (CellsShaped cells)) (PreH39 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)


theorem proof_of_query_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_partial_solve_wit_5_pure := by
  change canonical_query_partial_solve_wit_5_pure
  unfold canonical_query_partial_solve_wit_5_pure
  left
  intro cells arr n v lo hi ql qr t H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hp0 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (1 <= ql) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (ql <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (qr <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((Z.quot (lo + hi) 2) + 1) <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (ql <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((t + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp12,hp13,hp14⟩

private noncomputable def canonical_query_partial_solve_wit_6_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (ql > lo)) (PreH4 : (NodeFits v lo hi)) (PreH5 : (1 <= v)) (PreH6 : (v < 400020)) (PreH7 : (1 <= lo)) (PreH8 : (lo <= hi)) (PreH9 : (hi <= n)) (PreH10 : (n = ((@Zlength Int) (arr)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= ql)) (PreH14 : (ql <= qr)) (PreH15 : (qr <= n)) (PreH16 : (lo <= qr)) (PreH17 : (ql <= hi)) (PreH18 : ((0 : Int) <= t)) (PreH19 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH20 : ((0 : Int) <= (Z.rem t 60))) (PreH21 : ((Z.rem t 60) < 60)) (PreH22 : (PeriodsOK arr)) (PreH23 : (CellsShaped cells)) (PreH24 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql <= (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (ql > lo)) (PreH18 : (NodeFits v lo hi)) (PreH19 : (1 <= v)) (PreH20 : (v < 400020)) (PreH21 : (1 <= lo)) (PreH22 : (lo <= hi)) (PreH23 : (hi <= n)) (PreH24 : (n = ((@Zlength Int) (arr)))) (PreH25 : (1 <= n)) (PreH26 : (n <= 100000)) (PreH27 : (1 <= ql)) (PreH28 : (ql <= qr)) (PreH29 : (qr <= n)) (PreH30 : (lo <= qr)) (PreH31 : (ql <= hi)) (PreH32 : ((0 : Int) <= t)) (PreH33 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH34 : ((0 : Int) <= (Z.rem t 60))) (PreH35 : ((Z.rem t 60) < 60)) (PreH36 : (PeriodsOK arr)) (PreH37 : (CellsShaped cells)) (PreH38 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”
)


theorem proof_of_query_partial_solve_wit_6_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_partial_solve_wit_6_pure := by
  change canonical_query_partial_solve_wit_6_pure
  unfold canonical_query_partial_solve_wit_6_pure
  left
  intro cells arr n v lo hi ql qr t H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hp0 : ((Z.quot (lo + hi) 2) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (1 <= ql) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (ql <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (qr <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (lo <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (ql <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp12,hp13,hp14⟩

private noncomputable def canonical_query_partial_solve_wit_7_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (ql <= (Z.quot (lo + hi) 2))) (PreH2 : (qr > (Z.quot (lo + hi) 2))) (PreH3 : (hi > qr)) (PreH4 : (ql <= lo)) (PreH5 : (NodeFits v lo hi)) (PreH6 : (1 <= v)) (PreH7 : (v < 400020)) (PreH8 : (1 <= lo)) (PreH9 : (lo <= hi)) (PreH10 : (hi <= n)) (PreH11 : (n = ((@Zlength Int) (arr)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= ql)) (PreH15 : (ql <= qr)) (PreH16 : (qr <= n)) (PreH17 : (lo <= qr)) (PreH18 : (ql <= hi)) (PreH19 : ((0 : Int) <= t)) (PreH20 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH21 : ((0 : Int) <= (Z.rem t 60))) (PreH22 : ((Z.rem t 60) < 60)) (PreH23 : (PeriodsOK arr)) (PreH24 : (CellsShaped cells)) (PreH25 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (t >= INT_MIN)) (PreH9 : (qr >= INT_MIN)) (PreH10 : (ql >= INT_MIN)) (PreH11 : (hi >= INT_MIN)) (PreH12 : (lo >= INT_MIN)) (PreH13 : (v >= INT_MIN)) (PreH14 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH15 : (ql <= (Z.quot (lo + hi) 2))) (PreH16 : (qr > (Z.quot (lo + hi) 2))) (PreH17 : (hi > qr)) (PreH18 : (ql <= lo)) (PreH19 : (NodeFits v lo hi)) (PreH20 : (1 <= v)) (PreH21 : (v < 400020)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= n)) (PreH25 : (n = ((@Zlength Int) (arr)))) (PreH26 : (1 <= n)) (PreH27 : (n <= 100000)) (PreH28 : (1 <= ql)) (PreH29 : (ql <= qr)) (PreH30 : (qr <= n)) (PreH31 : (lo <= qr)) (PreH32 : (ql <= hi)) (PreH33 : ((0 : Int) <= t)) (PreH34 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH35 : ((0 : Int) <= (Z.rem t 60))) (PreH36 : ((Z.rem t 60) < 60)) (PreH37 : (PeriodsOK arr)) (PreH38 : (CellsShaped cells)) (PreH39 : (TreeOK cells arr v lo hi)) ,
  ((( &( "mt" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) ” &&
  “ (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) ”
)


theorem proof_of_query_partial_solve_wit_7_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_partial_solve_wit_7_pure := by
  change canonical_query_partial_solve_wit_7_pure
  unfold canonical_query_partial_solve_wit_7_pure
  left
  intro cells arr n v lo hi ql qr t H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hp0 : ((Z.quot (lo + hi) 2) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (1 <= ql) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (ql <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (qr <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (lo <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (ql <= (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : ((0 : Int) <= t) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : ((t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (TreeOK cells arr (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (NodeFits (2 * v) lo (Z.quot (lo + hi) 2)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp13,hp14⟩

private noncomputable def canonical_query_partial_solve_wit_8_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (ql > lo)) (PreH7 : (NodeFits v lo hi)) (PreH8 : (1 <= v)) (PreH9 : (v < 400020)) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : (n = ((@Zlength Int) (arr)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (1 <= ql)) (PreH17 : (ql <= qr)) (PreH18 : (qr <= n)) (PreH19 : (lo <= qr)) (PreH20 : (ql <= hi)) (PreH21 : ((0 : Int) <= t)) (PreH22 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH23 : ((0 : Int) <= (Z.rem t 60))) (PreH24 : ((Z.rem t 60) < 60)) (PreH25 : (PeriodsOK arr)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH20 : (ql <= (Z.quot (lo + hi) 2))) (PreH21 : (qr > (Z.quot (lo + hi) 2))) (PreH22 : (ql > lo)) (PreH23 : (NodeFits v lo hi)) (PreH24 : (1 <= v)) (PreH25 : (v < 400020)) (PreH26 : (1 <= lo)) (PreH27 : (lo <= hi)) (PreH28 : (hi <= n)) (PreH29 : (n = ((@Zlength Int) (arr)))) (PreH30 : (1 <= n)) (PreH31 : (n <= 100000)) (PreH32 : (1 <= ql)) (PreH33 : (ql <= qr)) (PreH34 : (qr <= n)) (PreH35 : (lo <= qr)) (PreH36 : (ql <= hi)) (PreH37 : ((0 : Int) <= t)) (PreH38 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH39 : ((0 : Int) <= (Z.rem t 60))) (PreH40 : ((Z.rem t 60) < 60)) (PreH41 : (PeriodsOK arr)) (PreH42 : (CellsShaped cells)) (PreH43 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)


theorem proof_of_query_partial_solve_wit_8_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_partial_solve_wit_8_pure := by
  change canonical_query_partial_solve_wit_8_pure
  unfold canonical_query_partial_solve_wit_8_pure
  left
  intro cells arr n v lo hi ql qr t retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hp0 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (1 <= ql) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (ql <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (qr <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((Z.quot (lo + hi) 2) + 1) <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (ql <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : ((0 : Int) <= retval) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : ((retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp13,hp14⟩

private noncomputable def canonical_query_partial_solve_wit_9_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH2 : (t <= retval)) (PreH3 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH4 : (ql <= (Z.quot (lo + hi) 2))) (PreH5 : (qr > (Z.quot (lo + hi) 2))) (PreH6 : (hi > qr)) (PreH7 : (ql <= lo)) (PreH8 : (NodeFits v lo hi)) (PreH9 : (1 <= v)) (PreH10 : (v < 400020)) (PreH11 : (1 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= n)) (PreH14 : (n = ((@Zlength Int) (arr)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (1 <= ql)) (PreH18 : (ql <= qr)) (PreH19 : (qr <= n)) (PreH20 : (lo <= qr)) (PreH21 : (ql <= hi)) (PreH22 : ((0 : Int) <= t)) (PreH23 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH24 : ((0 : Int) <= (Z.rem t 60))) (PreH25 : ((Z.rem t 60) < 60)) (PreH26 : (PeriodsOK arr)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
) ∨
(
forall (cells : (List (List (Option Int)))) (arr : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) (ql : Int) (qr : Int) (t : Int) (retval : Int) ,
forall (PreH1 : (t <= INT_MAX)) (PreH2 : (qr <= INT_MAX)) (PreH3 : (ql <= INT_MAX)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH8 : (retval <= INT_MAX)) (PreH9 : (t >= INT_MIN)) (PreH10 : (qr >= INT_MIN)) (PreH11 : (ql >= INT_MIN)) (PreH12 : (hi >= INT_MIN)) (PreH13 : (lo >= INT_MIN)) (PreH14 : (v >= INT_MIN)) (PreH15 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH16 : (retval >= INT_MIN)) (PreH17 : (retval = (cross ((QuerySlice (arr) (lo) ((Z.quot (lo + hi) 2)) (ql) (qr))) (t)))) (PreH18 : (t <= retval)) (PreH19 : (retval <= (t + (2 * (((Z.quot (lo + hi) 2) - lo) + 1))))) (PreH20 : (ql <= (Z.quot (lo + hi) 2))) (PreH21 : (qr > (Z.quot (lo + hi) 2))) (PreH22 : (hi > qr)) (PreH23 : (ql <= lo)) (PreH24 : (NodeFits v lo hi)) (PreH25 : (1 <= v)) (PreH26 : (v < 400020)) (PreH27 : (1 <= lo)) (PreH28 : (lo <= hi)) (PreH29 : (hi <= n)) (PreH30 : (n = ((@Zlength Int) (arr)))) (PreH31 : (1 <= n)) (PreH32 : (n <= 100000)) (PreH33 : (1 <= ql)) (PreH34 : (ql <= qr)) (PreH35 : (qr <= n)) (PreH36 : (lo <= qr)) (PreH37 : (ql <= hi)) (PreH38 : ((0 : Int) <= t)) (PreH39 : ((t + (2 * ((hi - lo) + 1))) <= 400000)) (PreH40 : ((0 : Int) <= (Z.rem t 60))) (PreH41 : ((Z.rem t 60) < 60)) (PreH42 : (PeriodsOK arr)) (PreH43 : (CellsShaped cells)) (PreH44 : (TreeOK cells arr v lo hi)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** ((( &( "mt" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ql" ) )) # Int |-> (ql))
  ** ((( &( "qr" ) )) # Int |-> (qr))
  ** ((( &( "t" ) )) # Int |-> (t))
|--
  “ (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ” &&
  “ (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) ”
)


theorem proof_of_query_partial_solve_wit_9_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.query_partial_solve_wit_9_pure := by
  change canonical_query_partial_solve_wit_9_pure
  unfold canonical_query_partial_solve_wit_9_pure
  left
  intro cells arr n v lo hi ql qr t retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28
  intro heap hh
  have hfits:NodeFits v lo hi:=by assumption
  have hbounds:=node_fits_bounds v lo hi hfits
  have hperiods:PeriodsOK arr:=by assumption
  have hshape:CellsShaped cells:=by assumption
  have htree:TreeOK cells arr v lo hi:=by assumption
  have hmidQ:=mid_quot_div lo hi (by omega)
  have hrem:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg (by omega)
  try have hchild:=node_fits_child v lo hi hfits (by omega)
  try have hlefttree:=tree_ok_left cells arr v lo hi (by omega) htree
  try have hrighttree:=tree_ok_right cells arr v lo hi (by omega) htree
  have hp0 : (hi <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (1 <= ql) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (ql <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (qr <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((Z.quot (lo + hi) 2) + 1) <= qr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (ql <= hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : ((0 : Int) <= retval) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : ((retval + (2 * ((hi - ((Z.quot (lo + hi) 2) + 1)) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (TreeOK cells arr ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (NodeFits ((2 * v) + 1) ((Z.quot (lo + hi) 2) + 1) hi) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp13,hp14⟩

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Int) (kinds)))) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int))))))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6))))) ,
  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1))
|--
  EX copied : (List Int), EX cells0_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (copied = (NodeSlice (periods) (1) ((1 - 1)))) ” &&
  “ (CellsShaped cells0_2) ”
  &&  (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 1 copied)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1))
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (periods)))) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (q = ((@Zlength Int) (kinds)))) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((2 <= (Znth i periods (0 : Int))) ∧ ((Znth i periods (0 : Int)) <= 6)))) (PreH12 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> (((@Znth ((Int × Int) × Int)) (i) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth i kinds (0 : Int))) ((Znth i xs (0 : Int))))) ((Znth i ys (0 : Int))))))) (PreH13 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < q)) -> ((((((Znth i kinds (0 : Int)) = 65) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) < (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth i kinds (0 : Int)) = 67) ∧ (1 <= (Znth i xs (0 : Int)))) ∧ ((Znth i xs (0 : Int)) <= n)) ∧ (2 <= (Znth i ys (0 : Int)))) ∧ ((Znth i ys (0 : Int)) <= 6))))) ,
  TT && emp 
|--
  “ ((@List.nil Int) = (NodeSlice (periods) (1) ((1 - 1)))) ” &&
  “ (PeriodsOK periods) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro periods kinds xs ys queries n a q type qx qy out cells0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro heap hh
  have hp:=periods_of_znth periods (by intro j hj;exact H11 j (by omega))
  have hsp:
    (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1))
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 1 ([]))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) 1 (n + 1))
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells0)) := by
    cancel
    all_goals entailer!
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (q <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (((@Zlength Int) (periods)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (((@Zlength Int) (kinds)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (((@Zlength Int) (xs)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((@Zlength Int) (ys)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (((@Zlength ((Int × Int) × Int)) (queries)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (1 <= 1) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (1 <= (n + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (([]) = (NodeSlice (periods) (1) ((1 - 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (CellsShaped (cells0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨[],cells0,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (i + 1) (copied ++ ((Znth (i - 1) periods (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) (i + 1) (n + 1))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  EX copied_2 : (List Int), EX cells0_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (copied_2 = (NodeSlice (periods) (1) (((i + 1) - 1)))) ” &&
  “ (CellsShaped cells0_2) ”
  &&  (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (i + 1) copied_2)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) (i + 1) (n + 1))
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  TT && emp 
|--
  “ ((copied ++ ((Znth (i - 1) periods (0 : Int)) :: (@List.nil Int))) = (NodeSlice (periods) (1) (((i + 1) - 1)))) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro periods kinds xs ys queries n a q type qx qy out copied cells0 i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro heap hh
  have hcopy:copied++[Znth (i-1) periods 0]=NodeSlice periods 1 (i+1-1):=by
    rw[show i+1-1=i from by omega,node_slice_prefix periods i (by omega),H17]
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (i + 1) (copied ++ ((Znth (i - 1) periods (0 : Int)) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) (i + 1) (n + 1))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (i + 1) (copied++[Znth (i-1) periods 0]))
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) (i + 1) (n + 1))
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells0)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (q <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (((@Zlength Int) (periods)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (((@Zlength Int) (kinds)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (((@Zlength Int) (xs)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((@Zlength Int) (ys)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (((@Zlength ((Int × Int) × Int)) (queries)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (1 <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : ((i + 1) <= (n + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : ((copied++[Znth (i-1) periods 0]) = (NodeSlice (periods) (1) (((i + 1) - 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (CellsShaped (cells0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨copied++[Znth (i-1) periods 0],cells0,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 i copied)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) i (n + 1))
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  EX cells0_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (CellsShaped cells0_2) ”
  &&  (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (copied : (List Int)) (cells0 : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : (1 <= i)) (PreH16 : (i <= (n + 1))) (PreH17 : (copied = (NodeSlice (periods) (1) ((i - 1))))) (PreH18 : (CellsShaped cells0)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 i copied)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  EX cells0_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ (CellsShaped cells0_2) ”
  &&  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0_2)
)


theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro periods kinds xs ys queries n a q type qx qy out copied cells0 i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  intro heap hh
  have hi:i=n+1:=by omega
  have hc:copied=periods:=by
    rw[H17,show i-1=Zlength periods from by omega,node_slice_all]
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 i copied)
  ** (naive_C_Rules.IntArray.undef_seg ( &( "a_" ) ) i (n + 1))
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells0)) := by
    rw[hi,hc]
    cancel
    all_goals entailer!
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (q <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (((@Zlength Int) (periods)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (((@Zlength Int) (kinds)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (((@Zlength Int) (xs)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((@Zlength Int) (ys)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (((@Zlength ((Int × Int) × Int)) (queries)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (CellsShaped (cells0)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨cells0,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 periods 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Int) (periods)) = n)) (PreH9 : (((@Zlength Int) (kinds)) = q)) (PreH10 : (((@Zlength Int) (xs)) = q)) (PreH11 : (((@Zlength Int) (ys)) = q)) (PreH12 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH14 : (PeriodsOK periods)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH17 : (CellsShaped cells0)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
|--
  EX arr : (List Int), EX states : (List (List Int)), EX answers : (List Int), EX cells : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = (AskCount (queries) ((0 : Int)))) ” &&
  “ (((@Zlength (List Int)) (states)) = ((0 : Int) + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (arr = ((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr)) = n) ” &&
  “ (PeriodsOK arr) ” &&
  “ (((@Zlength Int) (answers)) = (0 : Int)) ” &&
  “ (CellsShaped cells) ” &&
  “ (TreeOK cells arr 1 1 n) ” &&
  “ (QueryStepsOK queries states (0 : Int)) ” &&
  “ (AnswersOK queries states answers (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out (0 : Int) answers)
  ** (naive_C_Rules.IntArray.undef_seg out (0 : Int) q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (cells0 : (List (List (Option Int)))) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 periods 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells0 cells1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 100000)) (PreH8 : (((@Zlength Int) (periods)) = n)) (PreH9 : (((@Zlength Int) (kinds)) = q)) (PreH10 : (((@Zlength Int) (xs)) = q)) (PreH11 : (((@Zlength Int) (ys)) = q)) (PreH12 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH14 : (PeriodsOK periods)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH17 : (CellsShaped cells0)) ,
  TT && emp 
|--
  EX states : (List (List Int)),
  “ (periods = ((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (kinds))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) = (AskCount (queries) ((0 : Int)))) ” &&
  “ (((@Zlength (List Int)) (states)) = ((0 : Int) + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))))) = ((@Zlength Int) (periods))) ” &&
  “ (PeriodsOK ((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (TreeOK cells1 ((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) 1 1 ((@Zlength Int) (periods))) ” &&
  “ (QueryStepsOK queries states (0 : Int)) ” &&
  “ (AnswersOK queries states (@List.nil Int) (0 : Int)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_entail_wit_4 := by
  change canonical_solver_entail_wit_4
  unfold canonical_solver_entail_wit_4
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro periods kinds xs ys queries n a q type qx qy out cells cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hac:=ask_count_zero queries
  have hstep:QueryStepsOK queries [periods] 0:=by intro j hj;omega
  have hans:AnswersOK queries [periods] [] 0:=by intro j hj;omega
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out (0 : Int) ([]))
  ** (naive_C_Rules.IntArray.undef_seg out (0 : Int) q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) (periods))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells1)) := by
    cancel
    sep_apply naive_C_Rules.IntArray.undef_full_to_undef_seg out q
    cancel
    intro h hs
    exact (naive_C_Rules.IntArray.full_empty out 0).2 h ⟨rfl,hs⟩
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (q <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (((@Zlength Int) (periods)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (((@Zlength Int) (kinds)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (((@Zlength Int) (xs)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((@Zlength Int) (ys)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (((@Zlength ((Int × Int) × Int)) (queries)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : ((0 : Int) <= q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : ((0 : Int) = (AskCount (queries) ((0 : Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp18 : (((@Zlength (List Int)) (([periods]))) = ((0 : Int) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp19 : (((@Znth (List Int)) ((0 : Int)) (([periods])) ((@List.nil Int))) = periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp20 : ((periods) = ((@Znth (List Int)) ((0 : Int)) (([periods])) ((@List.nil Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp21 : (((@Zlength Int) ((periods))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp22 : (PeriodsOK (periods)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp23 : (((@Zlength Int) (([]))) = (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp24 : (CellsShaped (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp25 : (TreeOK (cells1) (periods) 1 1 n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp26 : (QueryStepsOK queries ([periods]) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp27 : (AnswersOK queries ([periods]) ([]) (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨periods,[periods],[],cells1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.full out nout answers)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
|--
  EX arr_2 : (List Int), EX states_2 : (List (List Int)), EX answers_2 : (List Int), EX cells_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ ((0 : Int) <= nout) ” &&
  “ (nout <= (i + 1)) ” &&
  “ (nout = (AskCount (queries) ((i + 1)))) ” &&
  “ (((@Zlength (List Int)) (states_2)) = ((i + 1) + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states_2) ((@List.nil Int))) = periods) ” &&
  “ (arr_2 = ((@Znth (List Int)) ((i + 1)) (states_2) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr_2)) = n) ” &&
  “ (PeriodsOK arr_2) ” &&
  “ (((@Zlength Int) (answers_2)) = nout) ” &&
  “ (CellsShaped cells_2) ” &&
  “ (TreeOK cells_2 arr_2 1 1 n) ” &&
  “ (QueryStepsOK queries states_2 (i + 1)) ” &&
  “ (AnswersOK queries states_2 answers_2 (i + 1)) ”
  &&  (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out nout answers_2)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr_2)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (cells1 : (List (List (Option Int)))) ,
forall (PreH1 : (CellsShaped cells1)) (PreH2 : (TreeOK cells1 ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n)) (PreH3 : (CellsAgreeOutside 1 1 n cells cells1)) (PreH4 : ((Znth i kinds (0 : Int)) = 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  TT && emp 
|--
  “ (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (((@Znth (List Int)) (i) (states) ((@List.nil Int))))) = ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (kinds))) ” &&
  “ ((AskCount (queries) (i)) <= (i + 1)) ” &&
  “ ((AskCount (queries) (i)) = (AskCount (queries) ((i + 1)))) ” &&
  “ (((@Zlength (List Int)) (states)) = ((i + 1) + 1)) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))) = ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ” &&
  “ (PeriodsOK ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int)))) ” &&
  “ (TreeOK cells1 ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))) 1 1 ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ” &&
  “ (QueryStepsOK queries states (i + 1)) ” &&
  “ (AnswersOK queries states answers (i + 1)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro periods kinds xs ys queries n a q type qx qy out arr states answers cells i nout cells1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  intro heap hh
  have hcase:=H18 i (by omega)
  have hqi:=H17 i (by omega)
  have hroot:=node_fits_root n (by omega)
  have hroot':NodeFits 1 1 (Zlength periods):=by convert hroot using 1 <;> omega
  have hx:1≤Znth i xs 0 ∧ Znth i xs 0≤n:=by omega
  have hy:2≤Znth i ys 0 ∧ Znth i ys 0≤6:=by omega
  have hnewp:=periods_replace arr (Znth i xs 0-1) (Znth i ys 0) (by assumption) hy
  have hnewlen:=Zlength_replace_Znth arr (Znth i xs 0-1) (Znth i ys 0)
  have hq:Znth i queries ((0,0),0)=((67,Znth i xs 0),Znth i ys 0):=by rw[hqi];congr 2 <;> assumption
  have hlen:Zlength states=i+1:=by assumption
  have hfirst:Znth 0 (states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr]) []=periods:=by rw[app_Znth1 [] states _ 0 (by omega)];assumption
  have hlast:Znth (i+1) (states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr]) []=replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr:=by
    rw[app_Znth2 [] states _ (i+1) (by omega),hlen,Int.sub_self]
    rfl
  have hprev:Znth i (states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr]) []=arr:=by rw[app_Znth1 [] states _ i (by omega)];symm;assumption
  have hnext:QueryStep queries (states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr]) i:=by
    simp only[QueryStep,hq,hlast,hprev,and_true,true_and,true_or,or_true]
  have hsteps:=query_steps_next queries states (replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr) i (by omega) hlen (by assumption) hnext
  have hcount:=ask_count_step queries i (by omega)
  have htag:(Znth i queries ((0,0),0)).1.1=67:=by rw[hq]
  rw[if_neg (show (Znth i queries ((0,0),0)).1.1≠65 from by rw[htag];omega),Int.add_zero] at hcount
  have hstatelen:Zlength (states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr])=i+1+1:=by rw[Zlength_app];change Zlength states+1=i+1+1;omega
  have hans:=answers_change queries states answers (replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr) i (Znth i xs 0) (Znth i ys 0) (by omega) hlen hq (by assumption)
  have hsp:
    (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells1)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.full out nout answers)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out nout (answers))
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) (replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells1)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (q <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (((@Zlength Int) (periods)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (((@Zlength Int) (kinds)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (((@Zlength Int) (xs)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((@Zlength Int) (ys)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (((@Zlength ((Int × Int) × Int)) (queries)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : ((i + 1) <= q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : ((0 : Int) <= nout) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : (nout <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : (nout = (AskCount (queries) ((i + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp18 : (((@Zlength (List Int)) ((states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr]))) = ((i + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp19 : (((@Znth (List Int)) ((0 : Int)) ((states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr])) ((@List.nil Int))) = periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp20 : ((replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr) = ((@Znth (List Int)) ((i + 1)) ((states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr])) ((@List.nil Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp21 : (((@Zlength Int) ((replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp22 : (PeriodsOK (replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp23 : (((@Zlength Int) ((answers))) = nout) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp24 : (CellsShaped (cells1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp25 : (TreeOK (cells1) (replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr) 1 1 n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp26 : (QueryStepsOK queries (states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr]) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp27 : (AnswersOK queries (states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr]) (answers) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr,states++[replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr],answers,cells1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  (naive_C_Rules.IntArray.full out (nout + 1) (answers ++ (retval :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out (nout + 1) q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
|--
  EX arr_2 : (List Int), EX states_2 : (List (List Int)), EX answers_2 : (List Int), EX cells_2 : (List (List (Option Int))),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 100000) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (((@Zlength Int) (kinds)) = q) ” &&
  “ (((@Zlength Int) (xs)) = q) ” &&
  “ (((@Zlength Int) (ys)) = q) ” &&
  “ (((@Zlength ((Int × Int) × Int)) (queries)) = q) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) ” &&
  “ (PeriodsOK periods) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ ((0 : Int) <= (nout + 1)) ” &&
  “ ((nout + 1) <= (i + 1)) ” &&
  “ ((nout + 1) = (AskCount (queries) ((i + 1)))) ” &&
  “ (((@Zlength (List Int)) (states_2)) = ((i + 1) + 1)) ” &&
  “ (((@Znth (List Int)) ((0 : Int)) (states_2) ((@List.nil Int))) = periods) ” &&
  “ (arr_2 = ((@Znth (List Int)) ((i + 1)) (states_2) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) (arr_2)) = n) ” &&
  “ (PeriodsOK arr_2) ” &&
  “ (((@Zlength Int) (answers_2)) = (nout + 1)) ” &&
  “ (CellsShaped cells_2) ” &&
  “ (TreeOK cells_2 arr_2 1 1 n) ” &&
  “ (QueryStepsOK queries states_2 (i + 1)) ” &&
  “ (AnswersOK queries states_2 answers_2 (i + 1)) ”
  &&  (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out (nout + 1) answers_2)
  ** (naive_C_Rules.IntArray.undef_seg out (nout + 1) q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr_2)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) (retval : Int) ,
forall (PreH1 : (retval = (cross ((QuerySlice (arr) (1) (n) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= ((0 : Int) + (2 * ((n - 1) + 1))))) (PreH4 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH5 : (i < q)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 100000)) (PreH10 : (((@Zlength Int) (periods)) = n)) (PreH11 : (((@Zlength Int) (kinds)) = q)) (PreH12 : (((@Zlength Int) (xs)) = q)) (PreH13 : (((@Zlength Int) (ys)) = q)) (PreH14 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH16 : (PeriodsOK periods)) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= q)) (PreH21 : ((0 : Int) <= nout)) (PreH22 : (nout <= i)) (PreH23 : (nout = (AskCount (queries) (i)))) (PreH24 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH25 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH26 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH27 : (((@Zlength Int) (arr)) = n)) (PreH28 : (PeriodsOK arr)) (PreH29 : (((@Zlength Int) (answers)) = nout)) (PreH30 : (CellsShaped cells)) (PreH31 : (TreeOK cells arr 1 1 n)) (PreH32 : (QueryStepsOK queries states i)) (PreH33 : (AnswersOK queries states answers i)) ,
  TT && emp 
|--
  “ (((@Znth (List Int)) (i) (states) ((@List.nil Int))) = ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int)))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (kinds))) ” &&
  “ ((0 : Int) <= ((AskCount (queries) (i)) + 1)) ” &&
  “ (((AskCount (queries) (i)) + 1) <= (i + 1)) ” &&
  “ (((AskCount (queries) (i)) + 1) = (AskCount (queries) ((i + 1)))) ” &&
  “ (((@Zlength (List Int)) (states)) = ((i + 1) + 1)) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))))) = ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ” &&
  “ (PeriodsOK ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((answers ++ ((cross ((QuerySlice (((@Znth (List Int)) (i) (states) ((@List.nil Int)))) (1) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))) :: (@List.nil Int))))) = ((AskCount (queries) (i)) + 1)) ” &&
  “ (TreeOK cells ((@Znth (List Int)) ((i + 1)) (states) ((@List.nil Int))) 1 1 ((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ” &&
  “ (QueryStepsOK queries states (i + 1)) ” &&
  “ (AnswersOK queries states (answers ++ ((cross ((QuerySlice (((@Znth (List Int)) (i) (states) ((@List.nil Int)))) (1) (((@Zlength Int) (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int)))))) ((Znth i xs (0 : Int))) (((Znth i ys (0 : Int)) - 1)))) ((0 : Int))) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)


theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro periods kinds xs ys queries n a q type qx qy out arr states answers cells i nout retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  intro heap hh
  have hcase:=H18 i (by omega)
  have hqi:=H17 i (by omega)
  have hroot:=node_fits_root n (by omega)
  have hroot':NodeFits 1 1 (Zlength periods):=by convert hroot using 1 <;> omega
  have hx:1≤Znth i xs 0 ∧ Znth i xs 0<Znth i ys 0 ∧ Znth i ys 0≤n+1:=by omega
  have hk:Znth i kinds 0=65:=by omega
  have hq:Znth i queries ((0,0),0)=((65,Znth i xs 0),Znth i ys 0):=by rw[hqi,hk]
  have hlen:Zlength states=i+1:=by assumption
  have hfirst:Znth 0 (states++[arr]) []=periods:=by rw[app_Znth1 [] states _ 0 (by omega)];assumption
  have hlast:Znth (i+1) (states++[arr]) []=arr:=by
    rw[app_Znth2 [] states _ (i+1) (by omega),hlen,Int.sub_self]
    rfl
  have hprev:Znth i (states++[arr]) []=arr:=by rw[app_Znth1 [] states _ i (by omega)];symm;assumption
  have hnext:QueryStep queries (states++[arr]) i:=by
    simp only[QueryStep,hq,hlast,hprev,and_true,true_and,true_or,or_true]
  have hsteps:=query_steps_next queries states (arr) i (by omega) hlen (by assumption) hnext
  have hcount:=ask_count_step queries i (by omega)
  have htag:(Znth i queries ((0,0),0)).1.1=65:=by rw[hq]
  rw[if_pos htag] at hcount
  have hstatelen:Zlength (states++[arr])=i+1+1:=by rw[Zlength_app];change Zlength states+1=i+1+1;omega
  have hslice:QuerySlice arr 1 n (Znth i xs 0) (Znth i ys 0-1)=NodeSlice arr (Znth i xs 0) (Znth i ys 0-1):=by
    unfold QuerySlice
    rw[max_eq_right (by omega),min_eq_right (by omega)]
  have hride:RideTime (Znth i states []) (Znth i xs 0) (Znth i ys 0) retval:=by
    rw[←H26,H1,hslice]
    exact ride_time_cross arr (Znth i xs 0) (Znth i ys 0) (by omega)
  have hans:=answers_ask queries states answers arr i (Znth i xs 0) (Znth i ys 0) retval (by omega) hlen (by omega) hq (by assumption) hride
  have hanslen:Zlength (answers++[retval])=nout+1:=by rw[Zlength_app];change Zlength answers+1=nout+1;omega
  have hsp:
    (naive_C_Rules.IntArray.full out (nout + 1) (answers ++ (retval :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg out (nout + 1) q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out (nout + 1) (answers++[retval]))
  ** (naive_C_Rules.IntArray.undef_seg out (nout + 1) q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) (arr))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells)) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (q <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (((@Zlength Int) (periods)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (((@Zlength Int) (kinds)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (((@Zlength Int) (xs)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((@Zlength Int) (ys)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (((@Zlength ((Int × Int) × Int)) (queries)) = q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int)))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : ((i + 1) <= q) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : ((0 : Int) <= (nout + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : ((nout + 1) <= (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : ((nout + 1) = (AskCount (queries) ((i + 1)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp18 : (((@Zlength (List Int)) ((states++[arr]))) = ((i + 1) + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp19 : (((@Znth (List Int)) ((0 : Int)) ((states++[arr])) ((@List.nil Int))) = periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp20 : ((arr) = ((@Znth (List Int)) ((i + 1)) ((states++[arr])) ((@List.nil Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp21 : (((@Zlength Int) ((arr))) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp22 : (PeriodsOK (arr)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp23 : (((@Zlength Int) ((answers++[retval]))) = (nout + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp24 : (CellsShaped (cells)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp25 : (TreeOK (cells) (arr) 1 1 n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp26 : (QueryStepsOK queries (states++[arr]) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp27 : (AnswersOK queries (states++[arr]) (answers++[retval]) (i + 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨arr,states++[arr],answers++[retval],cells,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hp24,hp25,hp26,hp27,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= q)) (PreH17 : ((0 : Int) <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH21 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH22 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH23 : (((@Zlength Int) (arr)) = n)) (PreH24 : (PeriodsOK arr)) (PreH25 : (((@Zlength Int) (answers)) = nout)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr 1 1 n)) (PreH28 : (QueryStepsOK queries states i)) (PreH29 : (AnswersOK queries states answers i)) ,
  (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out nout answers)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX answers_2 : (List Int), EX cells_2 : (List (List (Option Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib.Spec  periods queries answers_2) ” &&
  “ (nout = ((@Zlength Int) (answers_2))) ” &&
  “ (((@Zlength (List (Option Int))) (cells_2)) = 400020) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < 400020)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i_2) (cells_2) ((@List.nil (Option Int)))))) = 60)) ”
  &&  (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out nout answers_2)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray.seg_shape ( &( "a_" ) ) 1 (n + 1))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2)
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (q : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= q)) (PreH5 : (q <= 100000)) (PreH6 : (((@Zlength Int) (periods)) = n)) (PreH7 : (((@Zlength Int) (kinds)) = q)) (PreH8 : (((@Zlength Int) (xs)) = q)) (PreH9 : (((@Zlength Int) (ys)) = q)) (PreH10 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH12 : (PeriodsOK periods)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= q)) (PreH17 : ((0 : Int) <= nout)) (PreH18 : (nout <= i)) (PreH19 : (nout = (AskCount (queries) (i)))) (PreH20 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH21 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH22 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH23 : (((@Zlength Int) (arr)) = n)) (PreH24 : (PeriodsOK arr)) (PreH25 : (((@Zlength Int) (answers)) = nout)) (PreH26 : (CellsShaped cells)) (PreH27 : (TreeOK cells arr 1 1 n)) (PreH28 : (QueryStepsOK queries states i)) (PreH29 : (AnswersOK queries states answers i)) ,
  (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  EX cells_2 : (List (List (Option Int))),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib.Spec  periods queries answers) ” &&
  “ (nout = ((@Zlength Int) (answers))) ” &&
  “ (((@Zlength (List (Option Int))) (cells_2)) = 400020) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < 400020)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i_2) (cells_2) ((@List.nil (Option Int)))))) = 60)) ”
  &&  (naive_C_Rules.IntArray.seg_shape ( &( "a_" ) ) 1 (n + 1))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells_2)
)


theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro periods kinds xs ys queries n a q type qx qy out arr states answers cells i nout H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  intro heap hh
  have hi:i=Zlength queries:=by omega
  have hspec:Spec periods queries answers:=by
    refine ⟨states,?_,H21,?_,?_,?_⟩
    · omega
    · rw[←hi];omega
    · rw[←hi];exact H28
    · rw[←hi];exact H29
  have hrows:=H26.1
  have hcols:=H26.2
  have hsp:
    (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out nout answers)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
    |-- (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full out nout (answers))
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray.seg_shape ( &( "a_" ) ) 1 (n + 1))
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (cells)) := by
    sep_apply naive_C_Rules.IntArray.seg_to_seg_shape (&("a_")) 1 (n+1) arr
    cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib.Spec  periods queries (answers)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (nout = ((@Zlength Int) ((answers)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (((@Zlength (List (Option Int))) ((cells))) = 400020) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < 400020)) -> (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i_2) ((cells)) ((@List.nil (Option Int)))))) = 60)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨answers,cells,hp0,hp1,hp2,hp3,hsp heap hh⟩

private noncomputable def canonical_solver_partial_solve_wit_4_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= q)) (PreH4 : (q <= 100000)) (PreH5 : (((@Zlength Int) (periods)) = n)) (PreH6 : (((@Zlength Int) (kinds)) = q)) (PreH7 : (((@Zlength Int) (xs)) = q)) (PreH8 : (((@Zlength Int) (ys)) = q)) (PreH9 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH11 : (PeriodsOK periods)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH14 : (CellsShaped cells0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (NodeFits 1 1 n) ”
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (cells0 : (List (List (Option Int)))) ,
forall (PreH1 : (q <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= q)) (PreH8 : (q <= 100000)) (PreH9 : (((@Zlength Int) (periods)) = n)) (PreH10 : (((@Zlength Int) (kinds)) = q)) (PreH11 : (((@Zlength Int) (xs)) = q)) (PreH12 : (((@Zlength Int) (ys)) = q)) (PreH13 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH15 : (PeriodsOK periods)) (PreH16 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH17 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH18 : (CellsShaped cells0)) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) periods)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.undef_full out q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
|--
  “ (NodeFits 1 1 n) ”
)


theorem proof_of_solver_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_partial_solve_wit_4_pure := by
  change canonical_solver_partial_solve_wit_4_pure
  unfold canonical_solver_partial_solve_wit_4_pure
  left
  intro periods kinds xs ys queries n a q type qx qy out cells0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro heap hh
  have hroot:=node_fits_root n (by omega)
  have hroot':NodeFits 1 1 (Zlength periods):=by convert hroot using 1 <;> omega
  have hp0 : (n <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n = ((@Zlength Int) (periods))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (PeriodsOK periods) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (CellsShaped cells0) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : (NodeFits 1 1 n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact hp6

private noncomputable def canonical_solver_partial_solve_wit_10_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) = 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.full out nout answers)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (TreeStaleAt cells ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 ((@Zlength Int) (periods)) (Znth i xs (0 : Int))) ” &&
  “ (PeriodsOK ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))) ” &&
  “ ((Znth i xs (0 : Int)) <= ((@Zlength Int) (periods))) ” &&
  “ (((@Zlength Int) (periods)) = ((@Zlength Int) (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))))) ” &&
  “ (NodeFits 1 1 ((@Zlength Int) (periods))) ”
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds (0 : Int)) = 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Int) (periods)) = n)) (PreH16 : (((@Zlength Int) (kinds)) = q)) (PreH17 : (((@Zlength Int) (xs)) = q)) (PreH18 : (((@Zlength Int) (ys)) = q)) (PreH19 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH21 : (PeriodsOK periods)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= q)) (PreH26 : ((0 : Int) <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH30 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH31 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH32 : (((@Zlength Int) (arr)) = n)) (PreH33 : (PeriodsOK arr)) (PreH34 : (((@Zlength Int) (answers)) = nout)) (PreH35 : (CellsShaped cells)) (PreH36 : (TreeOK cells arr 1 1 n)) (PreH37 : (QueryStepsOK queries states i)) (PreH38 : (AnswersOK queries states answers i)) ,
  (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)))
  ** (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.full out nout answers)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits 1 1 n) ” &&
  “ (n = ((@Zlength Int) (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))))) ” &&
  “ (PeriodsOK ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))) ” &&
  “ (TreeStaleAt cells ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n (Znth i xs (0 : Int))) ”
)


theorem proof_of_solver_partial_solve_wit_10_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_partial_solve_wit_10_pure := by
  change canonical_solver_partial_solve_wit_10_pure
  unfold canonical_solver_partial_solve_wit_10_pure
  left
  intro periods kinds xs ys queries n a q type qx qy out arr states answers cells i nout H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  intro heap hh
  have hcase:=H15 i (by omega)
  have hqi:=H14 i (by omega)
  have hroot:=node_fits_root n (by omega)
  have hroot':NodeFits 1 1 (Zlength periods):=by convert hroot using 1 <;> omega
  have hx:1≤Znth i xs 0 ∧ Znth i xs 0≤n:=by omega
  have hy:2≤Znth i ys 0 ∧ Znth i ys 0≤6:=by omega
  have hnewp:=periods_replace arr (Znth i xs 0-1) (Znth i ys 0) (by assumption) hy
  have hnewlen:=Zlength_replace_Znth arr (Znth i xs 0-1) (Znth i ys 0)
  have hq:Znth i queries ((0,0),0)=((67,Znth i xs 0),Znth i ys 0):=by rw[hqi];congr 2 <;> assumption
  have hstale:=stale_after_write cells arr 1 1 n (Znth i xs 0) (Znth i ys 0) hx.1 (by assumption)
  have hstale':TreeStaleAt cells (replace_Znth (Znth i xs 0-1) (Znth i ys 0) arr) 1 1 (Zlength periods) (Znth i xs 0):=by convert hstale using 1 <;> omega
  have hp0 : (NodeFits 1 1 n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (n = ((@Zlength Int) (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (1 <= (Znth i xs (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : ((Znth i xs (0 : Int)) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (TreeStaleAt cells ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 n (Znth i xs (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : (TreeStaleAt cells ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr)) 1 1 ((@Zlength Int) (periods)) (Znth i xs (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : (PeriodsOK ((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : ((Znth i xs (0 : Int)) <= ((@Zlength Int) (periods))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (((@Zlength Int) (periods)) = ((@Zlength Int) (((@replace_Znth Int) (((Znth i xs (0 : Int)) - 1)) ((Znth i ys (0 : Int))) (arr))))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (NodeFits 1 1 ((@Zlength Int) (periods))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp9,hp10,hp11,hp12,hp13⟩

private noncomputable def canonical_solver_partial_solve_wit_13_pure : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH2 : (i < q)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 100000)) (PreH7 : (((@Zlength Int) (periods)) = n)) (PreH8 : (((@Zlength Int) (kinds)) = q)) (PreH9 : (((@Zlength Int) (xs)) = q)) (PreH10 : (((@Zlength Int) (ys)) = q)) (PreH11 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH13 : (PeriodsOK periods)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= q)) (PreH18 : ((0 : Int) <= nout)) (PreH19 : (nout <= i)) (PreH20 : (nout = (AskCount (queries) (i)))) (PreH21 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH22 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH23 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH24 : (((@Zlength Int) (arr)) = n)) (PreH25 : (PeriodsOK arr)) (PreH26 : (((@Zlength Int) (answers)) = nout)) (PreH27 : (CellsShaped cells)) (PreH28 : (TreeOK cells arr 1 1 n)) (PreH29 : (QueryStepsOK queries states i)) (PreH30 : (AnswersOK queries states answers i)) ,
  (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.full out nout answers)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (((0 : Int) + (2 * ((((@Zlength Int) (periods)) - 1) + 1))) <= 400000) ” &&
  “ ((Znth i xs (0 : Int)) <= ((@Zlength Int) (periods))) ” &&
  “ (((Znth i ys (0 : Int)) - 1) <= ((@Zlength Int) (periods))) ” &&
  “ (((@Zlength Int) (periods)) = n) ” &&
  “ (NodeFits 1 1 ((@Zlength Int) (periods))) ”
) ∨
(
forall (periods : (List Int)) (kinds : (List Int)) (xs : (List Int)) (ys : (List Int)) (queries : (List ((Int × Int) × Int))) (n : Int) (a : Int) (q : Int) (type : Int) (qx : Int) (qy : Int) (out : Int) (arr : (List Int)) (states : (List (List Int))) (answers : (List Int)) (cells : (List (List (Option Int)))) (i : Int) (nout : Int) ,
forall (PreH1 : (nout <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (q <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nout >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (q >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : ((Znth i kinds (0 : Int)) ≠ 67)) (PreH10 : (i < q)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100000)) (PreH13 : (1 <= q)) (PreH14 : (q <= 100000)) (PreH15 : (((@Zlength Int) (periods)) = n)) (PreH16 : (((@Zlength Int) (kinds)) = q)) (PreH17 : (((@Zlength Int) (xs)) = q)) (PreH18 : (((@Zlength Int) (ys)) = q)) (PreH19 : (((@Zlength ((Int × Int) × Int)) (queries)) = q)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((2 <= (Znth j periods (0 : Int))) ∧ ((Znth j periods (0 : Int)) <= 6)))) (PreH21 : (PeriodsOK periods)) (PreH22 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> (((@Znth ((Int × Int) × Int)) (j) (queries) (((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((0 : Int)) ((0 : Int)))) ((0 : Int))))) = ((@Prod.mk (Int × Int) Int) (((@Prod.mk Int Int) ((Znth j kinds (0 : Int))) ((Znth j xs (0 : Int))))) ((Znth j ys (0 : Int))))))) (PreH23 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < q)) -> ((((((Znth j kinds (0 : Int)) = 65) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) < (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= (n + 1))) ∨ ((((((Znth j kinds (0 : Int)) = 67) ∧ (1 <= (Znth j xs (0 : Int)))) ∧ ((Znth j xs (0 : Int)) <= n)) ∧ (2 <= (Znth j ys (0 : Int)))) ∧ ((Znth j ys (0 : Int)) <= 6))))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= q)) (PreH26 : ((0 : Int) <= nout)) (PreH27 : (nout <= i)) (PreH28 : (nout = (AskCount (queries) (i)))) (PreH29 : (((@Zlength (List Int)) (states)) = (i + 1))) (PreH30 : (((@Znth (List Int)) ((0 : Int)) (states) ((@List.nil Int))) = periods)) (PreH31 : (arr = ((@Znth (List Int)) (i) (states) ((@List.nil Int))))) (PreH32 : (((@Zlength Int) (arr)) = n)) (PreH33 : (PeriodsOK arr)) (PreH34 : (((@Zlength Int) (answers)) = nout)) (PreH35 : (CellsShaped cells)) (PreH36 : (TreeOK cells arr 1 1 n)) (PreH37 : (QueryStepsOK queries states i)) (PreH38 : (AnswersOK queries states answers i)) ,
  (naive_C_Rules.IntArray.full qy q ys)
  ** (naive_C_Rules.IntArray.full qx q xs)
  ** (naive_C_Rules.CharArray.full type q kinds)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "type" ) )) # Ptr |-> (type))
  ** ((( &( "qx" ) )) # Ptr |-> (qx))
  ** ((( &( "qy" ) )) # Ptr |-> (qy))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "nout" ) )) # Int |-> (nout))
  ** (naive_C_Rules.IntArray.seg a 1 (n + 1) periods)
  ** (naive_C_Rules.IntArray.full out nout answers)
  ** (naive_C_Rules.IntArray.undef_seg out nout q)
  ** (naive_C_Rules.IntArray.seg ( &( "a_" ) ) 1 (n + 1) arr)
  ** (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells)
|--
  “ (NodeFits 1 1 n) ”
)


theorem proof_of_solver_partial_solve_wit_13_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_partial_solve_wit_13_pure := by
  change canonical_solver_partial_solve_wit_13_pure
  unfold canonical_solver_partial_solve_wit_13_pure
  left
  intro periods kinds xs ys queries n a q type qx qy out arr states answers cells i nout H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  intro heap hh
  have hcase:=H15 i (by omega)
  have hqi:=H14 i (by omega)
  have hroot:=node_fits_root n (by omega)
  have hroot':NodeFits 1 1 (Zlength periods):=by convert hroot using 1 <;> omega
  have hx:1≤Znth i xs 0 ∧ Znth i xs 0<Znth i ys 0 ∧ Znth i ys 0≤n+1:=by omega
  have hk:Znth i kinds 0=65:=by omega
  have hq:Znth i queries ((0,0),0)=((65,Znth i xs 0),Znth i ys 0):=by rw[hqi,hk]
  have hp0 : (NodeFits 1 1 n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp1 : (n <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp2 : (n = ((@Zlength Int) (arr))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp4 : (n <= 100000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp5 : (1 <= (Znth i xs (0 : Int))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp6 : ((Znth i xs (0 : Int)) <= ((Znth i ys (0 : Int)) - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp7 : (((Znth i ys (0 : Int)) - 1) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp8 : (1 <= ((Znth i ys (0 : Int)) - 1)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp9 : ((Znth i xs (0 : Int)) <= n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp10 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp11 : (((0 : Int) + (2 * ((n - 1) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp12 : (PeriodsOK arr) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp13 : (CellsShaped cells) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp14 : (TreeOK cells arr 1 1 n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp15 : (((0 : Int) + (2 * ((((@Zlength Int) (periods)) - 1) + 1))) <= 400000) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp16 : ((Znth i xs (0 : Int)) <= ((@Zlength Int) (periods))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp17 : (((Znth i ys (0 : Int)) - 1) <= ((@Zlength Int) (periods))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp18 : (((@Zlength Int) (periods)) = n) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  have hp19 : (NodeFits 1 1 ((@Zlength Int) (periods))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨hp15,hp16,hp17,hp18,hp19⟩

private noncomputable def canonical_solver_which_implies_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
  (naive_C_Rules.IntArray2.undef_full ( &( "seg" ) ) 400020 60)
|--
  EX cells0 : (List (List (Option Int))),
  “ (CellsShaped cells0) ”
  &&  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
) ∨
(
  (naive_C_Rules.IntArray2.undef_full ( &( "seg" ) ) 400020 60)
|--
  EX cells0 : (List (List (Option Int))),
  “ (CellsShaped cells0) ”
  &&  (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 cells0)
)

theorem proof_of_solver_which_implies_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.solver_which_implies_wit_1 := by
  change canonical_solver_which_implies_wit_1
  unfold canonical_solver_which_implies_wit_1
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  intro heap hh
  have hshape:=initial_cells_shaped
  have hsp:
    (naive_C_Rules.IntArray2.undef_full ( &( "seg" ) ) 400020 60)
    |-- (naive_C_Rules.IntArray2.mixed_full ( &( "seg" ) ) 400020 60 (List.replicate 400020 (List.replicate 60 (none:Option Int)))) := by
    exact naive_C_Rules.IntArray2.undef_full_to_mixed_full _ _ _
  have hp0 : (CellsShaped (List.replicate 400020 (List.replicate 60 (none:Option Int)))) := by
    first | assumption | rfl | omega | (solve | simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hvalL];omega) | (solve | rw[hvalR];simp only[INT_MAX,INT_MIN];omega) | (solve | rw[hval];simp only[INT_MAX,INT_MIN];omega) | (solve | exact ⟨_,hcell⟩) | (solve | exact ⟨_,hcellL⟩) | (solve | exact ⟨_,hcellR⟩) | (solve | rw[hmidQ];first | assumption | exact hchild.1 | exact hchild.2) | (solve | rw[←hm];assumption) | (solve | rw[hmidQ,←hm];assumption) | (solve | exact hlast.symm) | (solve | rw[hcount];omega) | (solve | simp only[Zlength_nil,Zlength_cons,Znth,Int.toNat_zero,List.getD_cons_zero])
  exact ⟨List.replicate 400020 (List.replicate 60 (none:Option Int)),hp0,hsp heap hh⟩

theorem proof_of_update_safety_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_goal.update_safety_wit_16 := by
  intro cells arr n v lo hi pos PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  have hlo := node_fits_bounds v lo hi PreH3
  have hmid := mid_quot_div lo hi (by omega)
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_proof_manual
