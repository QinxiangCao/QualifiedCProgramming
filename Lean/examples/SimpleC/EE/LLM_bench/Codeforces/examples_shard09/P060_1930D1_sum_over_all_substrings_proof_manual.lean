import AUXLib.MonotonicList
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
(
forall (bits : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i bits (0 : Int)) = 48) ∨ ((Znth i bits (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (bits)))) ,
  (naive_C_Rules.CharArray.full s n bits)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((0 : Int) * n) * n)) ” &&
  “ (CompletedRows bits (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i bits (0 : Int)) = 48) ∨ ((Znth i bits (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (bits)))) ,
  TT && emp 
|--
  “ (CompletedRows bits (0 : Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  left
  intro bits s n H1 H2 H3 H4
  intro heap hh
  have hrows:=rows_empty bits
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
    |-- (naive_C_Rules.CharArray.full s n bits) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (n = ((@Zlength Int) (bits))) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : ((0 : Int) <= (((0 : Int) * n) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (CompletedRows bits (0 : Int) (0 : Int)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
(
forall (bits : (List Int)) (s : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  (naive_C_Rules.CharArray.full s n bits)
|--
  EX base : Int, EX row_total : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((i - 1) <= (i - 1)) ” &&
  “ ((i - 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((i - i) * n)) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i i row_total) ” &&
  “ (PrefixCoverSummary bits i i (i - 1) (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  TT && emp 
|--
  EX base : Int, EX row_total : Int,
  “ (i <= i) ” &&
  “ ((i - 1) <= (i - 1)) ” &&
  “ ((i - 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * ((@Zlength Int) (bits))) * ((@Zlength Int) (bits)))) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((i - i) * ((@Zlength Int) (bits)))) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i i row_total) ” &&
  “ (PrefixCoverSummary bits i i (i - 1) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  left
  intro bits s n i total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro heap hh
  have hrow:=row_empty bits i
  have hsummary:=summary_empty bits i (by omega)
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
    |-- (naive_C_Rules.CharArray.full s n bits) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (n = ((@Zlength Int) (bits))) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (i < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (i <= i) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (i <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : ((i - 1) <= (i - 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : ((i - 1) <= (i + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : ((0 : Int) <= (i - i)) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : ((0 : Int) <= (total)) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : ((total) <= ((i * n) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : ((0 : Int) <= (0)) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : ((0) <= ((i - i) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : (total = ((total) + (0))) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (CompletedRows bits i (total)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (CurrentRow bits i i (0)) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (PrefixCoverSummary bits i i (i - 1) (0 : Int)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨total,0,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3_1 : Prop :=
(
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k > cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (naive_C_Rules.CharArray.full s n bits)
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1)) ” &&
  “ (k > cover) ” &&
  “ ((Znth k bits (0 : Int)) = 49) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= k) ” &&
  “ (k <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= (k + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (k - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((k - i) * n)) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i k row_total) ” &&
  “ (PrefixCoverSummary bits i k cover cnt) ”
  &&  (naive_C_Rules.CharArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k > cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_entail_wit_3_1 := by
  change canonical_solver_entail_wit_3_1
  unfold canonical_solver_entail_wit_3_1
  left
  intro bits s n base row_total i k cover cnt total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hbits:Forall (fun c=>c=48 ∨ c=49) bits:=(Forall_Znth _ 0 bits).mpr (by intro j hj;exact H7 j (by omega))
  have hsummary:=summary_new_one bits i k cover cnt (by omega) hbits H23 (by omega) H2 (by omega)
  have hvalue:=summary_value bits i (k+1) (k+2) (cnt+1) hsummary (by omega)
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
    |-- (naive_C_Rules.CharArray.full s n bits) := by
    cancel
  have hp0 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (k > cover) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((Znth k bits (0 : Int)) = 49) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (k < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (n <= 100) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (n = ((@Zlength Int) (bits))) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (i < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (i <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : (k <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : ((i - 1) <= cover) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (cover <= (k + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : ((0 : Int) <= cnt) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (cnt <= (k - i)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((0 : Int) <= base) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (base <= ((i * n) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : ((0 : Int) <= row_total) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (row_total <= ((k - i) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (total = (base + row_total)) := by
    first | assumption | rfl | omega | nlinarith
  have hp21 : (CompletedRows bits i base) := by
    first | assumption | rfl | omega | nlinarith
  have hp22 : (CurrentRow bits i k row_total) := by
    first | assumption | rfl | omega | nlinarith
  have hp23 : (PrefixCoverSummary bits i k cover cnt) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3_2 : Prop :=
(
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (n = ((@Zlength Int) (bits)))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i <= k)) (PreH10 : (k <= n)) (PreH11 : ((i - 1) <= cover)) (PreH12 : (cover <= (k + 1))) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= (k - i))) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= ((i * n) * n))) (PreH17 : ((0 : Int) <= row_total)) (PreH18 : (row_total <= ((k - i) * n))) (PreH19 : (total = (base + row_total))) (PreH20 : (CompletedRows bits i base)) (PreH21 : (CurrentRow bits i k row_total)) (PreH22 : (PrefixCoverSummary bits i k cover cnt)) ,
  (naive_C_Rules.CharArray.full s n bits)
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) ” &&
  “ ((Znth k bits (0 : Int)) ≠ 49) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= k) ” &&
  “ (k <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= (k + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (k - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((k - i) * n)) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i k row_total) ” &&
  “ (PrefixCoverSummary bits i k cover cnt) ”
  &&  ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** (naive_C_Rules.CharArray.full s n bits)
  ** ((( &( "cover" ) )) # Int |-> (cover))
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (n = ((@Zlength Int) (bits)))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i <= k)) (PreH10 : (k <= n)) (PreH11 : ((i - 1) <= cover)) (PreH12 : (cover <= (k + 1))) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= (k - i))) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= ((i * n) * n))) (PreH17 : ((0 : Int) <= row_total)) (PreH18 : (row_total <= ((k - i) * n))) (PreH19 : (total = (base + row_total))) (PreH20 : (CompletedRows bits i base)) (PreH21 : (CurrentRow bits i k row_total)) (PreH22 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_entail_wit_3_2 := by
  change canonical_solver_entail_wit_3_2
  unfold canonical_solver_entail_wit_3_2
  left
  intro bits s n base row_total i k cover cnt total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have hbits:Forall (fun c=>c=48 ∨ c=49) bits:=(Forall_Znth _ 0 bits).mpr (by intro j hj;exact H6 j (by omega))
  have hsummary:=summary_no_new bits i k cover cnt (by omega) hbits H22 (by omega) (Or.inl H1)
  have hvalue:=summary_value bits i (k+1) cover cnt hsummary (by omega)
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
    |-- ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** (naive_C_Rules.CharArray.full s n bits)
  ** ((( &( "cover" ) )) # Int |-> (cover)) := by
    cancel
  have hp0 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : ((Znth k bits (0 : Int)) ≠ 49) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (k < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (n <= 100) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (n = ((@Zlength Int) (bits))) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (i < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (i <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (k <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : ((i - 1) <= cover) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : (cover <= (k + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : ((0 : Int) <= cnt) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : (cnt <= (k - i)) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : ((0 : Int) <= base) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : (base <= ((i * n) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : ((0 : Int) <= row_total) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (row_total <= ((k - i) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (total = (base + row_total)) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (CompletedRows bits i base) := by
    first | assumption | rfl | omega | nlinarith
  have hp21 : (CurrentRow bits i k row_total) := by
    first | assumption | rfl | omega | nlinarith
  have hp22 : (PrefixCoverSummary bits i k cover cnt) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3_3 : Prop :=
(
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k <= cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (naive_C_Rules.CharArray.full s n bits)
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) ” &&
  “ (k <= cover) ” &&
  “ ((Znth k bits (0 : Int)) = 49) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= k) ” &&
  “ (k <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= (k + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (k - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((k - i) * n)) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i k row_total) ” &&
  “ (PrefixCoverSummary bits i k cover cnt) ”
  &&  ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** (naive_C_Rules.CharArray.full s n bits)
  ** ((( &( "cover" ) )) # Int |-> (cover))
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k <= cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_entail_wit_3_3 := by
  change canonical_solver_entail_wit_3_3
  unfold canonical_solver_entail_wit_3_3
  left
  intro bits s n base row_total i k cover cnt total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hbits:Forall (fun c=>c=48 ∨ c=49) bits:=(Forall_Znth _ 0 bits).mpr (by intro j hj;exact H7 j (by omega))
  have hsummary:=summary_no_new bits i k cover cnt (by omega) hbits H23 (by omega) (Or.inr (by omega))
  have hvalue:=summary_value bits i (k+1) cover cnt hsummary (by omega)
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
    |-- ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** (naive_C_Rules.CharArray.full s n bits)
  ** ((( &( "cover" ) )) # Int |-> (cover)) := by
    cancel
  have hp0 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (k <= cover) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : ((Znth k bits (0 : Int)) = 49) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : (k < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (n <= 100) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (n = ((@Zlength Int) (bits))) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (i < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : (i <= k) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : (k <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : ((i - 1) <= cover) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : (cover <= (k + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : ((0 : Int) <= cnt) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (cnt <= (k - i)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((0 : Int) <= base) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (base <= ((i * n) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : ((0 : Int) <= row_total) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (row_total <= ((k - i) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp20 : (total = (base + row_total)) := by
    first | assumption | rfl | omega | nlinarith
  have hp21 : (CompletedRows bits i base) := by
    first | assumption | rfl | omega | nlinarith
  have hp22 : (CurrentRow bits i k row_total) := by
    first | assumption | rfl | omega | nlinarith
  have hp23 : (PrefixCoverSummary bits i k cover cnt) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hp20,hp21,hp22,hp23,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_4_1 : Prop :=
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (naive_C_Rules.CharArray.full s n bits)
|--
  EX base_2 : Int, EX row_total_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ ((i - 1) <= (k + 2)) ” &&
  “ ((k + 2) <= ((k + 1) + 1)) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) <= ((k + 1) - i)) ” &&
  “ ((0 : Int) <= base_2) ” &&
  “ (base_2 <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total_2) ” &&
  “ (row_total_2 <= (((k + 1) - i) * n)) ” &&
  “ ((total + (cnt + 1)) = (base_2 + row_total_2)) ” &&
  “ (CompletedRows bits i base_2) ” &&
  “ (CurrentRow bits i (k + 1) row_total_2) ” &&
  “ (PrefixCoverSummary bits i (k + 1) (k + 2) (cnt + 1)) ”
  &&  (naive_C_Rules.CharArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (PrefixCoverSummary bits i (k + 1) (k + 2) (cnt + 1)) ” &&
  “ (CurrentRow bits i (k + 1) (cnt + 1)) ” &&
  “ (CompletedRows bits i (base + row_total)) ” &&
  “ ((cnt + 1) <= (((k + 1) - i) * n)) ” &&
  “ ((base + row_total) <= ((i * n) * n)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_entail_wit_4_1 := by
  change canonical_solver_entail_wit_4_1
  unfold canonical_solver_entail_wit_4_1
  left
  intro bits s n base row_total i k cover cnt total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro heap hh
  have hbits:Forall (fun c=>c=48 ∨ c=49) bits:=(Forall_Znth _ 0 bits).mpr (by intro j hj;exact H8 j (by omega))
  have hsummary:=summary_new_one bits i k cover cnt (by omega) hbits H24 (by omega) H3 (by omega)
  have hrow:=row_extend bits i k row_total (cnt+1) (by omega) H23 H1
  have hrowbound:row_total+(cnt+1)≤(k+1-i)*n:=by nlinarith
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
    |-- (naive_C_Rules.CharArray.full s n bits) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (n = ((@Zlength Int) (bits))) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (i < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (i <= (k + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : ((k + 1) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : ((i - 1) <= (k + 2)) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : ((k + 2) <= ((k + 1) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : ((0 : Int) <= (cnt + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : ((cnt + 1) <= ((k + 1) - i)) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : ((0 : Int) <= (base)) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : ((base) <= ((i * n) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : ((0 : Int) <= ((row_total+(cnt+1)))) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (((row_total+(cnt+1))) <= (((k + 1) - i) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((total + (cnt + 1)) = ((base) + ((row_total+(cnt+1))))) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (CompletedRows bits i (base)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (CurrentRow bits i (k + 1) ((row_total+(cnt+1)))) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (PrefixCoverSummary bits i (k + 1) (k + 2) (cnt + 1)) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨base,(row_total+(cnt+1)),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_4_2 : Prop :=
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (naive_C_Rules.CharArray.full s n bits)
|--
  EX base_2 : Int, EX row_total_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= ((k + 1) + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= ((k + 1) - i)) ” &&
  “ ((0 : Int) <= base_2) ” &&
  “ (base_2 <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total_2) ” &&
  “ (row_total_2 <= (((k + 1) - i) * n)) ” &&
  “ ((total + cnt) = (base_2 + row_total_2)) ” &&
  “ (CompletedRows bits i base_2) ” &&
  “ (CurrentRow bits i (k + 1) row_total_2) ” &&
  “ (PrefixCoverSummary bits i (k + 1) cover cnt) ”
  &&  (naive_C_Rules.CharArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (PrefixCoverSummary bits i (k + 1) cover cnt) ” &&
  “ (CurrentRow bits i (k + 1) cnt) ” &&
  “ (CompletedRows bits i (base + row_total)) ” &&
  “ (cnt <= (((k + 1) - i) * n)) ” &&
  “ ((base + row_total) <= ((i * n) * n)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_entail_wit_4_2 := by
  change canonical_solver_entail_wit_4_2
  unfold canonical_solver_entail_wit_4_2
  left
  intro bits s n base row_total i k cover cnt total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23
  intro heap hh
  have hbits:Forall (fun c=>c=48 ∨ c=49) bits:=(Forall_Znth _ 0 bits).mpr (by intro j hj;exact H7 j (by omega))
  have hsummary:=summary_no_new bits i k cover cnt (by omega) hbits H23 (by omega) (Or.inl H2)
  have hrow:=row_extend bits i k row_total cnt (by omega) H22 H1
  have hrowbound:row_total+cnt≤(k+1-i)*n:=by nlinarith
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
    |-- (naive_C_Rules.CharArray.full s n bits) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (n = ((@Zlength Int) (bits))) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (i < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (i <= (k + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : ((k + 1) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : ((i - 1) <= cover) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (cover <= ((k + 1) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : ((0 : Int) <= cnt) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : (cnt <= ((k + 1) - i)) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : ((0 : Int) <= (base)) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : ((base) <= ((i * n) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : ((0 : Int) <= ((row_total+cnt))) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (((row_total+cnt)) <= (((k + 1) - i) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((total + cnt) = ((base) + ((row_total+cnt)))) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (CompletedRows bits i (base)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (CurrentRow bits i (k + 1) ((row_total+cnt))) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (PrefixCoverSummary bits i (k + 1) cover cnt) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨base,(row_total+cnt),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_4_3 : Prop :=
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (naive_C_Rules.CharArray.full s n bits)
|--
  EX base_2 : Int, EX row_total_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= ((k + 1) + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= ((k + 1) - i)) ” &&
  “ ((0 : Int) <= base_2) ” &&
  “ (base_2 <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total_2) ” &&
  “ (row_total_2 <= (((k + 1) - i) * n)) ” &&
  “ ((total + cnt) = (base_2 + row_total_2)) ” &&
  “ (CompletedRows bits i base_2) ” &&
  “ (CurrentRow bits i (k + 1) row_total_2) ” &&
  “ (PrefixCoverSummary bits i (k + 1) cover cnt) ”
  &&  (naive_C_Rules.CharArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (PrefixCoverSummary bits i (k + 1) cover cnt) ” &&
  “ (CurrentRow bits i (k + 1) cnt) ” &&
  “ (CompletedRows bits i (base + row_total)) ” &&
  “ (cnt <= (((k + 1) - i) * n)) ” &&
  “ ((base + row_total) <= ((i * n) * n)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_4_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_entail_wit_4_3 := by
  change canonical_solver_entail_wit_4_3
  unfold canonical_solver_entail_wit_4_3
  left
  intro bits s n base row_total i k cover cnt total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24
  intro heap hh
  have hbits:Forall (fun c=>c=48 ∨ c=49) bits:=(Forall_Znth _ 0 bits).mpr (by intro j hj;exact H8 j (by omega))
  have hsummary:=summary_no_new bits i k cover cnt (by omega) hbits H24 (by omega) (Or.inr (by omega))
  have hrow:=row_extend bits i k row_total cnt (by omega) H23 H1
  have hrowbound:row_total+cnt≤(k+1-i)*n:=by nlinarith
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
    |-- (naive_C_Rules.CharArray.full s n bits) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (n = ((@Zlength Int) (bits))) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : (i < n) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : (i <= (k + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : ((k + 1) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : ((i - 1) <= cover) := by
    first | assumption | rfl | omega | nlinarith
  have hp9 : (cover <= ((k + 1) + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp10 : ((0 : Int) <= cnt) := by
    first | assumption | rfl | omega | nlinarith
  have hp11 : (cnt <= ((k + 1) - i)) := by
    first | assumption | rfl | omega | nlinarith
  have hp12 : ((0 : Int) <= (base)) := by
    first | assumption | rfl | omega | nlinarith
  have hp13 : ((base) <= ((i * n) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp14 : ((0 : Int) <= ((row_total+cnt))) := by
    first | assumption | rfl | omega | nlinarith
  have hp15 : (((row_total+cnt)) <= (((k + 1) - i) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp16 : ((total + cnt) = ((base) + ((row_total+cnt)))) := by
    first | assumption | rfl | omega | nlinarith
  have hp17 : (CompletedRows bits i (base)) := by
    first | assumption | rfl | omega | nlinarith
  have hp18 : (CurrentRow bits i (k + 1) ((row_total+cnt))) := by
    first | assumption | rfl | omega | nlinarith
  have hp19 : (PrefixCoverSummary bits i (k + 1) cover cnt) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨base,(row_total+cnt),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hp19,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5 : Prop :=
(
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  (naive_C_Rules.CharArray.full s n bits)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (((i + 1) * n) * n)) ” &&
  “ (CompletedRows bits (i + 1) total) ”
  &&  (naive_C_Rules.CharArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (CompletedRows bits (i + 1) (base + row_total)) ” &&
  “ ((base + row_total) <= (((i + 1) * n) * n)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_entail_wit_5 := by
  change canonical_solver_entail_wit_5
  unfold canonical_solver_entail_wit_5
  left
  intro bits s n base row_total i k cover cnt total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have hk:k=Zlength bits:=by omega
  have hrow:CurrentRow bits i (Zlength bits) row_total:=by simpa only[hk] using H20
  have hrows:CompletedRows bits (i+1) total:=by rw[H18];exact rows_extend bits i base row_total (by omega) H19 hrow
  have hproduct:(k-i)*n≤n*n:=mul_le_mul_of_nonneg_right (by omega) (by omega)
  have htotal:total≤(i+1)*n*n:=by nlinarith
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
    |-- (naive_C_Rules.CharArray.full s n bits) := by
    cancel
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp1 : (n <= 100) := by
    first | assumption | rfl | omega | nlinarith
  have hp2 : (n = ((@Zlength Int) (bits))) := by
    first | assumption | rfl | omega | nlinarith
  have hp3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) := by
    first | assumption | rfl | omega | nlinarith
  have hp4 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega | nlinarith
  have hp5 : ((i + 1) <= n) := by
    first | assumption | rfl | omega | nlinarith
  have hp6 : ((0 : Int) <= total) := by
    first | assumption | rfl | omega | nlinarith
  have hp7 : (total <= (((i + 1) * n) * n)) := by
    first | assumption | rfl | omega | nlinarith
  have hp8 : (CompletedRows bits (i + 1) total) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (bits : (List Int)) (s : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  (naive_C_Rules.CharArray.full s n bits)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib.Spec  bits total) ”
  &&  (naive_C_Rules.CharArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib.Spec  bits total) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  left
  intro bits s n i total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro heap hh
  have hi:i=Zlength bits:=by omega
  have hrows:CompletedRows bits (Zlength bits) total:=by simpa only[hi] using H10
  have hfinal:=rows_complete bits total hrows
  have hsp:
    (naive_C_Rules.CharArray.full s n bits)
    |-- (naive_C_Rules.CharArray.full s n bits) := by
    cancel
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib.Spec  bits total) := by
    first | assumption | rfl | omega | nlinarith
  exact ⟨hp0,hsp heap hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_proof_manual
