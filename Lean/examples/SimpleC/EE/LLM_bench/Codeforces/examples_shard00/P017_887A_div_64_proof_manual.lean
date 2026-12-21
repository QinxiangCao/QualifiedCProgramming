import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) ,
  TT && emp 
|--
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((0 : Int)) (text)) (0 : Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro text H1 H2 H3 state hh
  exact ⟨scan_empty text,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((0 : Int) <= zeros) ” &&
  “ (zeros <= (i + 1)) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) 1 zeros) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) 1 zeros) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_goal.solver_entail_wit_2_1 := by
  change canonical_solver_entail_wit_2_1
  unfold canonical_solver_entail_wit_2_1
  right
  intro text i seen_one zeros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have hr:=terminated_read text i ⟨H5,H6⟩ H12
  have hc : Znth i text 0=49 := by omega
  exact ⟨scan_one text i seen_one zeros ⟨H5,hr.1⟩ hc H11,(show i+1≤Zlength text by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= seen_one) ” &&
  “ (seen_one <= 1) ” &&
  “ ((0 : Int) <= (zeros + 1)) ” &&
  “ ((zeros + 1) <= (i + 1)) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) seen_one (zeros + 1)) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) seen_one (zeros + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_goal.solver_entail_wit_2_2 := by
  change canonical_solver_entail_wit_2_2
  unfold canonical_solver_entail_wit_2_2
  right
  intro text i seen_one zeros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have hr:=terminated_read text i ⟨H5,H6⟩ H12
  have hv:=H4 i ⟨H5,hr.1⟩
  have hc : Znth i text 0=48 := by omega
  have he:seen_one=1 := by omega
  subst seen_one
  exact ⟨scan_zero_seen text i zeros ⟨H5,hr.1⟩ hc H11,(show i+1≤Zlength text by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one = (0 : Int))) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 100) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= seen_one) ” &&
  “ (seen_one <= 1) ” &&
  “ ((0 : Int) <= zeros) ” &&
  “ (zeros <= (i + 1)) ” &&
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) seen_one zeros) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH13 : (seen_one = (0 : Int))) ,
  TT && emp 
|--
  “ (PrefixScan ((@sublist Int) ((0 : Int)) ((i + 1)) (text)) (0 : Int) zeros) ” &&
  “ ((i + 1) <= ((@Zlength Int) (text))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_goal.solver_entail_wit_2_3 := by
  change canonical_solver_entail_wit_2_3
  unfold canonical_solver_entail_wit_2_3
  right
  intro text i seen_one zeros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  have hr:=terminated_read text i ⟨H5,H6⟩ H12
  have hv:=H4 i ⟨H5,hr.1⟩
  have hc : Znth i text 0=48 := by omega
  subst seen_one
  exact ⟨scan_zero_unseen text i zeros ⟨H5,hr.1⟩ hc H11,(show i+1≤Zlength text by omega),hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros < 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros < 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro text i seen_one zeros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have he:=terminated_end text i ⟨H5,H6⟩ H4 H12
  rw[he] at H11
  exact ⟨spec_no text seen_one zeros H11 H1 H4,hh.2⟩

private noncomputable def canonical_solver_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (s : Int) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros >= 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text 1) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (text)) + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (i : Int) (seen_one : Int) (zeros : Int) ,
forall (PreH1 : (zeros >= 6)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 100)) (PreH4 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (text)))) -> (((Znth j text (0 : Int)) = 48) ∨ ((Znth j text (0 : Int)) = 49)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= seen_one)) (PreH8 : (seen_one <= 1)) (PreH9 : ((0 : Int) <= zeros)) (PreH10 : (zeros <= i)) (PreH11 : (PrefixScan ((@sublist Int) ((0 : Int)) (i) (text)) seen_one zeros)) (PreH12 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib.Spec  text 1) ”
  &&  emp
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  right
  intro text i seen_one zeros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have he:=terminated_end text i ⟨H5,H6⟩ H4 H12
  rw[he] at H11
  exact ⟨spec_yes text seen_one zeros H11 H1,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_proof_manual
