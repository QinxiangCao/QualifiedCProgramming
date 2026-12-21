import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_entail_wit_1_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (n <= 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1))) ,
  (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ”
  &&  (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (n <= 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1))) ,
  TT && emp 
|--
  “ (Feasible n 1 h) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_1_1 := by
  change canonical_solver_entail_wit_1_1
  unfold canonical_solver_entail_wit_1_1
  left
  intro n d h eu ev H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro heap hh
  have hf:Feasible n d h:=by
    unfold Feasible
    omega
  have hsp:
    (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
    |-- (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1)) := by
    cancel
  have hp0 : (2 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (1 <= h) := by
    first | assumption | rfl | omega
  have hp3 : (h <= d) := by
    first | assumption | rfl | omega
  have hp4 : (d <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp5 : (Feasible n d h) := by
    first | assumption | rfl | omega
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_1_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (d ≠ 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1))) ,
  (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ”
  &&  (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (d ≠ 1)) (PreH2 : (d >= h)) (PreH3 : (d <= (2 * h))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= h)) (PreH7 : (h <= d)) (PreH8 : (d <= (n - 1))) ,
  TT && emp 
|--
  “ (Feasible n d h) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_1_2 := by
  change canonical_solver_entail_wit_1_2
  unfold canonical_solver_entail_wit_1_2
  left
  intro n d h eu ev H1 H2 H3 H4 H5 H6 H7 H8
  intro heap hh
  have hf:Feasible n d h:=by
    unfold Feasible
    omega
  have hsp:
    (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
    |-- (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1)) := by
    cancel
  have hp0 : (2 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (1 <= h) := by
    first | assumption | rfl | omega
  have hp3 : (h <= d) := by
    first | assumption | rfl | omega
  have hp4 : (d <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp5 : (Feasible n d h) := by
    first | assumption | rfl | omega
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
|--
  EX eu_data : (List Int), EX ev_data : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= h) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (2 = ((0 : Int) + 2)) ” &&
  “ (1 = ((0 : Int) + 1)) ” &&
  “ (((@Zlength Int) (eu_data)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (ev_data)) = (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.seg eu (0 : Int) (0 : Int) eu_data)
  ** (naive_C_Rules.IntArray.undef_seg eu (0 : Int) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (0 : Int) ev_data)
  ** (naive_C_Rules.IntArray.undef_seg ev (0 : Int) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= h)) (PreH4 : (h <= d)) (PreH5 : (d <= (n - 1))) (PreH6 : (Feasible n d h)) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (CanonicalEndpoints d h k (Znth k (@List.nil Int) (0 : Int)) (Znth k (@List.nil Int) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  left
  intro n d h eu ev H1 H2 H3 H4 H5 H6
  intro heap hh
  have hi:∀k:Int,0≤k ∧ k<0→CanonicalEndpoints d h k (Znth k ([]:List Int) 0) (Znth k ([]:List Int) 0):=by intro k hk;omega
  have hsp:
    (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
    |-- (naive_C_Rules.IntArray.seg eu (0 : Int) (0 : Int) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg eu (0 : Int) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (0 : Int) (([]:List Int)))
  ** (naive_C_Rules.IntArray.undef_seg ev (0 : Int) (n - 1)) := by
    sep_apply naive_C_Rules.IntArray.undef_full_to_undef_seg eu (n-1)
    sep_apply naive_C_Rules.IntArray.undef_full_to_undef_seg ev (n-1)
    cancel
    have he:emp |-- naive_C_Rules.IntArray.seg eu 0 0 []:=by
      intro state hh
      exact (naive_C_Rules.IntArray.seg_empty eu 0 0).2 state ⟨rfl,hh⟩
    have hv:emp |-- naive_C_Rules.IntArray.seg ev 0 0 []:=by
      intro state hh
      exact (naive_C_Rules.IntArray.seg_empty ev 0 0).2 state ⟨rfl,hh⟩
    exact naive_C_Rules.toContext.derivable1_trans _ _ _
      (naive_C_Rules.toContext.derivable1_sepcon_emp_r emp)
      (naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ he hv)
  have hp0 : (2 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (1 <= h) := by
    first | assumption | rfl | omega
  have hp3 : (h <= d) := by
    first | assumption | rfl | omega
  have hp4 : (d <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp5 : (Feasible n d h) := by
    first | assumption | rfl | omega
  have hp6 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega
  have hp7 : ((0 : Int) <= h) := by
    first | assumption | rfl | omega
  have hp8 : ((0 : Int) = (0 : Int)) := by
    first | assumption | rfl | omega
  have hp9 : (2 = ((0 : Int) + 2)) := by
    first | assumption | rfl | omega
  have hp10 : (1 = ((0 : Int) + 1)) := by
    first | assumption | rfl | omega
  have hp11 : (((@Zlength Int) ((([]:List Int)))) = (0 : Int)) := by
    first | assumption | rfl | omega
  have hp12 : (((@Zlength Int) ((([]:List Int)))) = (0 : Int)) := by
    first | assumption | rfl | omega
  have hp13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (CanonicalEndpoints d h k (Znth k (([]:List Int)) (0 : Int)) (Znth k (([]:List Int)) (0 : Int)))) := by
    first | assumption | rfl | omega
  exact ⟨([]:List Int),([]:List Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= h) ” &&
  “ ((count + 1) = (i + 1)) ” &&
  “ ((next + 1) = ((i + 1) + 2)) ” &&
  “ (next = ((i + 1) + 1)) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < h)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= h)) (PreH10 : (count = i)) (PreH11 : (next = (i + 2))) (PreH12 : (last = (i + 1))) (PreH13 : (((@Zlength Int) (eu_data)) = count)) (PreH14 : (((@Zlength Int) (ev_data)) = count)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (last :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ ((i + 2) :: (@List.nil Int))))) = (i + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ ((i + 1) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_3 := by
  change canonical_solver_entail_wit_3
  unfold canonical_solver_entail_wit_3
  left
  intro n d h eu ev eu_data ev_data i count next last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  intro heap hh
  have hnew:CanonicalEndpoints d h count last next:=by
    unfold CanonicalEndpoints CanonicalParent
    split_ifs <;> omega
  have hi:=endpoints_extend d h count last next eu_data ev_data H13 H14 H15 hnew
  have hu:Zlength (eu_data++[last])=count+1:=by rw[Zlength_app];change Zlength eu_data+1=count+1;omega
  have hv:Zlength (ev_data++[next])=count+1:=by rw[Zlength_app];change Zlength ev_data+1=count+1;omega
  have hsp:
    (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
    |-- (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data++[last]))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data++[next]))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1)) := by
    cancel
  have hp0 : (2 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (1 <= h) := by
    first | assumption | rfl | omega
  have hp3 : (h <= d) := by
    first | assumption | rfl | omega
  have hp4 : (d <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp5 : (Feasible n d h) := by
    first | assumption | rfl | omega
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp7 : ((i + 1) <= h) := by
    first | assumption | rfl | omega
  have hp8 : ((count + 1) = (i + 1)) := by
    first | assumption | rfl | omega
  have hp9 : ((next + 1) = ((i + 1) + 2)) := by
    first | assumption | rfl | omega
  have hp10 : (next = ((i + 1) + 1)) := by
    first | assumption | rfl | omega
  have hp11 : (((@Zlength Int) ((eu_data++[last]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp12 : (((@Zlength Int) ((ev_data++[next]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data++[last]) (0 : Int)) (Znth k (ev_data++[next]) (0 : Int)))) := by
    first | assumption | rfl | omega
  exact ⟨eu_data++[last],ev_data++[next],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (d - h)) ” &&
  “ ((count + 1) = (h + (i + 1))) ” &&
  “ ((next + 1) = ((h + (i + 1)) + 2)) ” &&
  “ ((0 : Int) < (i + 1)) ” &&
  “ (next = ((h + (i + 1)) + 1)) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : ((0 : Int) < i)) (PreH13 : (last = ((h + i) + 1))) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (last :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ (((h + i) + 2) :: (@List.nil Int))))) = ((h + i) + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ (((h + i) + 1) :: (@List.nil Int))))) = ((h + i) + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  left
  intro n d h eu ev eu_data ev_data i count next last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  intro heap hh
  have hnew:CanonicalEndpoints d h count last next:=by
    unfold CanonicalEndpoints CanonicalParent
    split_ifs <;> omega
  have hi:=endpoints_extend d h count last next eu_data ev_data H14 H15 H16 hnew
  have hu:Zlength (eu_data++[last])=count+1:=by rw[Zlength_app];change Zlength eu_data+1=count+1;omega
  have hv:Zlength (ev_data++[next])=count+1:=by rw[Zlength_app];change Zlength ev_data+1=count+1;omega
  have hsp:
    (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
    |-- (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data++[last]))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data++[next]))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1)) := by
    cancel
  have hp0 : (2 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (1 <= h) := by
    first | assumption | rfl | omega
  have hp3 : (h <= d) := by
    first | assumption | rfl | omega
  have hp4 : (d <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp5 : (Feasible n d h) := by
    first | assumption | rfl | omega
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp7 : ((i + 1) <= (d - h)) := by
    first | assumption | rfl | omega
  have hp8 : ((count + 1) = (h + (i + 1))) := by
    first | assumption | rfl | omega
  have hp9 : ((next + 1) = ((h + (i + 1)) + 2)) := by
    first | assumption | rfl | omega
  have hp10 : ((0 : Int) < (i + 1)) := by
    first | assumption | rfl | omega
  have hp11 : (next = ((h + (i + 1)) + 1)) := by
    first | assumption | rfl | omega
  have hp12 : (((@Zlength Int) ((eu_data++[last]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp13 : (((@Zlength Int) ((ev_data++[next]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data++[last]) (0 : Int)) (Znth k (ev_data++[next]) (0 : Int)))) := by
    first | assumption | rfl | omega
  exact ⟨eu_data++[last],ev_data++[next],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (d - h)) ” &&
  “ ((count + 1) = (h + (i + 1))) ” &&
  “ ((next + 1) = ((h + (i + 1)) + 2)) ” &&
  “ ((0 : Int) < (i + 1)) ” &&
  “ (next = ((h + (i + 1)) + 1)) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (i : Int) (count : Int) (next : Int) (last : Int) ,
forall (PreH1 : (i < (d - h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= (d - h))) (PreH10 : (count = (h + i))) (PreH11 : (next = ((h + i) + 2))) (PreH12 : (i = (0 : Int))) (PreH13 : (last = 1)) (PreH14 : (((@Zlength Int) (eu_data)) = count)) (PreH15 : (((@Zlength Int) (ev_data)) = count)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (last :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ (((h + (0 : Int)) + 2) :: (@List.nil Int))))) = ((h + (0 : Int)) + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ (1 :: (@List.nil Int))))) = ((h + (0 : Int)) + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  left
  intro n d h eu ev eu_data ev_data i count next last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  intro heap hh
  have hnew:CanonicalEndpoints d h count last next:=by
    unfold CanonicalEndpoints CanonicalParent
    split_ifs <;> omega
  have hi:=endpoints_extend d h count last next eu_data ev_data H14 H15 H16 hnew
  have hu:Zlength (eu_data++[last])=count+1:=by rw[Zlength_app];change Zlength eu_data+1=count+1;omega
  have hv:Zlength (ev_data++[next])=count+1:=by rw[Zlength_app];change Zlength ev_data+1=count+1;omega
  have hsp:
    (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (last :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
    |-- (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data++[last]))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data++[next]))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1)) := by
    cancel
  have hp0 : (2 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (1 <= h) := by
    first | assumption | rfl | omega
  have hp3 : (h <= d) := by
    first | assumption | rfl | omega
  have hp4 : (d <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp5 : (Feasible n d h) := by
    first | assumption | rfl | omega
  have hp6 : ((0 : Int) <= (i + 1)) := by
    first | assumption | rfl | omega
  have hp7 : ((i + 1) <= (d - h)) := by
    first | assumption | rfl | omega
  have hp8 : ((count + 1) = (h + (i + 1))) := by
    first | assumption | rfl | omega
  have hp9 : ((next + 1) = ((h + (i + 1)) + 2)) := by
    first | assumption | rfl | omega
  have hp10 : ((0 : Int) < (i + 1)) := by
    first | assumption | rfl | omega
  have hp11 : (next = ((h + (i + 1)) + 1)) := by
    first | assumption | rfl | omega
  have hp12 : (((@Zlength Int) ((eu_data++[last]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp13 : (((@Zlength Int) ((ev_data++[next]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data++[last]) (0 : Int)) (Znth k (ev_data++[next]) (0 : Int)))) := by
    first | assumption | rfl | omega
  exact ⟨eu_data++[last],ev_data++[next],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= (count + 1)) ” &&
  “ ((count + 1) <= (n - 1)) ” &&
  “ ((next + 1) = ((count + 1) + 2)) ” &&
  “ (d = h) ” &&
  “ (last = 1) ” &&
  “ (d = h) ” &&
  “ (attach = 2) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (attach :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ ((count + 2) :: (@List.nil Int))))) = (count + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ (2 :: (@List.nil Int))))) = (count + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_7_1 := by
  change canonical_solver_entail_wit_7_1
  unfold canonical_solver_entail_wit_7_1
  left
  intro n d h eu ev eu_data ev_data count next last attach H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hnew:CanonicalEndpoints d h count attach next:=by
    unfold CanonicalEndpoints CanonicalParent
    split_ifs <;> omega
  have hi:=endpoints_extend d h count attach next eu_data ev_data H15 H16 H17 hnew
  have hu:Zlength (eu_data++[attach])=count+1:=by rw[Zlength_app];change Zlength eu_data+1=count+1;omega
  have hv:Zlength (ev_data++[next])=count+1:=by rw[Zlength_app];change Zlength ev_data+1=count+1;omega
  have hsp:
    (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
    |-- (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data++[attach]))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data++[next]))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1)) := by
    cancel
  have hp0 : (2 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (1 <= h) := by
    first | assumption | rfl | omega
  have hp3 : (h <= d) := by
    first | assumption | rfl | omega
  have hp4 : (d <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp5 : (Feasible n d h) := by
    first | assumption | rfl | omega
  have hp6 : (d <= (count + 1)) := by
    first | assumption | rfl | omega
  have hp7 : ((count + 1) <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp8 : ((next + 1) = ((count + 1) + 2)) := by
    first | assumption | rfl | omega
  have hp9 : (d = h) := by
    first | assumption | rfl | omega
  have hp10 : (last = 1) := by
    first | assumption | rfl | omega
  have hp11 : (d = h) := by
    first | assumption | rfl | omega
  have hp12 : (attach = 2) := by
    first | assumption | rfl | omega
  have hp13 : (((@Zlength Int) ((eu_data++[attach]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp14 : (((@Zlength Int) ((ev_data++[next]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data++[attach]) (0 : Int)) (Znth k (ev_data++[next]) (0 : Int)))) := by
    first | assumption | rfl | omega
  exact ⟨eu_data++[attach],ev_data++[next],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

private noncomputable def canonical_solver_entail_wit_7_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
|--
  EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= h) ” &&
  “ (h <= d) ” &&
  “ (d <= (n - 1)) ” &&
  “ (Feasible n d h) ” &&
  “ (d <= (count + 1)) ” &&
  “ ((count + 1) <= (n - 1)) ” &&
  “ ((next + 1) = ((count + 1) + 2)) ” &&
  “ (d ≠ h) ” &&
  “ (last = (d + 1)) ” &&
  “ (d ≠ h) ” &&
  “ (attach = 1) ” &&
  “ (((@Zlength Int) (eu_data_2)) = (count + 1)) ” &&
  “ (((@Zlength Int) (ev_data_2)) = (count + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k eu_data_2 (0 : Int)) (Znth k ev_data_2 (0 : Int)))) ”
  &&  (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) eu_data_2)
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) ev_data_2)
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (PreH1 : (next <= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data ++ (attach :: (@List.nil Int))) (0 : Int)) (Znth k (ev_data ++ (next :: (@List.nil Int))) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((ev_data ++ ((count + 2) :: (@List.nil Int))))) = (count + 1)) ” &&
  “ (((@Zlength Int) ((eu_data ++ (1 :: (@List.nil Int))))) = (count + 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_7_2 := by
  change canonical_solver_entail_wit_7_2
  unfold canonical_solver_entail_wit_7_2
  left
  intro n d h eu ev eu_data ev_data count next last attach H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hnew:CanonicalEndpoints d h count attach next:=by
    unfold CanonicalEndpoints CanonicalParent
    split_ifs <;> omega
  have hi:=endpoints_extend d h count attach next eu_data ev_data H15 H16 H17 hnew
  have hu:Zlength (eu_data++[attach])=count+1:=by rw[Zlength_app];change Zlength eu_data+1=count+1;omega
  have hv:Zlength (ev_data++[next])=count+1:=by rw[Zlength_app];change Zlength ev_data+1=count+1;omega
  have hsp:
    (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data ++ (next :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data ++ (attach :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
    |-- (naive_C_Rules.IntArray.seg eu (0 : Int) (count + 1) (eu_data++[attach]))
  ** (naive_C_Rules.IntArray.undef_seg eu (count + 1) (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) (count + 1) (ev_data++[next]))
  ** (naive_C_Rules.IntArray.undef_seg ev (count + 1) (n - 1)) := by
    cancel
  have hp0 : (2 <= n) := by
    first | assumption | rfl | omega
  have hp1 : (n <= 100000) := by
    first | assumption | rfl | omega
  have hp2 : (1 <= h) := by
    first | assumption | rfl | omega
  have hp3 : (h <= d) := by
    first | assumption | rfl | omega
  have hp4 : (d <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp5 : (Feasible n d h) := by
    first | assumption | rfl | omega
  have hp6 : (d <= (count + 1)) := by
    first | assumption | rfl | omega
  have hp7 : ((count + 1) <= (n - 1)) := by
    first | assumption | rfl | omega
  have hp8 : ((next + 1) = ((count + 1) + 2)) := by
    first | assumption | rfl | omega
  have hp9 : (d ≠ h) := by
    first | assumption | rfl | omega
  have hp10 : (last = (d + 1)) := by
    first | assumption | rfl | omega
  have hp11 : (d ≠ h) := by
    first | assumption | rfl | omega
  have hp12 : (attach = 1) := by
    first | assumption | rfl | omega
  have hp13 : (((@Zlength Int) ((eu_data++[attach]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp14 : (((@Zlength Int) ((ev_data++[next]))) = (count + 1)) := by
    first | assumption | rfl | omega
  have hp15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (count + 1))) -> (CanonicalEndpoints d h k (Znth k (eu_data++[attach]) (0 : Int)) (Znth k (ev_data++[next]) (0 : Int)))) := by
    first | assumption | rfl | omega
  exact ⟨eu_data++[attach],ev_data++[next],hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg eu (0 : Int) count eu_data)
  ** (naive_C_Rules.IntArray.undef_seg eu count (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) count ev_data)
  ** (naive_C_Rules.IntArray.undef_seg ev count (n - 1))
|--
  EX edges : (List (Int × Int)), EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (count = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data_2)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data_2)
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d = h)) (PreH12 : (last = 1)) (PreH13 : (d = h)) (PreH14 : (attach = 2)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg eu (0 : Int) count eu_data)
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) count ev_data)
|--
  EX edges : (List (Int × Int)), EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (count = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data_2)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data_2)
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  left
  intro n d h eu ev eu_data ev_data count next last attach __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hc:count=n-1:=by omega
  have hpre:Pre n d h:=by unfold Pre;omega
  have hs:=arrays_spec n d h eu_data ev_data hpre H7 (by omega) (by omega) (by intro k hk;exact H17 k (by omega))
  have hl:Zlength (eu_data.zip ev_data)=count:=(zip_length eu_data ev_data (by omega)).trans H15
  have hi:=zip_arrays eu_data ev_data __default (by omega)
  have hsp:
    (naive_C_Rules.IntArray.seg eu (0 : Int) count eu_data)
  ** (naive_C_Rules.IntArray.undef_seg eu count (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) count ev_data)
  ** (naive_C_Rules.IntArray.undef_seg ev count (n - 1))
    |-- (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) ((eu_data.zip ev_data))) (eu_data))
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) ((eu_data.zip ev_data))) (ev_data)) := by
    rw[hl,hc]
    have hu:naive_C_Rules.IntArray.seg eu 0 (n-1) eu_data |-- naive_C_Rules.IntArray.full eu (n-1) eu_data:=by
      simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using naive_C_Rules.IntArray.seg_to_full eu 0 (n-1) eu_data
    have hv:naive_C_Rules.IntArray.seg ev 0 (n-1) ev_data |-- naive_C_Rules.IntArray.full ev (n-1) ev_data:=by
      simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using naive_C_Rules.IntArray.seg_to_full ev 0 (n-1) ev_data
    sep_apply hu
    sep_apply hv
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty eu (n-1)]
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty ev (n-1)]
    cancel
    exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) ((eu_data.zip ev_data)))) := by
    first | assumption | rfl | omega
  have hp1 : (count = ((@Zlength (Int × Int)) ((eu_data.zip ev_data)))) := by
    first | assumption | rfl | omega
  have hp2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) ((eu_data.zip ev_data))))) -> (((Znth i (eu_data) (0 : Int)) = ((@Prod.fst Int Int) ((Znth i (eu_data.zip ev_data) __default)))) ∧ ((Znth i (ev_data) (0 : Int)) = ((@Prod.snd Int Int) ((Znth i (eu_data.zip ev_data) __default)))))) := by
    first | assumption | rfl | omega
  exact ⟨eu_data.zip ev_data,eu_data,ev_data,hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg eu (0 : Int) count eu_data)
  ** (naive_C_Rules.IntArray.undef_seg eu count (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) count ev_data)
  ** (naive_C_Rules.IntArray.undef_seg ev count (n - 1))
|--
  EX edges : (List (Int × Int)), EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (count = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data_2)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data_2)
) ∨
(
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) (eu_data : (List Int)) (ev_data : (List Int)) (count : Int) (next : Int) (last : Int) (attach : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (next > n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) (PreH7 : (Feasible n d h)) (PreH8 : (d <= count)) (PreH9 : (count <= (n - 1))) (PreH10 : (next = (count + 2))) (PreH11 : (d ≠ h)) (PreH12 : (last = (d + 1))) (PreH13 : (d ≠ h)) (PreH14 : (attach = 1)) (PreH15 : (((@Zlength Int) (eu_data)) = count)) (PreH16 : (((@Zlength Int) (ev_data)) = count)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < count)) -> (CanonicalEndpoints d h k (Znth k eu_data (0 : Int)) (Znth k ev_data (0 : Int))))) ,
  (naive_C_Rules.IntArray.seg eu (0 : Int) count eu_data)
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) count ev_data)
|--
  EX edges : (List (Int × Int)), EX eu_data_2 : (List Int), EX ev_data_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ (count = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data_2 (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data_2 (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data_2)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data_2)
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  left
  intro n d h eu ev eu_data ev_data count next last attach __default H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hc:count=n-1:=by omega
  have hpre:Pre n d h:=by unfold Pre;omega
  have hs:=arrays_spec n d h eu_data ev_data hpre H7 (by omega) (by omega) (by intro k hk;exact H17 k (by omega))
  have hl:Zlength (eu_data.zip ev_data)=count:=(zip_length eu_data ev_data (by omega)).trans H15
  have hi:=zip_arrays eu_data ev_data __default (by omega)
  have hsp:
    (naive_C_Rules.IntArray.seg eu (0 : Int) count eu_data)
  ** (naive_C_Rules.IntArray.undef_seg eu count (n - 1))
  ** (naive_C_Rules.IntArray.seg ev (0 : Int) count ev_data)
  ** (naive_C_Rules.IntArray.undef_seg ev count (n - 1))
    |-- (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) ((eu_data.zip ev_data))) (eu_data))
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) ((eu_data.zip ev_data))) (ev_data)) := by
    rw[hl,hc]
    have hu:naive_C_Rules.IntArray.seg eu 0 (n-1) eu_data |-- naive_C_Rules.IntArray.full eu (n-1) eu_data:=by
      simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using naive_C_Rules.IntArray.seg_to_full eu 0 (n-1) eu_data
    have hv:naive_C_Rules.IntArray.seg ev 0 (n-1) ev_data |-- naive_C_Rules.IntArray.full ev (n-1) ev_data:=by
      simpa only[Int.zero_mul,Int.add_zero,Int.sub_zero] using naive_C_Rules.IntArray.seg_to_full ev 0 (n-1) ev_data
    sep_apply hu
    sep_apply hv
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty eu (n-1)]
    rel_rw [naive_C_Rules.IntArray.undef_seg_empty ev (n-1)]
    cancel
    exact naive_C_Rules.toContext.derivable1_sepcon_emp_l emp
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) ((eu_data.zip ev_data)))) := by
    first | assumption | rfl | omega
  have hp1 : (count = ((@Zlength (Int × Int)) ((eu_data.zip ev_data)))) := by
    first | assumption | rfl | omega
  have hp2 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) ((eu_data.zip ev_data))))) -> (((Znth i (eu_data) (0 : Int)) = ((@Prod.fst Int Int) ((Znth i (eu_data.zip ev_data) __default)))) ∧ ((Znth i (ev_data) (0 : Int)) = ((@Prod.snd Int Int) ((Znth i (eu_data.zip ev_data) __default)))))) := by
    first | assumption | rfl | omega
  exact ⟨eu_data.zip ev_data,eu_data,ev_data,hp0,hp1,hp2,hsp heap hh⟩

private noncomputable def canonical_solver_return_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (d > (2 * h))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= h)) (PreH5 : (h <= d)) (PreH6 : (d <= (n - 1))) ,
  (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
|--
  (“ ((-1) = (-1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h (@Option.none (List (Int × Int)))) ”
  &&  (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1)))
  ||
  (EX edges : (List (Int × Int)), EX eu_data : (List Int), EX ev_data : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ ((-1) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data))

theorem proof_of_solver_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_return_wit_3 := by
  change canonical_solver_return_wit_3
  unfold canonical_solver_return_wit_3
  intro n d h eu ev __default H1 H2 H3 H4 H5 H6
  intro heap hh
  exact Or.inl ⟨rfl,none_twice n d h H1,hh⟩

private noncomputable def canonical_solver_return_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (n : Int) (d : Int) (h : Int) (eu : Int) (ev : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (n > 2)) (PreH2 : (d = 1)) (PreH3 : (d >= h)) (PreH4 : (d <= (2 * h))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= h)) (PreH8 : (h <= d)) (PreH9 : (d <= (n - 1))) ,
  (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1))
|--
  (“ ((-1) = (-1)) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h (@Option.none (List (Int × Int)))) ”
  &&  (naive_C_Rules.IntArray.undef_full eu (n - 1))
  ** (naive_C_Rules.IntArray.undef_full ev (n - 1)))
  ||
  (EX edges : (List (Int × Int)), EX eu_data : (List Int), EX ev_data : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.Spec  n d h ((@Option.some (List (Int × Int))) (edges))) ” &&
  “ ((-1) = ((@Zlength (Int × Int)) (edges))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (Int × Int)) (edges)))) -> (((Znth i eu_data (0 : Int)) = ((@Prod.fst Int Int) ((Znth i edges __default)))) ∧ ((Znth i ev_data (0 : Int)) = ((@Prod.snd Int Int) ((Znth i edges __default)))))) ”
  &&  (naive_C_Rules.IntArray.full eu ((@Zlength (Int × Int)) (edges)) eu_data)
  ** (naive_C_Rules.IntArray.full ev ((@Zlength (Int × Int)) (edges)) ev_data))

theorem proof_of_solver_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_return_wit_4 := by
  change canonical_solver_return_wit_4
  unfold canonical_solver_return_wit_4
  intro n d h eu ev __default H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro heap hh
  exact Or.inl ⟨rfl,none_one n d h H2 H1,hh⟩

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_6_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_goal.solver_entail_wit_6_2
  right
  intro n d h eu_data ev_data i count next last H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 heap hh
  exact ⟨H17,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_proof_manual
