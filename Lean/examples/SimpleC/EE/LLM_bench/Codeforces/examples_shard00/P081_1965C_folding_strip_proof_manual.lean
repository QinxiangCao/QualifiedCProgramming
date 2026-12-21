import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((-(0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((Z.land (0 : Int) 1) = (Z.land (0 : Int) 1)) ” &&
  “ (FoldPrefixAlternatingState text (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> (((Znth i text (0 : Int)) = 48) ∨ ((Znth i text (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (0 : Int) (0 : Int) (0 : Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro text n H1 H2 H3 H4 state hh
  exact ⟨prefix_initial text,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur + 1)) ” &&
  “ ((cur + 1) <= (cur + 1)) ” &&
  “ ((cur + 1) <= (i + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_entail_wit_2_1 := by
  change canonical_solver_entail_wit_2_1
  unfold canonical_solver_entail_wit_2_1
  right
  intro text n i mn cur mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hi:0≤i ∧ i<Zlength text := ⟨H10,by omega⟩
  rw[app_first text [0] i hi] at H3
  have hp:=parity_step cur i H16
  rw[land_one_mod] at H4
  have hs:Z.abs ((cur+1)-cur)=1 := by
    have he:(cur+1)-cur=1 := by omega
    rw[he];rfl
  have hl:Znth i text 0=49 ↔ EvenB (min cur (cur+1))=true := by
    rw[min_eq_left (show cur≤cur+1 by omega)]
    simp only[EvenB,decide_eq_true_eq]
    omega
  have hnew:=prefix_step text i cur mn mx (cur+1) mn (cur+1) hi H17 hs hl (by omega) (by omega) ⟨by omega,by omega⟩ (Or.inl rfl) (Or.inr rfl)
  exact ⟨hnew,hp.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur + 1)) ” &&
  “ ((cur + 1) <= (cur + 1)) ” &&
  “ ((cur + 1) <= (i + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) > mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn (cur + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_entail_wit_2_2 := by
  change canonical_solver_entail_wit_2_2
  unfold canonical_solver_entail_wit_2_2
  right
  intro text n i mn cur mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hi:0≤i ∧ i<Zlength text := ⟨H10,by omega⟩
  rw[app_first text [0] i hi] at H3
  have hp:=parity_step cur i H16
  rw[land_one_mod] at H4
  have hs:Z.abs ((cur+1)-cur)=1 := by
    have he:(cur+1)-cur=1 := by omega
    rw[he];rfl
  have hl:Znth i text 0=49 ↔ EvenB (min cur (cur+1))=true := by
    rw[min_eq_left (show cur≤cur+1 by omega)]
    simp only[EvenB,decide_eq_true_eq]
    omega
  have hnew:=prefix_step text i cur mn mx (cur+1) mn (cur+1) hi H17 hs hl (by omega) (by omega) ⟨by omega,by omega⟩ (Or.inl rfl) (Or.inr rfl)
  exact ⟨hnew,hp.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= (cur - 1)) ” &&
  “ ((cur - 1) <= (cur - 1)) ” &&
  “ ((cur - 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_entail_wit_2_3 := by
  change canonical_solver_entail_wit_2_3
  unfold canonical_solver_entail_wit_2_3
  right
  intro text n i mn cur mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hi:0≤i ∧ i<Zlength text := ⟨H10,by omega⟩
  rw[app_first text [0] i hi] at H3
  have hp:=parity_step cur i H16
  rw[land_one_mod] at H4
  have hs:Z.abs ((cur-1)-cur)=1 := by
    have he:(cur-1)-cur=-1 := by omega
    rw[he];rfl
  have hl:Znth i text 0=49 ↔ EvenB (min cur (cur-1))=true := by
    rw[min_eq_right (show cur-1≤cur by omega)]
    simp only[EvenB,decide_eq_true_eq]
    omega
  have hnew:=prefix_step text i cur mn mx (cur-1) (cur-1) mx hi H17 hs hl (by omega) (by omega) ⟨by omega,by omega⟩  (Or.inr rfl) (Or.inl rfl)
  exact ⟨hnew,hp.2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= (cur - 1)) ” &&
  “ ((cur - 1) <= (cur - 1)) ” &&
  “ ((cur - 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) < mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) (cur - 1) mx) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_entail_wit_2_4 := by
  change canonical_solver_entail_wit_2_4
  unfold canonical_solver_entail_wit_2_4
  right
  intro text n i mn cur mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hi:0≤i ∧ i<Zlength text := ⟨H10,by omega⟩
  rw[app_first text [0] i hi] at H3
  have hp:=parity_step cur i H16
  rw[land_one_mod] at H4
  have hs:Z.abs ((cur-1)-cur)=1 := by
    have he:(cur-1)-cur=-1 := by omega
    rw[he];rfl
  have hl:Znth i text 0=49 ↔ EvenB (min cur (cur-1))=true := by
    rw[min_eq_right (show cur-1≤cur by omega)]
    simp only[EvenB,decide_eq_true_eq]
    omega
  have hnew:=prefix_step text i cur mn mx (cur-1) (cur-1) mx hi H17 hs hl (by omega) (by omega) ⟨by omega,by omega⟩  (Or.inr rfl) (Or.inl rfl)
  exact ⟨hnew,hp.2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur + 1)) ” &&
  “ ((cur + 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_entail_wit_2_5 := by
  change canonical_solver_entail_wit_2_5
  unfold canonical_solver_entail_wit_2_5
  right
  intro text n i mn cur mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hi:0≤i ∧ i<Zlength text := ⟨H10,by omega⟩
  rw[app_first text [0] i hi] at H3
  have hp:=parity_step cur i H16
  rw[land_one_mod] at H4
  have hs:Z.abs ((cur+1)-cur)=1 := by
    have he:(cur+1)-cur=1 := by omega
    rw[he];rfl
  have hl:Znth i text 0=49 ↔ EvenB (min cur (cur+1))=true := by
    rw[min_eq_left (show cur≤cur+1 by omega)]
    simp only[EvenB,decide_eq_true_eq]
    omega
  have hnew:=prefix_step text i cur mn mx (cur+1) mn mx hi H17 hs hl (by omega) (by omega) ⟨by omega,by omega⟩ (Or.inl rfl) (Or.inl rfl)
  exact ⟨hnew,hp.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur + 1)) ” &&
  “ ((cur + 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur + 1) <= mx)) (PreH2 : ((cur + 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur + 1) mn mx) ” &&
  “ ((Z.land (cur + 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_entail_wit_2_6 := by
  change canonical_solver_entail_wit_2_6
  unfold canonical_solver_entail_wit_2_6
  right
  intro text n i mn cur mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hi:0≤i ∧ i<Zlength text := ⟨H10,by omega⟩
  rw[app_first text [0] i hi] at H3
  have hp:=parity_step cur i H16
  rw[land_one_mod] at H4
  have hs:Z.abs ((cur+1)-cur)=1 := by
    have he:(cur+1)-cur=1 := by omega
    rw[he];rfl
  have hl:Znth i text 0=49 ↔ EvenB (min cur (cur+1))=true := by
    rw[min_eq_left (show cur≤cur+1 by omega)]
    simp only[EvenB,decide_eq_true_eq]
    omega
  have hnew:=prefix_step text i cur mn mx (cur+1) mn mx hi H17 hs hl (by omega) (by omega) ⟨by omega,by omega⟩ (Or.inl rfl) (Or.inl rfl)
  exact ⟨hnew,hp.1,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur - 1)) ” &&
  “ ((cur - 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 49)) (PreH4 : ((Z.land cur 1) ≠ (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_entail_wit_2_7 := by
  change canonical_solver_entail_wit_2_7
  unfold canonical_solver_entail_wit_2_7
  right
  intro text n i mn cur mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hi:0≤i ∧ i<Zlength text := ⟨H10,by omega⟩
  rw[app_first text [0] i hi] at H3
  have hp:=parity_step cur i H16
  rw[land_one_mod] at H4
  have hs:Z.abs ((cur-1)-cur)=1 := by
    have he:(cur-1)-cur=-1 := by omega
    rw[he];rfl
  have hl:Znth i text 0=49 ↔ EvenB (min cur (cur-1))=true := by
    rw[min_eq_right (show cur-1≤cur by omega)]
    simp only[EvenB,decide_eq_true_eq]
    omega
  have hnew:=prefix_step text i cur mn mx (cur-1) mn mx hi H17 hs hl (by omega) (by omega) ⟨by omega,by omega⟩ (Or.inl rfl) (Or.inl rfl)
  exact ⟨hnew,hp.2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_8 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-(i + 1)) <= mn) ” &&
  “ (mn <= (cur - 1)) ” &&
  “ ((cur - 1) <= mx) ” &&
  “ (mx <= (i + 1)) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ” &&
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : ((cur - 1) <= mx)) (PreH2 : ((cur - 1) >= mn)) (PreH3 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 49)) (PreH4 : ((Z.land cur 1) = (0 : Int))) (PreH5 : (i < n)) (PreH6 : (1 <= ((@Zlength Int) (text)))) (PreH7 : (((@Zlength Int) (text)) <= 200000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH9 : (n = ((@Zlength Int) (text)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((-i) <= mn)) (PreH13 : (mn <= cur)) (PreH14 : (cur <= mx)) (PreH15 : (mx <= i)) (PreH16 : ((Z.land cur 1) = (Z.land i 1))) (PreH17 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (FoldPrefixAlternatingState text (i + 1) (cur - 1) mn mx) ” &&
  “ ((Z.land (cur - 1) 1) = (Z.land (i + 1) 1)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_entail_wit_2_8 := by
  change canonical_solver_entail_wit_2_8
  unfold canonical_solver_entail_wit_2_8
  right
  intro text n i mn cur mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 state hh
  have hi:0≤i ∧ i<Zlength text := ⟨H10,by omega⟩
  rw[app_first text [0] i hi] at H3
  have hp:=parity_step cur i H16
  rw[land_one_mod] at H4
  have hs:Z.abs ((cur-1)-cur)=1 := by
    have he:(cur-1)-cur=-1 := by omega
    rw[he];rfl
  have hl:Znth i text 0=49 ↔ EvenB (min cur (cur-1))=true := by
    rw[min_eq_right (show cur-1≤cur by omega)]
    simp only[EvenB,decide_eq_true_eq]
    omega
  have hnew:=prefix_step text i cur mn mx (cur-1) mn mx hi H17 hs hl (by omega) (by omega) ⟨by omega,by omega⟩ (Or.inl rfl) (Or.inl rfl)
  exact ⟨hnew,hp.2,hh.2⟩

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (text : (List Int)) (n : Int) (s : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((-i) <= mn)) (PreH9 : (mn <= cur)) (PreH10 : (cur <= mx)) (PreH11 : (mx <= i)) (PreH12 : ((Z.land cur 1) = (Z.land i 1))) (PreH13 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (SpecAlternatingEdges text (mx - mn)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (mn : Int) (cur : Int) (mx : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> (((Znth k text (0 : Int)) = 48) ∨ ((Znth k text (0 : Int)) = 49)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((-i) <= mn)) (PreH9 : (mn <= cur)) (PreH10 : (cur <= mx)) (PreH11 : (mx <= i)) (PreH12 : ((Z.land cur 1) = (Z.land i 1))) (PreH13 : (FoldPrefixAlternatingState text i cur mn mx)) ,
  TT && emp 
|--
  “ (SpecAlternatingEdges text (mx - mn)) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro text n i mn cur mx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  exact ⟨prefix_complete text i cur mn mx (by omega) H2 H4 H13,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_proof_manual
