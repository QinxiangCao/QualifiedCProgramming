import SimpleC.EE.LLM_bench.Data_structures.stack.stack_goal
import ListLib.Base.Positional

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Data_structures.stack.stack_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open stack_goal stack_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



private noncomputable def canonical_push_return_wit_1_split_goal_spatial : Prop :=
forall (before : sll) (stack : Int) (n : Int) (x : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < stack_capacity)) ,
  (((stack + (n * sizeof(INT)))) # Int |-> (x))
  ** (store_stack stack before n)
|--
  (store_stack stack (sll_cons (x) (before)) (n + 1))

theorem proof_of_push_return_wit_1_split_goal_spatial : push_return_wit_1_split_goal_spatial := by
  change canonical_push_return_wit_1_split_goal_spatial
  unfold canonical_push_return_wit_1_split_goal_spatial
  intro before p n x hxmax hxmin hn hc
  unfold store_stack
  Intros concrete
  have hr : stack_representation before concrete n := by assumption
  Exists (concrete ++ [x])
  sep_apply (naive_C_Rules.IntArray.seg_single p n x)
  sep_apply (naive_C_Rules.IntArray.full_to_seg p n concrete)
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_full p 0 n (n + 1) concrete [x] (by omega))
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero]
  split_pure_spatial
  · cancel
  · dump_pre_spatial
    exact stack_representation_push__push_state before concrete n x hr hc

private noncomputable def canonical_push_return_wit_1 : Prop :=
(
forall (before : sll) (stack : Int) (n : Int) (x : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n < stack_capacity)) ,
  (((stack + (n * sizeof(INT)))) # Int |-> (x))
  ** (store_stack stack before n)
|--
  (store_stack stack (sll_cons (x) (before)) (n + 1))
) ∨
(
forall (before : sll) (stack : Int) (n : Int) (x : Int) ,
forall (PreH1 : (x <= INT_MAX)) (PreH2 : (x >= INT_MIN)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n < stack_capacity)) ,
  (((stack + (n * sizeof(INT)))) # Int |-> (x))
  ** (store_stack stack before n)
|--
  (store_stack stack (sll_cons (x) (before)) (n + 1))
)

theorem proof_of_push_return_wit_1 : push_return_wit_1 := by
  change canonical_push_return_wit_1
  unfold canonical_push_return_wit_1
  right
  exact proof_of_push_return_wit_1_split_goal_spatial

private noncomputable def canonical_pop_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.stack.stack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (top : Int) (rest : sll) (stack : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) ,
  (store_stack stack (sll_cons (top) (rest)) n)
|--
  EX concrete : (List Int),
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (stack_representation (sll_cons (top) (rest)) concrete n) ”
  &&  (naive_C_Rules.IntArray.full stack n concrete)
) ∨
(
forall (top : Int) (rest : sll) (stack : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) ,
  (store_stack stack (sll_cons (top) (rest)) n)
|--
  EX concrete : (List Int),
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (stack_representation (sll_cons (top) (rest)) concrete n) ”
  &&  (naive_C_Rules.IntArray.full stack n concrete)
)

theorem proof_of_pop_entail_wit_1 : pop_entail_wit_1 := by
  change canonical_pop_entail_wit_1
  unfold canonical_pop_entail_wit_1
  right
  intro top rest p n hn hc
  unfold store_stack
  Intros concrete
  have hr : stack_representation (sll_cons top rest) concrete n := by assumption
  Exists concrete
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> first | exact hr | exact hn | exact hc

private noncomputable def canonical_pop_return_wit_1_split_goal_1 : Prop :=
forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  (naive_C_Rules.IntArray.full stack n concrete)
|--
  “ ((Znth (n - 1) concrete (0 : Int)) = top) ”

theorem proof_of_pop_return_wit_1_split_goal_1 : pop_return_wit_1_split_goal_1 := by
  change canonical_pop_return_wit_1_split_goal_1
  unfold canonical_pop_return_wit_1_split_goal_1
  intro top rest p n concrete hn hc hr
  dump_pre_spatial
  exact (stack_representation_pop__pop_state top rest concrete n hn hr).2.2.2

private noncomputable def canonical_pop_return_wit_1_split_goal_spatial : Prop :=
forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  (naive_C_Rules.IntArray.full stack n concrete)
|--
  (store_stack stack rest (n - 1))
  ** (naive_C_Rules.IntArray.undef_seg stack (n - 1) n)

theorem proof_of_pop_return_wit_1_split_goal_spatial : pop_return_wit_1_split_goal_spatial := by
  change canonical_pop_return_wit_1_split_goal_spatial
  unfold canonical_pop_return_wit_1_split_goal_spatial
  intro top rest p n concrete hn hc hr
  obtain ⟨hconcrete, hlen, hrest, htop⟩ :=
    stack_representation_pop__pop_state top rest concrete n hn hr
  have hpfx : sublist 0 (n - 1) concrete = rest.reverse := by
    rw [hconcrete, ← hlen]
    exact sublist_app_exact1 rest.reverse [top]
  unfold store_stack
  Exists rest.reverse
  sep_apply (naive_C_Rules.IntArray.full_split_to_seg p (n - 1) n concrete (by omega))
  rw [hpfx]
  sep_apply (naive_C_Rules.IntArray.seg_to_full p 0 (n - 1) rest.reverse)
  sep_apply (naive_C_Rules.IntArray.seg_to_undef_seg p (n - 1) n (sublist (n - 1) n concrete))
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero]
  split_pure_spatial
  · cancel
  · dump_pre_spatial
    exact hrest

private noncomputable def canonical_pop_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.stack.stack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  (naive_C_Rules.IntArray.full stack n concrete)
|--
  “ ((Znth (n - 1) concrete (0 : Int)) = top) ”
  &&  (store_stack stack rest (n - 1))
  ** (naive_C_Rules.IntArray.undef_seg stack (n - 1) n)
) ∨
(
forall (top : Int) (rest : sll) (stack : Int) (n : Int) (concrete : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (stack_representation (sll_cons (top) (rest)) concrete n)) ,
  (naive_C_Rules.IntArray.full stack n concrete)
|--
  “ ((Znth (n - 1) concrete (0 : Int)) = top) ”
  &&  (store_stack stack rest (n - 1))
  ** (naive_C_Rules.IntArray.undef_seg stack (n - 1) n)
)

theorem proof_of_pop_return_wit_1 : pop_return_wit_1 := by
  change canonical_pop_return_wit_1
  unfold canonical_pop_return_wit_1
  right
  intro top rest p n concrete hn hc hr
  split_pure_spatial
  · exact proof_of_pop_return_wit_1_split_goal_spatial top rest p n concrete hn hc hr
  · exact proof_of_pop_return_wit_1_split_goal_1 top rest p n concrete hn hc hr

private noncomputable def canonical_build_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.stack.stack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (input : (List Int)) (stack : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= stack_capacity)) ,
  (naive_C_Rules.IntArray.full stack n input)
|--
  (“ (n = (0 : Int)) ” &&
  “ (1 = 1) ”
  &&  (naive_C_Rules.IntArray.full stack n input))
  ||
  (EX «prefix» : sll,
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix «prefix» input 1) ”
  &&  (store_stack stack «prefix» 1)
  ** (naive_C_Rules.IntArray.seg stack 1 n ((@sublist Int) (1) (n) (input))))

theorem proof_of_build_entail_wit_1 : build_entail_wit_1 := by
  change canonical_build_entail_wit_1
  unfold canonical_build_entail_wit_1
  intro input p n hn hc
  prop_apply (naive_C_Rules.IntArray.full_Zlength p n input)
  Intros_p hl
  by_cases hz : n = 0
  · Left
    split_pure_spatial
    · cancel
    · split_pures <;> dump_pre_spatial <;> first | assumption | rfl
  · Right
    have hp := stack_representation_prefix__build_loop input 1 (by omega) (by omega)
    sep_apply (naive_C_Rules.IntArray.full_split_to_seg p 1 n input (by omega))
    Exists (sll_from_array (sublist 0 1 input))
    unfold store_stack
    Exists (sublist 0 1 input)
    sep_apply (naive_C_Rules.IntArray.seg_to_full p 0 1 (sublist 0 1 input))
    simp only [Int.zero_mul, Int.add_zero, Int.sub_zero]
    split_pure_spatial
    · cancel
    · split_pures <;> dump_pre_spatial <;> first | assumption | rfl | omega

private noncomputable def canonical_build_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.stack.stack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (naive_C_Rules.IntArray.seg stack i n ((@sublist Int) (i) (n) (input)))
  ** (store_stack stack «prefix» i)
|--
  EX prefix_2 : sll,
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (input)) (0 : Int)) = (Znth i input (0 : Int))) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix prefix_2 input i) ”
  &&  (store_stack stack prefix_2 i)
  ** (naive_C_Rules.IntArray.undef_seg stack i (i + 1))
  ** (naive_C_Rules.IntArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
) ∨
(
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (naive_C_Rules.IntArray.seg stack i n ((@sublist Int) (i) (n) (input)))
  ** (store_stack stack «prefix» i)
|--
  EX prefix_2 : sll,
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth (i - i) ((@sublist Int) (i) (n) (input)) (0 : Int)) = (Znth i input (0 : Int))) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix prefix_2 input i) ”
  &&  (store_stack stack prefix_2 i)
  ** (naive_C_Rules.IntArray.undef_seg stack i (i + 1))
  ** (naive_C_Rules.IntArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
)

theorem proof_of_build_entail_wit_2 : build_entail_wit_2 := by
  change canonical_build_entail_wit_2
  unfold canonical_build_entail_wit_2
  right
  intro input p n pfx i hi hn hc hi0 hin hl hp
  Exists pfx
  sep_apply (naive_C_Rules.IntArray.seg_split_to_seg p i (i + 1) n
    (sublist i n input) (by omega))
  sep_apply (naive_C_Rules.IntArray.seg_to_undef_seg p i (i + 1)
    (sublist 0 (i + 1 - i) (sublist i n input)))
  have htail : sublist (i + 1 - i) (n - i) (sublist i n input) =
      sublist (i + 1) n input := by
    have h := ListLib.Zsublist_Zsublist (n - i) n (i + 1 - i) i input
      (by omega) (by omega) (by omega)
    simpa only [ListLib.sublist, Int.sub_add_cancel] using h
  rw [htail]
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> try assumption
    rw [Znth_sublist 0 i (i - i) n input (by omega) (by omega)]
    congr 1 <;> omega

private noncomputable def canonical_build_entail_wit_3 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.stack.stack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack (sll_cons (x) («prefix»)) (i + 1))
  ** (naive_C_Rules.IntArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
|--
  EX prefix_2 : sll,
  “ (1 <= n) ” &&
  “ (n <= stack_capacity) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (BuildStackPrefix prefix_2 input (i + 1)) ”
  &&  (store_stack stack prefix_2 (i + 1))
  ** (naive_C_Rules.IntArray.seg stack (i + 1) n ((@sublist Int) ((i + 1)) (n) (input)))
) ∨
(
forall (input : (List Int)) (n : Int) («prefix» : sll) (i : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= stack_capacity)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (x = (Znth i input (0 : Int)))) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  TT && emp 
|--
  EX prefix_2 : sll,
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (input))) ” &&
  “ (BuildStackPrefix (sll_cons ((Znth i input (0 : Int))) («prefix»)) input (i + 1)) ”
  &&  emp
)

theorem proof_of_build_entail_wit_3 : build_entail_wit_3 := by
  change canonical_build_entail_wit_3
  left
  pre_process
  have hp := build_stack_prefix_succ__build_loop «prefix» input i x (by omega) PreH7 PreH5
  Exists (sll_cons x «prefix»)
  entailer!

private noncomputable def canonical_build_return_wit_1_split_goal_spatial : Prop :=
forall (input : (List Int)) (stack : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) ,
  (naive_C_Rules.IntArray.full stack n input)
|--
  (store_stack stack (sll_from_array (input)) n)

theorem proof_of_build_return_wit_1_split_goal_spatial : build_return_wit_1_split_goal_spatial := by
  change canonical_build_return_wit_1_split_goal_spatial
  unfold canonical_build_return_wit_1_split_goal_spatial
  intro input p n i hin hz hi
  prop_apply (naive_C_Rules.IntArray.full_Zlength p n input)
  Intros_p hl
  subst n
  have he : input = [] := by
    change (input.length : Int) = 0 at hl
    cases input with
    | nil => rfl
    | cons x xs => simp at hl; omega
  subst input
  unfold store_stack
  Exists ([] : List Int)
  split_pure_spatial
  · cancel
  · dump_pre_spatial
    simp [stack_representation, sll_from_array, stack_capacity, Zlength]

private noncomputable def canonical_build_return_wit_1 : Prop :=
(
forall (input : (List Int)) (stack : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) ,
  (naive_C_Rules.IntArray.full stack n input)
|--
  (store_stack stack (sll_from_array (input)) n)
) ∨
(
forall (input : (List Int)) (stack : Int) (n : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = (0 : Int))) (PreH3 : (i = 1)) ,
  (naive_C_Rules.IntArray.full stack n input)
|--
  (store_stack stack (sll_from_array (input)) n)
)

theorem proof_of_build_return_wit_1 : build_return_wit_1 := by
  change canonical_build_return_wit_1
  unfold canonical_build_return_wit_1
  right
  exact proof_of_build_return_wit_1_split_goal_spatial

private noncomputable def canonical_build_return_wit_2_split_goal_spatial : Prop :=
  forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack «prefix» i)
  ** (naive_C_Rules.IntArray.seg stack i n ((@sublist Int) (i) (n) (input)))
|--
  (store_stack stack (sll_from_array (input)) n)

theorem proof_of_build_return_wit_2_split_goal_spatial : build_return_wit_2_split_goal_spatial := by
  change canonical_build_return_wit_2_split_goal_spatial
  unfold canonical_build_return_wit_2_split_goal_spatial
  intro input p n pfx i hin hn hc hi hle hl hp
  obtain ⟨he, hpfx⟩ := build_stack_prefix_complete__build_completion pfx input i n hin hle hl hp
  subst i
  subst pfx
  rw [Zsublist_nil input n n (by omega)]
  sep_apply (((naive_C_Rules.toContext.logic_equiv_derivable1 _ _).mp
    (naive_C_Rules.IntArray.seg_empty p n n)).1)
  Intros_p hempty
  cancel

private noncomputable def canonical_build_return_wit_2 : Prop :=
  (
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack «prefix» i)
  ** (naive_C_Rules.IntArray.seg stack i n ((@sublist Int) (i) (n) (input)))
|--
  (store_stack stack (sll_from_array (input)) n)
) ∨
(
forall (input : (List Int)) (stack : Int) (n : Int) («prefix» : sll) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= stack_capacity)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (((@Zlength Int) (input)) = n)) (PreH7 : (BuildStackPrefix «prefix» input i)) ,
  (store_stack stack «prefix» i)
  ** (naive_C_Rules.IntArray.seg stack i n ((@sublist Int) (i) (n) (input)))
|--
  (store_stack stack (sll_from_array (input)) n)
)

theorem proof_of_build_return_wit_2 : build_return_wit_2 := by
  change canonical_build_return_wit_2
  unfold canonical_build_return_wit_2
  right
  exact proof_of_build_return_wit_2_split_goal_spatial

end SimpleC.EE.LLM_bench.Data_structures.stack.stack_proof_manual
