import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



private noncomputable def canonical_feasible_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) ,
  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.undef_full ka n)
  ** (naive_C_Rules.UIntArray.undef_full kb n)
|--
  EX ka_values : (List Int), EX kb_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values (0 : Int)) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.seg ka (0 : Int) (0 : Int) ka_values)
  ** (naive_C_Rules.UIntArray.undef_seg ka (0 : Int) n)
  ** (naive_C_Rules.UIntArray.seg kb (0 : Int) (0 : Int) kb_values)
  ** (naive_C_Rules.UIntArray.undef_seg kb (0 : Int) n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) ,
  TT && emp 
|--
  “ (MaskedBuffersPrefix left right mask (@List.nil Int) (@List.nil Int) (0 : Int)) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.feasible_entail_wit_1 := by
  change canonical_feasible_entail_wit_1
  unfold canonical_feasible_entail_wit_1
  right
  intro left right n mask H1 H2 H3 H4 H5 H6 H7 H8 state hh
  exact ⟨⟨rfl,rfl⟩,hh.2⟩

private noncomputable def canonical_feasible_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (naive_C_Rules.UIntArray.seg kb (0 : Int) (i + 1) (kb_values ++ ((Z.land (Z.lnot (Znth i right (0 : Int))) mask) :: (@List.nil Int))))
  ** (naive_C_Rules.UIntArray.undef_seg kb (i + 1) n)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.seg ka (0 : Int) (i + 1) (ka_values ++ ((Z.land (Znth i left (0 : Int)) mask) :: (@List.nil Int))))
  ** (naive_C_Rules.UIntArray.undef_seg ka (i + 1) n)
  ** (naive_C_Rules.UIntArray.full a n left)
|--
  EX ka_next : (List Int), EX kb_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_next kb_next (i + 1)) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.seg ka (0 : Int) (i + 1) ka_next)
  ** (naive_C_Rules.UIntArray.undef_seg ka (i + 1) n)
  ** (naive_C_Rules.UIntArray.seg kb (0 : Int) (i + 1) kb_next)
  ** (naive_C_Rules.UIntArray.undef_seg kb (i + 1) n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  TT && emp 
|--
  “ (MaskedBuffersPrefix left right mask (ka_values ++ ((Z.land (Znth i left (0 : Int)) mask) :: (@List.nil Int))) (kb_values ++ ((Z.land (Z.lnot (Znth i right (0 : Int))) mask) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.feasible_entail_wit_2 := by
  change canonical_feasible_entail_wit_2
  unfold canonical_feasible_entail_wit_2
  right
  intro left right n mask ka_values kb_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  exact ⟨buffers_step left right mask ka_values kb_values i ⟨H10,by omega⟩ (by omega) H12,hh.2⟩

private noncomputable def canonical_feasible_entail_wit_4 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.seg ka (0 : Int) i ka_values)
  ** (naive_C_Rules.UIntArray.undef_seg ka i n)
  ** (naive_C_Rules.UIntArray.seg kb (0 : Int) i kb_values)
  ** (naive_C_Rules.UIntArray.undef_seg kb i n)
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full ka n ka_values_2)
  ** (naive_C_Rules.UIntArray.full kb n kb_values_2)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  TT && emp 
|--
  “ (MaskedBuffersPrefix left right mask ka_values kb_values n) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.feasible_entail_wit_4 := by
  change canonical_feasible_entail_wit_4
  unfold canonical_feasible_entail_wit_4
  right
  intro left right n mask ka_values kb_values i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 state hh
  have he:i=n := by omega
  exact ⟨he ▸ H12,hh.2⟩

private noncomputable def canonical_feasible_entail_wit_5 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (l : (List Int)) (l_2 : (List Int)) (l1_2 : (List Int)) (l1 : (List Int)) ,
forall (PreH1 : (Permutation l_2 l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (Permutation l l1_2)) (PreH4 : ( AUXLib.mono_nondec  l1_2)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (left)))) (PreH8 : (((@Zlength Int) (right)) = n)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < 1073741824)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH13 : (MaskedBuffersPrefix left right mask l l_2 n)) ,
  (naive_C_Rules.UIntArray.full kb n l1)
  ** (naive_C_Rules.UIntArray.full ka n l1_2)
  ** (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int), EX sorted_ka : (List Int), EX sorted_kb : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n) ” &&
  “ (Permutation ka_values_2 sorted_ka) ” &&
  “ (Permutation kb_values_2 sorted_kb) ” &&
  “ ( AUXLib.mono_nondec  sorted_ka) ” &&
  “ ( AUXLib.mono_nondec  sorted_kb) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full ka n sorted_ka)
  ** (naive_C_Rules.UIntArray.full kb n sorted_kb)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (l : (List Int)) (l_2 : (List Int)) (l1_2 : (List Int)) (l1 : (List Int)) ,
forall (PreH1 : (Permutation l_2 l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (Permutation l l1_2)) (PreH4 : ( AUXLib.mono_nondec  l1_2)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (left)))) (PreH8 : (((@Zlength Int) (right)) = n)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < 1073741824)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH13 : (MaskedBuffersPrefix left right mask l l_2 n)) ,
  TT && emp 
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int),
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 ((@Zlength Int) (left))) ” &&
  “ (Permutation ka_values_2 l1_2) ” &&
  “ (Permutation kb_values_2 l1) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.feasible_entail_wit_5 := by
  change canonical_feasible_entail_wit_5
  unfold canonical_feasible_entail_wit_5
  right
  intro left right n mask l l_2 l1_2 l1 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  exact ⟨l,l_2,by rw[←H7];exact H13,H3,H1,hh.2⟩

private noncomputable def canonical_feasible_entail_wit_6 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH10 : (Permutation ka_values sorted_ka)) (PreH11 : (Permutation kb_values sorted_kb)) (PreH12 : ( AUXLib.mono_nondec  sorted_ka)) (PreH13 : ( AUXLib.mono_nondec  sorted_kb)) ,
  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full ka n sorted_ka)
  ** (naive_C_Rules.UIntArray.full kb n sorted_kb)
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int), EX sorted_ka_2 : (List Int), EX sorted_kb_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n) ” &&
  “ (Permutation ka_values_2 sorted_ka_2) ” &&
  “ (Permutation kb_values_2 sorted_kb_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_ka_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_kb_2) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (sorted_ka_2)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (sorted_kb_2))) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full ka n sorted_ka_2)
  ** (naive_C_Rules.UIntArray.full kb n sorted_kb_2)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH10 : (Permutation ka_values sorted_ka)) (PreH11 : (Permutation kb_values sorted_kb)) (PreH12 : ( AUXLib.mono_nondec  sorted_ka)) (PreH13 : ( AUXLib.mono_nondec  sorted_kb)) ,
  TT && emp 
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (left))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 ((@Zlength Int) (left))) ” &&
  “ (Permutation ka_values_2 sorted_ka) ” &&
  “ (Permutation kb_values_2 sorted_kb) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (sorted_ka)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (sorted_kb))) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.feasible_entail_wit_6 := by
  change canonical_feasible_entail_wit_6
  unfold canonical_feasible_entail_wit_6
  right
  intro left right n mask ka_values kb_values sorted_ka sorted_kb H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  exact ⟨ka_values,kb_values,(show (0:Int)≤0 by omega),(show (0:Int)≤Zlength left by omega),by rw[←H3];exact H9,H10,H11,rfl,hh.2⟩

private noncomputable def canonical_feasible_entail_wit_7 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) = (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (naive_C_Rules.UIntArray.full kb n sorted_kb)
  ** (naive_C_Rules.UIntArray.full ka n sorted_ka)
  ** (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int), EX sorted_ka_2 : (List Int), EX sorted_kb_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n) ” &&
  “ (Permutation ka_values_2 sorted_ka_2) ” &&
  “ (Permutation kb_values_2 sorted_kb_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_ka_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_kb_2) ” &&
  “ (((@sublist Int) ((0 : Int)) ((i + 1)) (sorted_ka_2)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (sorted_kb_2))) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full ka n sorted_ka_2)
  ** (naive_C_Rules.UIntArray.full kb n sorted_kb_2)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) = (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  TT && emp 
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (left))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 ((@Zlength Int) (left))) ” &&
  “ (Permutation ka_values_2 sorted_ka) ” &&
  “ (Permutation kb_values_2 sorted_kb) ” &&
  “ (((@sublist Int) ((0 : Int)) ((i + 1)) (sorted_ka)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (sorted_kb))) ”
  &&  emp
)

theorem proof_of_feasible_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.feasible_entail_wit_7 := by
  change canonical_feasible_entail_wit_7
  unfold canonical_feasible_entail_wit_7
  right
  intro left right n mask ka_values kb_values sorted_ka sorted_kb i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 state hh
  have hl:=sorted_lengths left right ka_values kb_values sorted_ka sorted_kb mask n H5 H6 H13 H14 H15
  have hp:=prefix_equal_step sorted_ka sorted_kb i ⟨H11,by omega⟩ (by omega) H18 H1
  exact ⟨ka_values,kb_values,(show (0:Int)≤i+1 by omega),(show i+1≤Zlength left by omega),by rw[←H5];exact H13,H14,H15,hp,hh.2⟩

private noncomputable def canonical_feasible_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH13 : (Permutation ka_values sorted_ka)) (PreH14 : (Permutation kb_values sorted_kb)) (PreH15 : ( AUXLib.mono_nondec  sorted_ka)) (PreH16 : ( AUXLib.mono_nondec  sorted_kb)) (PreH17 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full ka n sorted_ka)
  ** (naive_C_Rules.UIntArray.full kb n sorted_kb)
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 = 1) -> (MaskFeasible left right mask)) ” &&
  “ ((1 = (0 : Int)) -> ¬((MaskFeasible left right mask))) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH13 : (Permutation ka_values sorted_ka)) (PreH14 : (Permutation kb_values sorted_kb)) (PreH15 : ( AUXLib.mono_nondec  sorted_ka)) (PreH16 : ( AUXLib.mono_nondec  sorted_kb)) (PreH17 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (naive_C_Rules.UIntArray.full ka n sorted_ka)
  ** (naive_C_Rules.UIntArray.full kb n sorted_kb)
|--
  “ ((1 = 1) -> (MaskFeasible left right mask)) ”
  &&  (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n)
)

theorem proof_of_feasible_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.feasible_return_wit_1 := by
  change canonical_feasible_return_wit_1
  unfold canonical_feasible_return_wit_1
  right
  intro left right n mask ka kb ka_values kb_values sorted_ka sorted_kb i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  have he:i=n := by omega
  rw[he] at H17
  have hf:=sorted_complete left right ka_values kb_values sorted_ka sorted_kb mask n H4 H5 H12 H13 H14 H17
  sep_apply (naive_C_Rules.UIntArray.full_to_full_shape ka n sorted_ka)
  sep_apply (naive_C_Rules.UIntArray.full_to_full_shape kb n sorted_kb)
  entailer!

private noncomputable def canonical_feasible_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) ≠ (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (naive_C_Rules.UIntArray.full kb n sorted_kb)
  ** (naive_C_Rules.UIntArray.full ka n sorted_ka)
  ** (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) = 1) -> (MaskFeasible left right mask)) ” &&
  “ (((0 : Int) = (0 : Int)) -> ¬((MaskFeasible left right mask))) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) ≠ (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (naive_C_Rules.UIntArray.full kb n sorted_kb)
  ** (naive_C_Rules.UIntArray.full ka n sorted_ka)
|--
  “ (((0 : Int) = (0 : Int)) -> ¬((MaskFeasible left right mask))) ”
  &&  (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n)
)

theorem proof_of_feasible_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.feasible_return_wit_2 := by
  change canonical_feasible_return_wit_2
  unfold canonical_feasible_return_wit_2
  right
  intro left right n mask ka kb ka_values kb_values sorted_ka sorted_kb i H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18
  have hf:=sorted_mismatch left right ka_values kb_values sorted_ka sorted_kb mask n i H5 H6 H13 H14 H15 ((mono_nondec_iff_increasing _).mp H16) ((mono_nondec_iff_increasing _).mp H17) H1
  sep_apply (naive_C_Rules.UIntArray.full_to_full_shape ka n sorted_ka)
  sep_apply (naive_C_Rules.UIntArray.full_to_full_shape kb n sorted_kb)
  entailer!

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) ,
  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.undef_full ka n)
  ** (naive_C_Rules.UIntArray.undef_full kb n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= 29) ” &&
  “ (29 <= 29) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right 29 (0 : Int)) ” &&
  “ ((0 : Int) <= 29) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.undef_full ka n)
  ** (naive_C_Rules.UIntArray.undef_full kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) ,
  TT && emp 
|--
  “ (GreedyMaskPrefixOptimal left right 29 (0 : Int)) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro left right n H1 H2 H3 H4 H5 H6 state hh
  exact ⟨greedy_initial left right (by omega),hh.2⟩

private noncomputable def canonical_solver_entail_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : ((0 : Int) <= bit)) ,
  ((( &( "cand" ) )) # UInt |-> ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
  ** (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.undef_full ka n)
  ** (naive_C_Rules.UIntArray.undef_full kb n)
|--
  “ ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ” &&
  “ (ans <= UINT_MAX) ” &&
  “ (ans >= (0 : Int)) ” &&
  “ (bit <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (bit >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (bit >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= bit) ” &&
  “ (bit <= 29) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right bit ans) ” &&
  “ ((0 : Int) <= bit) ”
  &&  ((( &( "cand" ) )) # UInt |-> ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
  ** (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.undef_full ka n)
  ** (naive_C_Rules.UIntArray.undef_full kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (ans <= UINT_MAX)) (PreH2 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) <= UINT_MAX)) (PreH3 : (ans >= (0 : Int))) (PreH4 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) >= (0 : Int))) (PreH5 : (bit <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (bit >= (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (n = ((@Zlength Int) (left)))) (PreH13 : (((@Zlength Int) (right)) = n)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH16 : ((-1) <= bit)) (PreH17 : (bit <= 29)) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans < 1073741824)) (PreH20 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH21 : ((0 : Int) <= bit)) ,
  TT && emp 
|--
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.solver_entail_wit_2 := by
  change canonical_solver_entail_wit_2
  unfold canonical_solver_entail_wit_2
  right
  intro left right n bit ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 state hh
  have he:=shift_unsigned bit ⟨H9,H17⟩
  have hb:=trial_range ans bit ⟨H18,H19⟩ ⟨H9,H17⟩
  exact ⟨by change Z.lor ans (unsigned_last_nbits (Z.shiftl 1 bit) 32)<1073741824;rw[he];exact hb.2,hh.2⟩

private noncomputable def canonical_solver_entail_wit_3_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))) (PreH4 : ((retval = (0 : Int)) -> ¬((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))))) (PreH5 : ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= (0 : Int))) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= (0 : Int))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Int) (left)))) (PreH17 : (((@Zlength Int) (right)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (retval ≠ (0 : Int))) ,
  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n)
|--
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) <= 29) ” &&
  “ ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right (bit - 1) (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((0 : Int) <= (bit - 1)) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.undef_full ka n)
  ** (naive_C_Rules.UIntArray.undef_full kb n))
  ||
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) <= 29) ” &&
  “ ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right (bit - 1) (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((bit - 1) = (-1)) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n))

theorem proof_of_solver_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.solver_entail_wit_3_1 := by
  change canonical_solver_entail_wit_3_1
  unfold canonical_solver_entail_wit_3_1
  intro left right a b n ka kb bit ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  have he:=shift_unsigned bit ⟨H13,H21⟩
  have hf:=H3 (show retval=1 by omega)
  rw[he] at hf
  have hg:=greedy_take left right bit ans H13 H22 H24 hf
  rw[←he] at hg
  by_cases hb:bit=0
  · apply SimpleC.SL.CommonAssertion.DerivedPredSig.Automation.orp_intros_right
    entailer!
  · apply SimpleC.SL.CommonAssertion.DerivedPredSig.Automation.orp_intros_left
    sep_apply (naive_C_Rules.UIntArray.full_shape_to_undef_full ka n)
    sep_apply (naive_C_Rules.UIntArray.full_shape_to_undef_full kb n)
    entailer!

private noncomputable def canonical_solver_entail_wit_3_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))) (PreH4 : ((retval = (0 : Int)) -> ¬((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))))) (PreH5 : ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= (0 : Int))) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= (0 : Int))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Int) (left)))) (PreH17 : (((@Zlength Int) (right)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (retval = (0 : Int))) ,
  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n)
|--
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) <= 29) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right (bit - 1) ans) ” &&
  “ ((0 : Int) <= (bit - 1)) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.undef_full ka n)
  ** (naive_C_Rules.UIntArray.undef_full kb n))
  ||
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) <= 29) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right (bit - 1) ans) ” &&
  “ ((bit - 1) = (-1)) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n))

theorem proof_of_solver_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.solver_entail_wit_3_2 := by
  change canonical_solver_entail_wit_3_2
  unfold canonical_solver_entail_wit_3_2
  intro left right a b n ka kb bit ans retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26
  have he:=shift_unsigned bit ⟨H13,H21⟩
  have hf:=H4 H26
  rw[he] at hf
  have hg:=greedy_skip left right bit ans H13 H22 (by omega) H24 hf
  by_cases hb:bit=0
  · apply SimpleC.SL.CommonAssertion.DerivedPredSig.Automation.orp_intros_right
    entailer!
  · apply SimpleC.SL.CommonAssertion.DerivedPredSig.Automation.orp_intros_left
    sep_apply (naive_C_Rules.UIntArray.full_shape_to_undef_full ka n)
    sep_apply (naive_C_Rules.UIntArray.full_shape_to_undef_full kb n)
    entailer!

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : (bit = (-1))) ,
  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib.Spec  left right ans) ”
  &&  (naive_C_Rules.UIntArray.full a n left)
  ** (naive_C_Rules.UIntArray.full b n right)
  ** (naive_C_Rules.UIntArray.full_shape ka n)
  ** (naive_C_Rules.UIntArray.full_shape kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : (bit = (-1))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib.Spec  left right ans) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  intro left right n bit ans H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 state hh
  rw[H13] at H12
  exact ⟨greedy_complete left right ans ⟨H10,H11⟩ H12,hh.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_proof_manual
