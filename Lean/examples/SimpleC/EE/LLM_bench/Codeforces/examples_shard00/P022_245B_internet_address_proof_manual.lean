import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal
set_option maxHeartbeats 100000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
open SimpleC.stdlib.string_lib



private noncomputable def canonical_solver_entail_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (plain : (List Int)) (s : Int) (out : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_full out 72)
|--
  “ (1 <= ((@Zlength Int) (plain))) ” &&
  “ (((@Zlength Int) (plain)) <= 50) ” &&
  “ (Pre plain) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ”
  &&  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (naive_C_Rules.CharArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (s : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (plain)))) (PreH2 : (((@Zlength Int) (plain)) <= 50)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (plain)))) -> ((97 <= (Znth i plain (0 : Int))) ∧ ((Znth i plain (0 : Int)) <= 122)))) (PreH4 : (Pre plain)) ,
  (naive_C_Rules.CharArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX) ” &&
  “ (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain))) ” &&
  “ ( SimpleC.stdlib.string_lib.valid_string  plain) ”
  &&  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro plain s PreH1 PreH2 PreH3 PreH4
  have hv : SimpleC.stdlib.string_lib.valid_string plain := by
    constructor
    · intro j hj
      have hb := PreH3 j hj
      omega
    · intro j hj
      have hb := PreH3 j hj
      omega
  have hmax : SimpleC.stdlib.string_lib.string_length plain < INT_MAX := by
    change Zlength plain < 2147483647
    omega
  intro state hh
  exact ⟨hmax,rfl,hv,hh⟩

private noncomputable def canonical_solver_entail_wit_5_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (naive_C_Rules.CharArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (k = (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (naive_C_Rules.CharArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int)))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (naive_C_Rules.CharArray.undef_full out 72)
|--
  (naive_C_Rules.CharArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (naive_C_Rules.CharArray.undef_seg out k 72)
)

theorem proof_of_solver_entail_wit_5_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_5_1 := by
  change canonical_solver_entail_wit_5_1
  unfold canonical_solver_entail_wit_5_1
  right
  pre_process
  subst k
  rw [Zsublist_nil plain 0 0 (by omega)]
  sep_apply (naive_C_Rules.CharArray.undef_full_to_undef_seg out 72)
  rel_rw [naive_C_Rules.CharArray.seg_empty out 0 0]
  clear PreH4
  entailer!

private noncomputable def canonical_solver_entail_wit_5_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (plain : (List Int)) (s : Int) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (naive_C_Rules.CharArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_full out 72)
|--
  “ (n = ((@Zlength Int) (plain))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50) ” &&
  “ (Pre plain) ” &&
  “ (p = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((p + 1) <= ru) ” &&
  “ ((ru + 1) < n) ” &&
  “ ((Znth ru plain (0 : Int)) = 114) ” &&
  “ ((Znth (ru + 1) plain (0 : Int)) = 117) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (k = (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (naive_C_Rules.CharArray.undef_seg out k 72)
) ∨
(
forall (plain : (List Int)) (out : Int) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : (((@sublist Int) ((0 : Int)) (p) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int))))))) (PreH7 : ((p + 1) <= ru)) (PreH8 : ((ru + 1) < n)) (PreH9 : ((Znth ru plain (0 : Int)) = 114)) (PreH10 : ((Znth (ru + 1) plain (0 : Int)) = 117)) (PreH11 : (k = (0 : Int))) ,
  (naive_C_Rules.CharArray.undef_full out 72)
|--
  (naive_C_Rules.CharArray.seg out (0 : Int) k ((@sublist Int) ((0 : Int)) ((0 : Int)) (plain)))
  ** (naive_C_Rules.CharArray.undef_seg out k 72)
)

theorem proof_of_solver_entail_wit_5_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_5_2 := by
  change canonical_solver_entail_wit_5_2
  unfold canonical_solver_entail_wit_5_2
  right
  pre_process
  subst k
  rw [Zsublist_nil plain 0 0 (by omega)]
  sep_apply (naive_C_Rules.CharArray.undef_full_to_undef_seg out 72)
  rel_rw [naive_C_Rules.CharArray.seg_empty out 0 0]
  clear PreH4
  entailer!

private noncomputable def canonical_solver_return_wit_1 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (naive_C_Rules.CharArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_seg out (k + 1) 72)
  ** (naive_C_Rules.CharArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 3)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (naive_C_Rules.CharArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_seg out (k + 1) 72)
  ** (naive_C_Rules.CharArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  left
  pre_process
  Exists address
  rw [PreH1,PreH9]
  sep_apply (naive_C_Rules.CharArray.seg_to_full out 0 (Zlength address+1) (address++[0]))
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  entailer!

private noncomputable def canonical_solver_return_wit_2 : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
(
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (naive_C_Rules.CharArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_seg out (k + 1) 72)
  ** (naive_C_Rules.CharArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (out : Int) (address : (List Int)) (n : Int) (p : Int) (ru : Int) (k : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain)) (PreH5 : (p = 4)) (PreH6 : ((p + 1) <= ru)) (PreH7 : ((ru + 1) < n)) (PreH8 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address)) (PreH9 : (k = ((@Zlength Int) (address)))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < 72)) ,
  (naive_C_Rules.CharArray.seg out (0 : Int) (k + 1) (address ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_seg out (k + 1) 72)
  ** (naive_C_Rules.CharArray.full s (n + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX address_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.Spec  plain address_2) ”
  &&  (naive_C_Rules.CharArray.full s (((@Zlength Int) (plain)) + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.full out (((@Zlength Int) (address_2)) + 1) (address_2 ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_seg out (((@Zlength Int) (address_2)) + 1) 72)
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  left
  pre_process
  Exists address
  rw [PreH1,PreH9]
  sep_apply (naive_C_Rules.CharArray.seg_to_full out 0 (Zlength address+1) (address++[0]))
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  entailer!



private theorem marker_facts (pref domain context : List Int) :
    Znth (Zlength pref+Zlength domain) (pref++domain++[114,117]++context) 0=114 ∧
    Znth (Zlength pref+Zlength domain+1) (pref++domain++[114,117]++context) 0=117 := by
  have hl : Zlength (pref++domain)=Zlength pref+Zlength domain := Zlength_app pref domain
  rw [List.append_assoc (pref++domain) [114,117] context]
  constructor
  · rw [app_Znth2 0 (pref++domain) ([114,117]++context) _ (by omega)]
    rw [hl]
    have he : Zlength pref+Zlength domain-(Zlength pref+Zlength domain)=0 := by omega
    rw [he]
    rfl
  · rw [app_Znth2 0 (pref++domain) ([114,117]++context) _ (by omega)]
    rw [hl]
    have he : Zlength pref+Zlength domain+1-(Zlength pref+Zlength domain)=1 := by omega
    rw [he]
    rfl

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=

  (
forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (naive_C_Rules.CharArray.undef_full out 72)
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (4 = 4) ” &&
  “ (((@sublist Int) ((0 : Int)) (4) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((4 + 1) <= (4 + 1)) ” &&
  “ ((4 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ ((-1) = (-1)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) = 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (((@sublist Int) ((0 : Int)) (4) (plain)) = (104 :: (116 :: (116 :: (112 :: (@List.nil Int)))))) ” &&
  “ ((4 + 1) <= (4 + 1)) ” &&
  “ ((4 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ”
  &&  (naive_C_Rules.CharArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_2_1 := by
  change canonical_solver_entail_wit_2_1
  unfold canonical_solver_entail_wit_2_1
  left
  intro plain s out retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  have hpre := PreH5
  obtain ⟨_,_,address,protocol,domain,context,hp,hd,hc,he,ha⟩ := PreH5
  have hp' : protocol=[104,116,116,112] := by
    rcases hp with hp | hp
    · exact hp
    · rw [he,hp] at PreH1
      change (102:Int)=104 at PreH1
      omega
  have hprefix : sublist 0 4 plain = [104,116,116,112] := by
    rw [he,hp']
    simp only [List.append_assoc]
    exact sublist_app_exact1 [104,116,116,112] (domain++([114,117]++context))
  have hm := marker_facts protocol domain context
  rw [← he,hp'] at hm
  change Znth (4+Zlength domain) plain 0=114 ∧ Znth (4+Zlength domain+1) plain 0=117 at hm
  have hlen : Zlength plain=4+Zlength domain+2+Zlength context := by
    rw [he,hp']
    simp only [Zlength_app,Zlength_cons,Zlength_nil]
    omega
  have hc0 := Zlength_nonneg context
  have hd0 := hd.1
  subst retval
  intro state hh
  exact ⟨(4+Zlength domain),rfl,PreH3,PreH4,hpre,rfl,hprefix,(by change (4:Nat)+1≤4+1; decide),(show 4+1≤4+Zlength domain from by omega),by
    change 4+Zlength domain+1<Zlength plain
    omega,hm.1,hm.2,rfl,rfl,hh⟩

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=

  (
forall (plain : (List Int)) (s : Int) (out : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  ( SimpleC.stdlib.string_lib.store_string  s plain)
  ** (naive_C_Rules.CharArray.undef_full out 72)
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (3 = 3) ” &&
  “ (((@sublist Int) ((0 : Int)) (3) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((3 + 1) <= (3 + 1)) ” &&
  “ ((3 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ” &&
  “ ((-1) = (-1)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (naive_C_Rules.CharArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.CharArray.undef_full out 72)
) ∨
(
forall (plain : (List Int)) (s : Int) (retval : Int) ,
forall (PreH1 : ((Znth (0 : Int) ( SimpleC.stdlib.string_lib.c_string  (plain)) (0 : Int)) ≠ 104)) (PreH2 : (retval = ( SimpleC.stdlib.string_lib.string_length  (plain)))) (PreH3 : (1 <= ((@Zlength Int) (plain)))) (PreH4 : (((@Zlength Int) (plain)) <= 50)) (PreH5 : (Pre plain)) (PreH6 : ( SimpleC.stdlib.string_lib.valid_string  plain)) (PreH7 : (( SimpleC.stdlib.string_lib.string_length  (plain)) = ((@Zlength Int) (plain)))) (PreH8 : (( SimpleC.stdlib.string_lib.string_length  (plain)) < INT_MAX)) ,
  (naive_C_Rules.CharArray.full s (( SimpleC.stdlib.string_lib.string_length  (plain)) + 1) ( SimpleC.stdlib.string_lib.c_string  (plain)))
|--
  EX marker : Int,
  “ (retval = ((@Zlength Int) (plain))) ” &&
  “ (1 <= retval) ” &&
  “ (retval <= 50) ” &&
  “ (Pre plain) ” &&
  “ (((@sublist Int) ((0 : Int)) (3) (plain)) = (102 :: (116 :: (112 :: (@List.nil Int))))) ” &&
  “ ((3 + 1) <= (3 + 1)) ” &&
  “ ((3 + 1) <= marker) ” &&
  “ ((marker + 1) < retval) ” &&
  “ ((Znth marker plain (0 : Int)) = 114) ” &&
  “ ((Znth (marker + 1) plain (0 : Int)) = 117) ”
  &&  (naive_C_Rules.CharArray.full s (retval + 1) (plain ++ ((0 : Int) :: (@List.nil Int))))
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_2_2 := by
  change canonical_solver_entail_wit_2_2
  unfold canonical_solver_entail_wit_2_2
  left
  intro plain s out retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  have hpre := PreH5
  obtain ⟨_,_,address,protocol,domain,context,hp,hd,hc,he,ha⟩ := PreH5
  have hp' : protocol=[102,116,112] := by
    rcases hp with hp | hp
    · rw [he,hp] at PreH1
      exact False.elim (PreH1 rfl)
    · exact hp
  have hprefix : sublist 0 3 plain = [102,116,112] := by
    rw [he,hp']
    simp only [List.append_assoc]
    exact sublist_app_exact1 [102,116,112] (domain++([114,117]++context))
  have hm := marker_facts protocol domain context
  rw [← he,hp'] at hm
  change Znth (3+Zlength domain) plain 0=114 ∧ Znth (3+Zlength domain+1) plain 0=117 at hm
  have hlen : Zlength plain=3+Zlength domain+2+Zlength context := by
    rw [he,hp']
    simp only [Zlength_app,Zlength_cons,Zlength_nil]
    omega
  have hc0 := Zlength_nonneg context
  have hd0 := hd.1
  subst retval
  intro state hh
  exact ⟨(3+Zlength domain),rfl,PreH3,PreH4,hpre,rfl,hprefix,(by change (3:Nat)+1≤3+1; decide),(show 3+1≤3+Zlength domain from by omega),by
    change 3+Zlength domain+1<Zlength plain
    omega,hm.1,hm.2,rfl,rfl,hh⟩



theorem proof_of_solver_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_3_1 := by
  left
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  have hz1 : Znth (i+1) (plain++[0]) 0 = Znth (i+1) plain 0 := c_string_Znth_inside plain (i+1) 0 (by change 0 ≤ i+1 ∧ i+1 < Zlength plain; omega)
  rw [hz] at PreH2
  rw [hz1] at PreH1
  entailer!

theorem proof_of_solver_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_3_2 := by
  left
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  have hz1 : Znth (i+1) (plain++[0]) 0 = Znth (i+1) plain 0 := c_string_Znth_inside plain (i+1) 0 (by change 0 ≤ i+1 ∧ i+1 < Zlength plain; omega)
  rw [hz] at PreH2
  rw [hz1] at PreH1
  entailer!

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_4_1 := by
  left
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  rw [hz] at PreH1
  have hn : i ≠ marker := by
    intro he
    subst i
    exact PreH1 PreH12
  Exists marker
  entailer!

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_4_2 := by
  left
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  rw [hz] at PreH1
  have hn : i ≠ marker := by
    intro he
    subst i
    exact PreH1 PreH12
  Exists marker
  entailer!

theorem proof_of_solver_entail_wit_4_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_4_3 := by
  left
  pre_process
  have hz : Znth (i+1) (plain++[0]) 0 = Znth (i+1) plain 0 := c_string_Znth_inside plain (i+1) 0 (by change 0 ≤ (i+1) ∧ (i+1) < Zlength plain; omega)
  rw [hz] at PreH1
  have hn : i ≠ marker := by
    intro he
    subst i
    exact PreH1 PreH14
  Exists marker
  entailer!

theorem proof_of_solver_entail_wit_4_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_4_4 := by
  left
  pre_process
  have hz : Znth (i+1) (plain++[0]) 0 = Znth (i+1) plain 0 := c_string_Znth_inside plain (i+1) 0 (by change 0 ≤ (i+1) ∧ (i+1) < Zlength plain; omega)
  rw [hz] at PreH1
  have hn : i ≠ marker := by
    intro he
    subst i
    exact PreH1 PreH14
  Exists marker
  entailer!



theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_6_1 := by
  right
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  have he : sublist 0 (i+1) plain = sublist 0 i plain ++ [Znth i plain 0] := by
    rw [sublist_split 0 (i+1) i plain (by omega) (by omega),sublist_single 0 i plain (by omega)]
  simp only [hz,he,List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_6_2 := by
  right
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  have he : sublist 0 (i+1) plain = sublist 0 i plain ++ [Znth i plain 0] := by
    rw [sublist_split 0 (i+1) i plain (by omega) (by omega),sublist_single 0 i plain (by omega)]
  simp only [hz,he,List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_7_1 := by
  right
  pre_process
  have hi : i=p := by omega
  subst i p k
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_7_2 := by
  right
  pre_process
  have hi : i=p := by omega
  subst i p k
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_8_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_8_1 := by
  right
  pre_process
  rw [Zsublist_nil plain 3 3 (by omega)]
  simp only [List.append_nil]
  entailer!

theorem proof_of_solver_entail_wit_8_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_8_2 := by
  right
  pre_process
  rw [Zsublist_nil plain 4 4 (by omega)]
  simp only [List.append_nil]
  entailer!

theorem proof_of_solver_entail_wit_9_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_9_1 := by
  right
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  have he : sublist 3 (i+1) plain = sublist 3 i plain ++ [Znth i plain 0] := by
    rw [sublist_split 3 (i+1) i plain (by omega) (by omega),sublist_single 0 i plain (by omega)]
  simp only [hz,he,List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_9_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_9_2 := by
  right
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  have he : sublist 4 (i+1) plain = sublist 4 i plain ++ [Znth i plain 0] := by
    rw [sublist_split 4 (i+1) i plain (by omega) (by omega),sublist_single 0 i plain (by omega)]
  simp only [hz,he,List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_10_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_10_1 := by
  right
  pre_process
  have hi : i=ru := by omega
  subst i
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_10_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_10_2 := by
  right
  pre_process
  have hi : i=ru := by omega
  subst i
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_11_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_11_1 := by
  right
  pre_process
  rw [Zsublist_nil plain (ru+2) (ru+2) (by omega)]
  simp only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_11_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_11_2 := by
  right
  pre_process
  rw [Zsublist_nil plain (ru+2) (ru+2) (by omega)]
  simp only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_12_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_12_1 := by
  right
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  have he : sublist (ru+2) (i+1) plain = sublist (ru+2) i plain ++ [Znth i plain 0] := by
    rw [sublist_split (ru+2) (i+1) i plain (by omega) (by omega),sublist_single 0 i plain (by omega)]
  simp only [hz,he,List.append_assoc,List.cons_append,List.nil_append]
  entailer!

theorem proof_of_solver_entail_wit_12_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_12_2 := by
  right
  pre_process
  have hz : Znth i (plain++[0]) 0 = Znth i plain 0 := c_string_Znth_inside plain i 0 (by change 0 ≤ i ∧ i < Zlength plain; omega)
  have he : sublist (ru+2) (i+1) plain = sublist (ru+2) i plain ++ [Znth i plain 0] := by
    rw [sublist_split (ru+2) (i+1) i plain (by omega) (by omega),sublist_single 0 i plain (by omega)]
  simp only [hz,he,List.append_assoc,List.cons_append,List.nil_append]
  entailer!



private theorem lowercase_sublist (plain : List Int) (lo hi : Int)
    (hl : Forall (fun c => 97≤c ∧ c≤122) plain) (hlo : 0≤lo) (hhi : hi≤Zlength plain)
    (hp : lo<hi) : LowercaseNonempty (sublist lo hi plain) := by
  constructor
  · have he : Zlength (sublist lo hi plain)=hi-lo := ListLib.Zlength_sublist lo hi plain ⟨hlo,by omega⟩ hhi
    omega
  · exact Forall_skipn__final_semantic _ _ _ (Forall_firstn__final_semantic _ _ _ hl)

private theorem split_marker (plain : List Int) (p ru n : Int)
    (hn : n=Zlength plain) (hp : 0≤p) (hpr : p≤ru) (hrn : ru+2≤n)
    (hr : Znth ru plain 0=114) (hu : Znth (ru+1) plain 0=117) :
    plain=sublist 0 p plain++sublist p ru plain++[114,117]++sublist (ru+2) n plain := by
  have he := sublist_self plain n hn
  rw [sublist_split 0 n p plain (by omega) (by omega),
    sublist_split p n ru plain (by omega) (by omega),
    sublist_split ru n (ru+1) plain (by omega) (by omega),
    sublist_split (ru+1) n (ru+2) plain (by omega) (by omega),
    sublist_single 0 ru plain (by omega)] at he
  have hs : sublist (ru+1) (ru+2) plain=[Znth (ru+1) plain 0] := by
    simpa only [Int.add_assoc] using sublist_single 0 (ru+1) plain (by omega)
  rw [hs,hr,hu] at he
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using he.symm

theorem proof_of_solver_entail_wit_13_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_13_1 := by
  right
  pre_process
  subst p
  have hl := PreH5.2.1
  have hi : i=Zlength plain := by omega
  have hd := lowercase_sublist plain 3 ru hl (by omega) (by omega) (by omega)
  have he := split_marker plain 3 ru i (by omega) (by omega) (by omega) (by omega) PreH10 PreH11
  have hc := lowercase_sublist plain (ru+2) i hl (by omega) (by omega) (by omega)
  have hs := restored_address_with_context__final_semantic plain (sublist 0 3 plain) (sublist 3 ru plain) (sublist (ru+2) i plain) (Or.inr PreH7) hd hc he
  have hlp : Zlength (sublist 0 3 plain)=3 := by
    have h := ListLib.Zlength_sublist 0 3 plain ⟨by omega,by omega⟩ (by change 3≤Zlength plain;omega)
    exact h
  have hld : Zlength (sublist 3 ru plain)=ru-3 := ListLib.Zlength_sublist 3 ru plain ⟨by omega,by omega⟩ (by change ru≤Zlength plain;omega)
  have hlc : Zlength (sublist (ru+2) i plain)=i-(ru+2) := ListLib.Zlength_sublist (ru+2) i plain ⟨by omega,by omega⟩ (by change i≤Zlength plain;omega)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hs
  change Spec plain _ at hs
  simp only [Zlength_app,Zlength_cons,Zlength_nil,hlp,hld,hlc]
  entailer!

theorem proof_of_solver_entail_wit_13_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_13_2 := by
  right
  pre_process
  subst p
  have hl := PreH5.2.1
  have hi : i=Zlength plain := by omega
  have hd := lowercase_sublist plain 4 ru hl (by omega) (by omega) (by omega)
  have he := split_marker plain 4 ru i (by omega) (by omega) (by omega) (by omega) PreH10 PreH11
  have hc := lowercase_sublist plain (ru+2) i hl (by omega) (by omega) (by omega)
  have hs := restored_address_with_context__final_semantic plain (sublist 0 4 plain) (sublist 4 ru plain) (sublist (ru+2) i plain) (Or.inl PreH7) hd hc he
  have hlp : Zlength (sublist 0 4 plain)=4 := by
    have h := ListLib.Zlength_sublist 0 4 plain ⟨by omega,by omega⟩ (by change 4≤Zlength plain;omega)
    exact h
  have hld : Zlength (sublist 4 ru plain)=ru-4 := ListLib.Zlength_sublist 4 ru plain ⟨by omega,by omega⟩ (by change ru≤Zlength plain;omega)
  have hlc : Zlength (sublist (ru+2) i plain)=i-(ru+2) := ListLib.Zlength_sublist (ru+2) i plain ⟨by omega,by omega⟩ (by change i≤Zlength plain;omega)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hs
  change Spec plain _ at hs
  simp only [Zlength_app,Zlength_cons,Zlength_nil,hlp,hld,hlc]
  entailer!

theorem proof_of_solver_entail_wit_13_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_13_3 := by
  right
  pre_process
  subst p
  have hl := PreH5.2.1
  have hi : n=ru+2 := by omega
  have hd := lowercase_sublist plain 3 ru hl (by omega) (by omega) (by omega)
  have he := split_marker plain 3 ru n (by omega) (by omega) (by omega) (by omega) PreH10 PreH11
  rw [hi,Zsublist_nil plain (ru+2) (ru+2) (by omega),List.append_nil] at he
  have hs := restored_address_without_context__final_semantic plain (sublist 0 3 plain) (sublist 3 ru plain) (Or.inr PreH7) hd he
  have hlp : Zlength (sublist 0 3 plain)=3 := by
    have h := ListLib.Zlength_sublist 0 3 plain ⟨by omega,by omega⟩ (by change 3≤Zlength plain;omega)
    exact h
  have hld : Zlength (sublist 3 ru plain)=ru-3 := ListLib.Zlength_sublist 3 ru plain ⟨by omega,by omega⟩ (by change ru≤Zlength plain;omega)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hs
  change Spec plain _ at hs
  simp only [Zlength_app,Zlength_cons,Zlength_nil,hlp,hld]
  entailer!

theorem proof_of_solver_entail_wit_13_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_goal.solver_entail_wit_13_4 := by
  right
  pre_process
  subst p
  have hl := PreH5.2.1
  have hi : n=ru+2 := by omega
  have hd := lowercase_sublist plain 4 ru hl (by omega) (by omega) (by omega)
  have he := split_marker plain 4 ru n (by omega) (by omega) (by omega) (by omega) PreH10 PreH11
  rw [hi,Zsublist_nil plain (ru+2) (ru+2) (by omega),List.append_nil] at he
  have hs := restored_address_without_context__final_semantic plain (sublist 0 4 plain) (sublist 4 ru plain) (Or.inl PreH7) hd he
  have hlp : Zlength (sublist 0 4 plain)=4 := by
    have h := ListLib.Zlength_sublist 0 4 plain ⟨by omega,by omega⟩ (by change 4≤Zlength plain;omega)
    exact h
  have hld : Zlength (sublist 4 ru plain)=ru-4 := ListLib.Zlength_sublist 4 ru plain ⟨by omega,by omega⟩ (by change ru≤Zlength plain;omega)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hs
  change Spec plain _ at hs
  simp only [Zlength_app,Zlength_cons,Zlength_nil,hlp,hld]
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_proof_manual
