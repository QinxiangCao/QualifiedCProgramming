import SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_proof

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance array2_extStrategyProofSacContext : SacContext := { CRules := naive_C_Rules }


private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }

private theorem mixed_def_val (row : List (Option Int)) (j : Int)
    (h : Array2.mixed_def row j) : Znth j row none = some (Array2.mixed_val row j) := by
  obtain ⟨v, hv⟩ := h
  simp only [Array2.mixed_val, hv, Option.getD_some]

private theorem mapped_rows {A B : Type} (f : A → B)
    (storeA : Int → Int → A → SacContext.rules.expr)
    (storeB : Int → Int → B → SacContext.rules.expr)
    (h : ∀ x i a, storeB x i (f a) |-- storeA x i a)
    (p lo hi : Int) (rows : List A) :
    store_array_rec SacContext.rules storeB p lo hi (rows.map f) |--
      store_array_rec SacContext.rules storeA p lo hi rows := by
  induction rows generalizing lo with
  | nil =>
    simp only [List.map_nil, store_array_rec]
    entailer!
  | cons row rows ih =>
    exact naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (h p lo row) (ih (lo+1))

private theorem int_mixed_to_full (p n m : Int) (rows : List (List Int)) :
    proofRules.IntArray2.mixed_full p n m (Array2.some_rows rows) |--
      proofRules.IntArray2.full p n m rows := by
  apply mapped_rows (List.map Option.some)
  intro x i row
  exact proofRules.IntArray.mixed_full_to_full (proofRules.IntArray2.row_addr x m i) m row

private theorem char_mixed_to_full (p n m : Int) (rows : List (List Int)) :
    proofRules.CharArray2.mixed_full p n m (Array2.some_rows rows) |--
      proofRules.CharArray2.full p n m rows := by
  apply mapped_rows (List.map Option.some)
  intro x i row
  exact proofRules.CharArray.mixed_full_to_full (proofRules.CharArray2.row_addr x m i) m row

theorem array2_ext_strategy1_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy1
  pre_process_default
  pureIntros
  subst_vars
  prop_apply (proofRules.IntArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.IntArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.IntArray.mixed_full (p+i*m*sizeof(INT)) m (Znth i rows __default_app1_app1_Z) ** proofRules.IntArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.IntArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(INT)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  entailer!
  Intros_r v
  wand_elim
  pre_process_default
  rename_i hv hd
  subst v
  rw [mixed_def_val _ _ hd]
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA]
  cancel
  exact fun _ h => h

theorem array2_ext_strategy2_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy2
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+(i*m+j)*sizeof(INT) = p+i*m*sizeof(INT)+j*sizeof(INT) := by ring
  rw [haddr]
  prop_apply (proofRules.IntArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.IntArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.IntArray.mixed_full (p+i*m*sizeof(INT)) m (Znth i rows __default_app1_app1_Z) ** proofRules.IntArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.IntArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(INT)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  entailer!
  Intros_r v
  wand_elim
  pre_process_default
  rename_i hv hd
  subst v
  rw [mixed_def_val _ _ hd]
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA]
  cancel
  exact fun _ h => h

theorem array2_ext_strategy3_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy3
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(INT)*m) = p+i*m*sizeof(INT) := by ring
  rw [haddr]
  prop_apply (proofRules.IntArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.IntArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.IntArray.mixed_full (p+i*m*sizeof(INT)) m (Znth i rows __default_app1_app1_Z) ** proofRules.IntArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.IntArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(INT)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  entailer!
  Intros_r v
  wand_elim
  pre_process_default
  rename_i hv hd
  subst v
  rw [mixed_def_val _ _ hd]
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA]
  cancel
  exact fun _ h => h

theorem array2_ext_strategy4_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy4
  pre_process_default
  pureIntros
  subst_vars
  prop_apply (proofRules.IntArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.IntArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.IntArray.mixed_full (p+i*m*sizeof(INT)) m (Znth i rows __default_app1_app1_Z) ** proofRules.IntArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.IntArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(INT)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  sep_apply (proofRules.IntArray.mixedstoreA_to_undefstoreA (p+i*m*sizeof(INT)) j (Znth j (Znth i rows __default_app1_app1_Z) none))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy5_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy5
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+(i*m+j)*sizeof(INT) = p+i*m*sizeof(INT)+j*sizeof(INT) := by ring
  rw [haddr]
  prop_apply (proofRules.IntArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.IntArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.IntArray.mixed_full (p+i*m*sizeof(INT)) m (Znth i rows __default_app1_app1_Z) ** proofRules.IntArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.IntArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(INT)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  sep_apply (proofRules.IntArray.mixedstoreA_to_undefstoreA (p+i*m*sizeof(INT)) j (Znth j (Znth i rows __default_app1_app1_Z) none))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy6_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy6
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(INT)*m) = p+i*m*sizeof(INT) := by ring
  rw [haddr]
  prop_apply (proofRules.IntArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.IntArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.IntArray.mixed_full (p+i*m*sizeof(INT)) m (Znth i rows __default_app1_app1_Z) ** proofRules.IntArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.IntArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(INT)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  sep_apply (proofRules.IntArray.mixedstoreA_to_undefstoreA (p+i*m*sizeof(INT)) j (Znth j (Znth i rows __default_app1_app1_Z) none))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy7_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy7
  pre_process_default
  pureIntros
  subst_vars
  unfold Array2.replace_mixed_row
  have hmerge := proofRules.IntArray2.mixed_missing_i_merge_to_mixed_full p i n m rows row (by omega)
  change (proofRules.IntArray.mixed_full (p+i*m*sizeof(INT)) m row ** proofRules.IntArray2.mixed_missing_i p i 0 n m rows) |-- proofRules.IntArray2.mixed_full p n m (replace_Znth i row rows) at hmerge
  sep_apply hmerge
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy8_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy8
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(INT)*m) = p+i*m*sizeof(INT) := by ring
  rw [haddr]
  unfold Array2.replace_mixed_row
  have hmerge := proofRules.IntArray2.mixed_missing_i_merge_to_mixed_full p i n m rows row (by omega)
  change (proofRules.IntArray.mixed_full (p+i*m*sizeof(INT)) m row ** proofRules.IntArray2.mixed_missing_i p i 0 n m rows) |-- proofRules.IntArray2.mixed_full p n m (replace_Znth i row rows) at hmerge
  sep_apply hmerge
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy9_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy9
  pre_process_default
  pureIntros
  subst_vars
  unfold Array2.replace_mixed_row
  have hmerge := proofRules.IntArray2.mixed_missing_i_merge_to_mixed_full p i n m rows row (by omega)
  change (proofRules.IntArray.mixed_full (p+i*m*sizeof(INT)) m row ** proofRules.IntArray2.mixed_missing_i p i 0 n m rows) |-- proofRules.IntArray2.mixed_full p n m (replace_Znth i row rows) at hmerge
  sep_apply hmerge
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy10_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy10 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy10
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.IntArray2.undef_full_split_to_undef_missing_i p i n m (by omega))
  change (proofRules.IntArray.undef_full (p+i*m*sizeof(INT)) m ** proofRules.IntArray2.undef_missing_i p i 0 n m) |-- _
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy11_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy11 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy11
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.IntArray2.undef_full_split_to_undef_missing_i p i n m (by omega))
  change (proofRules.IntArray.undef_full (p+i*m*sizeof(INT)) m ** proofRules.IntArray2.undef_missing_i p i 0 n m) |-- _
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy12_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy12 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy12
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(INT)*m) = p+i*m*sizeof(INT) := by ring
  rw [haddr]
  sep_apply (proofRules.IntArray2.undef_full_split_to_undef_missing_i p i n m (by omega))
  change (proofRules.IntArray.undef_full (p+i*m*sizeof(INT)) m ** proofRules.IntArray2.undef_missing_i p i 0 n m) |-- _
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy13_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy13 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy13
  pre_process_default
  pureIntros
  subst_vars
  entailer!
  exact int_mixed_to_full p n m _

theorem array2_ext_strategy14_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy14 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy14
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.IntArray2.mixed_full_to_undef_full p n m rows)
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy15_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy15 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy15
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.IntArray2.full_to_undef_full p n m rows)
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy16_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy16 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy16
  pre_process_default
  pureIntros
  subst_vars
  unfold Array2.replace_row
  have hmerge := proofRules.CharArray2.missing_i_merge_to_full p i n m rows row (by omega)
  change (proofRules.CharArray.full (p+i*m*sizeof(CHAR)) m row ** proofRules.CharArray2.missing_i p i 0 n m rows) |-- proofRules.CharArray2.full p n m (replace_Znth i row rows) at hmerge
  sep_apply hmerge
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy17_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy17 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy17
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(CHAR)*m) = p+i*m*sizeof(CHAR) := by ring
  rw [haddr]
  unfold Array2.replace_row
  have hmerge := proofRules.CharArray2.missing_i_merge_to_full p i n m rows row (by omega)
  change (proofRules.CharArray.full (p+i*m*sizeof(CHAR)) m row ** proofRules.CharArray2.missing_i p i 0 n m rows) |-- proofRules.CharArray2.full p n m (replace_Znth i row rows) at hmerge
  sep_apply hmerge
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy18_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy18 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy18
  pre_process_default
  pureIntros
  subst_vars
  unfold Array2.replace_row
  have hmerge := proofRules.CharArray2.missing_i_merge_to_full p i n m rows row (by omega)
  change (proofRules.CharArray.full (p+i*m*sizeof(CHAR)) m row ** proofRules.CharArray2.missing_i p i 0 n m rows) |-- proofRules.CharArray2.full p n m (replace_Znth i row rows) at hmerge
  sep_apply hmerge
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy19_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy19 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy19
  pre_process_default
  pureIntros
  subst_vars
  prop_apply (proofRules.CharArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.CharArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.CharArray.mixed_full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_app1_Z) ** proofRules.CharArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.CharArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(CHAR)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  entailer!
  Intros_r v
  wand_elim
  pre_process_default
  rename_i hv hd
  subst v
  rw [mixed_def_val _ _ hd]
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA]
  cancel
  exact fun _ h => h

theorem array2_ext_strategy20_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy20 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy20
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+(i*m+j)*sizeof(CHAR) = p+i*m*sizeof(CHAR)+j*sizeof(CHAR) := by ring
  rw [haddr]
  prop_apply (proofRules.CharArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.CharArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.CharArray.mixed_full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_app1_Z) ** proofRules.CharArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.CharArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(CHAR)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  entailer!
  Intros_r v
  wand_elim
  pre_process_default
  rename_i hv hd
  subst v
  rw [mixed_def_val _ _ hd]
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA]
  cancel
  exact fun _ h => h

theorem array2_ext_strategy21_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy21 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy21
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(CHAR)*m) = p+i*m*sizeof(CHAR) := by ring
  rw [haddr]
  prop_apply (proofRules.CharArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.CharArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.CharArray.mixed_full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_app1_Z) ** proofRules.CharArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.CharArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(CHAR)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  entailer!
  Intros_r v
  wand_elim
  pre_process_default
  rename_i hv hd
  subst v
  rw [mixed_def_val _ _ hd]
  simp only [SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.mixedstoreA]
  cancel
  exact fun _ h => h

theorem array2_ext_strategy22_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy22 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy22
  pre_process_default
  pureIntros
  subst_vars
  prop_apply (proofRules.CharArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.CharArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.CharArray.mixed_full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_app1_Z) ** proofRules.CharArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.CharArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(CHAR)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  sep_apply (proofRules.CharArray.mixedstoreA_to_undefstoreA (p+i*m*sizeof(CHAR)) j (Znth j (Znth i rows __default_app1_app1_Z) none))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy23_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy23 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy23
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+(i*m+j)*sizeof(CHAR) = p+i*m*sizeof(CHAR)+j*sizeof(CHAR) := by ring
  rw [haddr]
  prop_apply (proofRules.CharArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.CharArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.CharArray.mixed_full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_app1_Z) ** proofRules.CharArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.CharArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(CHAR)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  sep_apply (proofRules.CharArray.mixedstoreA_to_undefstoreA (p+i*m*sizeof(CHAR)) j (Znth j (Znth i rows __default_app1_app1_Z) none))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy24_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy24 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy24
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(CHAR)*m) = p+i*m*sizeof(CHAR) := by ring
  rw [haddr]
  prop_apply (proofRules.CharArray2.mixed_full_Zlength p n m rows)
  pureIntros
  have hz := Znth_indep rows i [] __default_app1_app1_Z (by omega)
  sep_apply (proofRules.CharArray2.mixed_full_split_to_mixed_missing_i p i n m rows (by omega))
  rw [hz]
  change (proofRules.CharArray.mixed_full (p+i*m*sizeof(CHAR)) m (Znth i rows __default_app1_app1_Z) ** proofRules.CharArray2.mixed_missing_i p i 0 n m rows) |-- _
  sep_apply (proofRules.CharArray.mixed_full_split_to_mixed_missing_i (p+i*m*sizeof(CHAR)) j m (Znth i rows __default_app1_app1_Z) none (by omega))
  sep_apply (proofRules.CharArray.mixedstoreA_to_undefstoreA (p+i*m*sizeof(CHAR)) j (Znth j (Znth i rows __default_app1_app1_Z) none))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy25_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy25 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy25
  pre_process_default
  pureIntros
  subst_vars
  unfold Array2.replace_mixed_row
  have hmerge := proofRules.CharArray2.mixed_missing_i_merge_to_mixed_full p i n m rows row (by omega)
  change (proofRules.CharArray.mixed_full (p+i*m*sizeof(CHAR)) m row ** proofRules.CharArray2.mixed_missing_i p i 0 n m rows) |-- proofRules.CharArray2.mixed_full p n m (replace_Znth i row rows) at hmerge
  sep_apply hmerge
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy26_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy26 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy26
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(CHAR)*m) = p+i*m*sizeof(CHAR) := by ring
  rw [haddr]
  unfold Array2.replace_mixed_row
  have hmerge := proofRules.CharArray2.mixed_missing_i_merge_to_mixed_full p i n m rows row (by omega)
  change (proofRules.CharArray.mixed_full (p+i*m*sizeof(CHAR)) m row ** proofRules.CharArray2.mixed_missing_i p i 0 n m rows) |-- proofRules.CharArray2.mixed_full p n m (replace_Znth i row rows) at hmerge
  sep_apply hmerge
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy27_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy27 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy27
  pre_process_default
  pureIntros
  subst_vars
  unfold Array2.replace_mixed_row
  have hmerge := proofRules.CharArray2.mixed_missing_i_merge_to_mixed_full p i n m rows row (by omega)
  change (proofRules.CharArray.mixed_full (p+i*m*sizeof(CHAR)) m row ** proofRules.CharArray2.mixed_missing_i p i 0 n m rows) |-- proofRules.CharArray2.mixed_full p n m (replace_Znth i row rows) at hmerge
  sep_apply hmerge
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy28_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy28 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy28
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.CharArray2.undef_full_split_to_undef_missing_i p i n m (by omega))
  change (proofRules.CharArray.undef_full (p+i*m*sizeof(CHAR)) m ** proofRules.CharArray2.undef_missing_i p i 0 n m) |-- _
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy29_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy29 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy29
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.CharArray2.undef_full_split_to_undef_missing_i p i n m (by omega))
  change (proofRules.CharArray.undef_full (p+i*m*sizeof(CHAR)) m ** proofRules.CharArray2.undef_missing_i p i 0 n m) |-- _
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy30_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy30 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy30
  pre_process_default
  pureIntros
  subst_vars
  have haddr : p+i*(sizeof(CHAR)*m) = p+i*m*sizeof(CHAR) := by ring
  rw [haddr]
  sep_apply (proofRules.CharArray2.undef_full_split_to_undef_missing_i p i n m (by omega))
  change (proofRules.CharArray.undef_full (p+i*m*sizeof(CHAR)) m ** proofRules.CharArray2.undef_missing_i p i 0 n m) |-- _
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy31_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy31 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy31
  pre_process_default
  pureIntros
  subst_vars
  entailer!
  exact char_mixed_to_full p n m _

theorem array2_ext_strategy32_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy32 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy32
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.CharArray2.mixed_full_to_undef_full p n m rows)
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

theorem array2_ext_strategy33_correctness : SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy33 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_goal.array2_ext_strategy33
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (proofRules.CharArray2.full_to_undef_full p n m rows)
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!)
  all_goals (try exact fun _ h => h)

end SimpleC.EE.LLM_bench.Codeforces.array2_ext_strategy_proof
