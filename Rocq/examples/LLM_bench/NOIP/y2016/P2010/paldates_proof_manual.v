Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2010 Require Import paldates_goal.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2010 Require Import paldates_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2010.paldates_lib.
Local Open Scope sac.

Lemma proof_of_reverse_year_safety_wit_1_split_goal_1 : reverse_year_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_1_split_goal_2 : reverse_year_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_1 : reverse_year_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_year_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_reverse_year_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_reverse_year_safety_wit_3_split_goal_1 : reverse_year_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_3_split_goal_2 : reverse_year_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_3 : reverse_year_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_year_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_reverse_year_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_reverse_year_safety_wit_4_split_goal_1 : reverse_year_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_4_split_goal_2 : reverse_year_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_4 : reverse_year_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_year_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_reverse_year_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_reverse_year_safety_wit_7_split_goal_1 : reverse_year_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_7_split_goal_2 : reverse_year_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_7 : reverse_year_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_year_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_reverse_year_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_reverse_year_safety_wit_8_split_goal_1 : reverse_year_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_8_split_goal_2 : reverse_year_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_8 : reverse_year_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_year_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_reverse_year_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_reverse_year_safety_wit_11_split_goal_1 : reverse_year_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_11_split_goal_2 : reverse_year_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (year_digit_bounds__reverse_safety year ltac:(lia)).
  lia.
Qed.

Lemma proof_of_reverse_year_safety_wit_11 : reverse_year_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_year_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_reverse_year_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_reverse_year_return_wit_1_split_goal_1 : reverse_year_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply (proj1 (reverse_digits__reverse_spec year ltac:(lia))).
Qed.

Lemma proof_of_reverse_year_return_wit_1_split_goal_2 : reverse_year_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (reverse_digits__reverse_spec year ltac:(lia)) as Hrev.
  exact (proj2 (proj2 Hrev)).
Qed.

Lemma proof_of_reverse_year_return_wit_1_split_goal_3 : reverse_year_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (reverse_digits__reverse_spec year ltac:(lia)) as Hrev.
  exact (proj1 (proj2 Hrev)).
Qed.

Lemma proof_of_reverse_year_return_wit_1 : reverse_year_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_reverse_year_return_wit_1_split_goal_1.
  - Goal_apply proof_of_reverse_year_return_wit_1_split_goal_2.
  - Goal_apply proof_of_reverse_year_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_days_in_month_return_wit_1_split_goal_1 : days_in_month_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MonthDays.
  repeat match goal with
  | |- context [SumLib.Sum.prop_dec ?P] => destruct (SumLib.Sum.prop_dec P)
  end; intuition congruence.
Qed.

Lemma proof_of_days_in_month_return_wit_1 : days_in_month_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_days_in_month_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_days_in_month_return_wit_2_split_goal_1 : days_in_month_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MonthDays.
  repeat match goal with
  | |- context [SumLib.Sum.prop_dec ?P] => destruct (SumLib.Sum.prop_dec P)
  end; intuition congruence.
Qed.

Lemma proof_of_days_in_month_return_wit_2 : days_in_month_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_days_in_month_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_days_in_month_return_wit_3_split_goal_1 : days_in_month_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MonthDays.
  repeat match goal with
  | |- context [SumLib.Sum.prop_dec ?P] => destruct (SumLib.Sum.prop_dec P)
  end; intuition congruence.
Qed.

Lemma proof_of_days_in_month_return_wit_3 : days_in_month_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_days_in_month_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_days_in_month_return_wit_4_split_goal_1 : days_in_month_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MonthDays.
  repeat match goal with
  | |- context [SumLib.Sum.prop_dec ?P] => destruct (SumLib.Sum.prop_dec P)
  end; intuition congruence.
Qed.

Lemma proof_of_days_in_month_return_wit_4 : days_in_month_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_days_in_month_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_days_in_month_return_wit_5_split_goal_1 : days_in_month_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MonthDays.
  repeat match goal with
  | |- context [SumLib.Sum.prop_dec ?P] => destruct (SumLib.Sum.prop_dec P)
  end; intuition congruence.
Qed.

Lemma proof_of_days_in_month_return_wit_5 : days_in_month_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_days_in_month_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_days_in_month_return_wit_6_split_goal_1 : days_in_month_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnot : ~ GregorianLeapYear year).
  { rewrite leap_remainders__leap_calendar. tauto. }
  unfold MonthDays.
  destruct (SumLib.Sum.prop_dec (2 = 2)); [|contradiction].
  destruct (SumLib.Sum.prop_dec (GregorianLeapYear year)); [contradiction|reflexivity].
Qed.

Lemma proof_of_days_in_month_return_wit_6 : days_in_month_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_days_in_month_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_days_in_month_return_wit_7_split_goal_1 : days_in_month_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnot : ~ GregorianLeapYear year).
  { rewrite leap_remainders__leap_calendar. tauto. }
  unfold MonthDays.
  destruct (SumLib.Sum.prop_dec (2 = 2)); [|contradiction].
  destruct (SumLib.Sum.prop_dec (GregorianLeapYear year)); [contradiction|reflexivity].
Qed.

Lemma proof_of_days_in_month_return_wit_7 : days_in_month_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_days_in_month_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_days_in_month_return_wit_8_split_goal_1 : days_in_month_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hleap : GregorianLeapYear year).
  { rewrite leap_remainders__leap_calendar. tauto. }
  unfold MonthDays.
  destruct (SumLib.Sum.prop_dec (2 = 2)); [|contradiction].
  destruct (SumLib.Sum.prop_dec (GregorianLeapYear year)); [reflexivity|contradiction].
Qed.

Lemma proof_of_days_in_month_return_wit_8 : days_in_month_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_days_in_month_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_days_in_month_return_wit_9_split_goal_1 : days_in_month_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hleap : GregorianLeapYear year).
  { rewrite leap_remainders__leap_calendar. tauto. }
  unfold MonthDays.
  destruct (SumLib.Sum.prop_dec (2 = 2)); [|contradiction].
  destruct (SumLib.Sum.prop_dec (GregorianLeapYear year)); [reflexivity|contradiction].
Qed.

Lemma proof_of_days_in_month_return_wit_9 : days_in_month_return_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_days_in_month_return_wit_9_split_goal_1.
Qed.

Lemma proof_of_valid_month_day_return_wit_1_split_goal_1 : valid_month_day_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold MonthDayValid; lia).
Qed.

Lemma proof_of_valid_month_day_return_wit_1 : valid_month_day_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_valid_month_day_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_valid_month_day_return_wit_2_split_goal_1 : valid_month_day_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold MonthDayValid; lia).
Qed.

Lemma proof_of_valid_month_day_return_wit_2 : valid_month_day_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_valid_month_day_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_valid_month_day_return_wit_3_split_goal_1 : valid_month_day_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold MonthDayValid; lia).
Qed.

Lemma proof_of_valid_month_day_return_wit_3 : valid_month_day_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_valid_month_day_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_valid_month_day_return_wit_4_split_goal_1 : valid_month_day_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold MonthDayValid; lia).
Qed.

Lemma proof_of_valid_month_day_return_wit_4 : valid_month_day_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_valid_month_day_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_valid_month_day_return_wit_5_split_goal_1 : valid_month_day_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold MonthDayValid; lia).
Qed.

Lemma proof_of_valid_month_day_return_wit_5 : valid_month_day_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_valid_month_day_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_1_split_goal_1 : count_palindromic_dates_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  symmetry. apply initial_count_zero__count_boundaries.
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_1 : count_palindromic_dates_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_palindromic_dates_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_2_1_split_goal_1 : count_palindromic_dates_entail_wit_2_1_split_goal_1.
Proof.
  (* Build the exact pure fact before the stock auto phase, whose failed
     conversion of unequal finite counts would enumerate 90000000 integers. *)
  intros first last year count retval retval_2. intros.
  assert (Htarget : count+1 = PalindromicDateCount first last (year+1)).
  { repeat rewrite Z.quot_div_nonneg in * by lia.
    repeat rewrite Z.rem_mod_nonneg in * by lia.
    pose proof (paldate_count_step__year_transition first last year retval
      ltac:(lia) ltac:(lia) ltac:(assumption)) as Hstep.
    destruct (Sum.prop_dec (first <= 10000*year+retval <= last /\
      MonthDayValid year (retval/100) (retval mod 100))) as [Hin|Hout].
    - lia.
    - exfalso. apply Hout. split; [lia|tauto]. }
  clear -Htarget.
  LLM_pre_process ltac:(assumption).
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_2_1 : count_palindromic_dates_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_palindromic_dates_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_2_2_split_goal_1 : count_palindromic_dates_entail_wit_2_2_split_goal_1.
Proof.
  intros first last year count retval retval_2. intros.
  assert (Htarget : count = PalindromicDateCount first last (year+1)).
  { repeat rewrite Z.quot_div_nonneg in * by lia.
    repeat rewrite Z.rem_mod_nonneg in * by lia.
    pose proof (paldate_count_step__year_transition first last year retval
      ltac:(lia) ltac:(lia) ltac:(assumption)) as Hstep.
    destruct (Sum.prop_dec (first <= 10000*year+retval <= last /\
      MonthDayValid year (retval/100) (retval mod 100))) as [[Hin Hv]|Hout].
    - exfalso. tauto.
    - lia. }
  clear -Htarget.
  LLM_pre_process ltac:(assumption).
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_2_2 : count_palindromic_dates_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_palindromic_dates_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_2_3_split_goal_1 : count_palindromic_dates_entail_wit_2_3_split_goal_1.
Proof.
  intros first last year count retval. intros.
  assert (Htarget : count = PalindromicDateCount first last (year+1)).
  { pose proof (paldate_count_step__year_transition first last year retval
      ltac:(lia) ltac:(lia) ltac:(assumption)) as Hstep.
    destruct (Sum.prop_dec (first <= 10000*year+retval <= last /\
      MonthDayValid year (retval/100) (retval mod 100))) as [[Hin Hv]|Hout]; lia. }
  clear -Htarget.
  LLM_pre_process ltac:(assumption).
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_2_3 : count_palindromic_dates_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_palindromic_dates_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_2_4_split_goal_1 : count_palindromic_dates_entail_wit_2_4_split_goal_1.
Proof.
  intros first last year count retval. intros.
  assert (Htarget : count = PalindromicDateCount first last (year+1)).
  { pose proof (paldate_count_step__year_transition first last year retval
      ltac:(lia) ltac:(lia) ltac:(assumption)) as Hstep.
    destruct (Sum.prop_dec (first <= 10000*year+retval <= last /\
      MonthDayValid year (retval/100) (retval mod 100))) as [[Hin Hv]|Hout]; lia. }
  clear -Htarget.
  LLM_pre_process ltac:(assumption).
Qed.

Lemma proof_of_count_palindromic_dates_entail_wit_2_4 : count_palindromic_dates_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_palindromic_dates_entail_wit_2_4_split_goal_1.
Qed.

Lemma proof_of_count_palindromic_dates_return_wit_1_split_goal_1 : count_palindromic_dates_return_wit_1_split_goal_1.
Proof.
  intros first last year count PreH1 PreH2 PreH3 PreH4
    PreH5 PreH6 PreH7 PreH8 PreH9.
  assert (Hresult : Spec first last count).
  { unfold Spec. replace 10000 with year by lia. exact PreH9. }
  clear PreH9.
  LLM_pre_process ltac:(exact Hresult).
Qed.

Lemma proof_of_count_palindromic_dates_return_wit_1 : count_palindromic_dates_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_palindromic_dates_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_palindromic_dates_partial_solve_wit_2_pure_split_goal_1 : count_palindromic_dates_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_count_palindromic_dates_partial_solve_wit_2_pure_split_goal_2 : count_palindromic_dates_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.quot_rem' retval 100).
  pose proof (Z.rem_bound_pos_pos retval 100 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_count_palindromic_dates_partial_solve_wit_2_pure_split_goal_3 : count_palindromic_dates_partial_solve_wit_2_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.rem_bound_pos_pos retval 100 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_count_palindromic_dates_partial_solve_wit_2_pure_split_goal_4 : count_palindromic_dates_partial_solve_wit_2_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.rem_bound_pos_pos retval 100 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_count_palindromic_dates_partial_solve_wit_2_pure : count_palindromic_dates_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_palindromic_dates_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_count_palindromic_dates_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_count_palindromic_dates_partial_solve_wit_2_pure_split_goal_3.
  - Goal_apply proof_of_count_palindromic_dates_partial_solve_wit_2_pure_split_goal_4.
Qed.
