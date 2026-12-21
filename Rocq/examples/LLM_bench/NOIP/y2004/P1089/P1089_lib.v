From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* Legal inputs consist of exactly twelve nonnegative budgets below 350. *)
Definition SavingsPre (budgets : list Z) : Prop :=
  Zlength budgets = 12 /\ Forall (Z.le 0) budgets /\ Forall (Z.ge 349) budgets.

(* For the first [months] completed months, [cash] is the liquid balance
   and [bank] is the cumulative amount banked, in hundreds of yuan. *)
Definition SavingsPrefix (budgets : list Z) (months cash bank : Z) : Prop :=
  exists ledger : list (Z * Z),
    Zlength ledger = months + 1 /\
    Znth 0 ledger (0, 0) = (0, 0) /\
    Znth months ledger (0, 0) = (cash, bank) /\
    forall m, 0 <= m < months ->
      let '(old_cash, old_bank) := Znth m ledger (0, 0) in
      let '(new_cash, new_bank) := Znth (m + 1) ledger (0, 0) in
      0 <= new_cash < 100 /\
      old_bank <= new_bank /\
      new_cash + 100 * (new_bank - old_bank) =
        old_cash + 300 - Znth m budgets 0.

(* Negative output identifies the first unpaid month, numbered from one.
   Otherwise all twelve budgets are paid and the savings earn 20 percent. *)
Definition SavingsResult (budgets : list Z) (result : Z) : Prop :=
  (exists m cash bank,
      0 <= m < 12 /\ SavingsPrefix budgets m cash bank /\
      cash + 300 < Znth m budgets 0 /\ result = -(m + 1)) \/
  (exists cash bank, SavingsPrefix budgets 12 cash bank /\
      result = cash + 120 * bank).

(* The opening ledger has cash and deposits both zero. *)
Lemma savings_prefix_empty : forall budgets, SavingsPrefix budgets 0 0 0.
Proof.
  intros budgets. exists [(0, 0)].
  repeat split; try reflexivity; lia.
Qed.

(* A month's receipt with the required denomination extends the ledger. *)
Lemma savings_prefix_extend : forall budgets m cash bank next_cash deposit,
  0 <= m ->
  SavingsPrefix budgets m cash bank ->
  0 <= next_cash < 100 ->
  0 <= deposit ->
  next_cash + 100 * deposit = cash + 300 - Znth m budgets 0 ->
  SavingsPrefix budgets (m + 1) next_cash (bank + deposit).
Proof.
  intros budgets m cash bank next_cash deposit Hm
    (ledger & Hlength & Hstart & Hend & Hsteps)
    Hresidue Hdeposit Hbalance.
  exists (ledger ++ [(next_cash, bank + deposit)]).
  split; [rewrite Zlength_app_cons; lia|].
  split; [rewrite app_Znth1 by lia; exact Hstart|].
  assert (Hlast :
    Znth (m + 1) (ledger ++ [(next_cash, bank + deposit)]) (0, 0) =
      (next_cash, bank + deposit)).
  { rewrite app_Znth2 by lia.
    replace (m + 1 - Zlength ledger) with 0 by lia. reflexivity. }
  split; [exact Hlast|].
  intros i Hi.
  rewrite (app_Znth1 (0, 0) ledger _ i) by lia.
  destruct (Z.eq_dec i m) as [-> | Hneq].
  - rewrite Hend, Hlast. repeat split; lia.
  - rewrite app_Znth1 by lia. apply Hsteps. lia.
Qed.

(* Dividing a month's nonnegative surplus by 100 counts the full hundreds. *)
Lemma savings_hundreds : forall amount, 0 <= amount < 400 ->
  let hundreds := Z.quot amount 100 in
  0 <= hundreds <= 3 /\ 0 <= amount - 100 * hundreds < 100.
Proof.
  intros amount Hamount. cbv zeta.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod amount 100 ltac:(lia)).
  pose proof (Z.mod_pos_bound amount 100 ltac:(lia)).
  lia.
Qed.


Lemma savings_budget_nonnegative__monthly_transition : forall budgets month,
  0 <= month -> Forall (Z.le 0) budgets -> 0 <= Znth month budgets 0.
Proof.
  intros budgets month Hmonth Hbudgets. unfold Znth.
  destruct (Nat.lt_ge_cases (Z.to_nat month) (length budgets)) as [Hin | Hout].
  - rewrite Forall_forall in Hbudgets. apply Hbudgets. apply nth_In. exact Hin.
  - rewrite nth_overflow by exact Hout. lia.
Qed.
Lemma savings_step_bounds__monthly_transition : forall budgets month cash,
  0 <= month -> Forall (Z.le 0) budgets -> cash < 100 ->
  0 <= cash + (300 - Znth month budgets 0) ->
  let available := cash + (300 - Znth month budgets 0) in
  0 <= Z.quot available 100 <= 3 /\
  0 <= available - 100 * Z.quot available 100 < 100.
Proof.
  intros budgets month cash Hmonth Hbudgets Hcash Havailable.
  pose proof (savings_budget_nonnegative__monthly_transition budgets month Hmonth Hbudgets).
  cbv zeta. apply savings_hundreds. lia.
Qed.
