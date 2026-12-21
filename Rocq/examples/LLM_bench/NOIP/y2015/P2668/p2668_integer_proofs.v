From SimpleC.EE.LLM_bench.NOIP.y2015.P2668 Require Import p2668_tactics.
Import naive_C_Rules. Local Open Scope sac. Local Open Scope Z_scope.

Lemma counted_prefix_checked : cards_solve_safety_wit_4.
Proof.
  unfold cards_solve_safety_wit_4. left.
  intros cards address pos best Hlt Hhand Hpos Hmax Hsum.
  pose proof (prefix_count_nonneg cards pos Hhand Hpos) as Hlower.
  pose proof (prefix_count_bound cards pos Hhand Hpos) as Hupper.
  pose proof (hand_card_nonneg cards pos Hhand ltac:(lia)) as Hread0.
  pose proof (hand_card_upper4 cards pos Hhand ltac:(lia)) as Hread4.
  change (0 <= Znth pos cards 0) in Hread0.
  change (Znth pos cards 0 <= 4) in Hread4.
  apply _derivable1_andp_intros; apply dump_spatial_left.
  - change (best + Znth pos cards 0 <= 2147483647). lia.
  - change (-2147483648 <= best + Znth pos cards 0). lia.
Qed.

Lemma debit_integer_checked : cards_try_safety_wit_8.
Proof.
  unfold cards_try_safety_wit_8. left.
  intros old address lo hi count a b width current pos amount
    Hamount Hamount0 Hamount8 Hpos15 Hold Hcurrent Hpos0 Hposbound
    Hcount1 Hcount4 Hwidth0 Hwidth2 Hfeasible Hsubtract.
  pose proof (hand_card_nonneg current pos Hcurrent ltac:(lia)) as Hread0.
  pose proof (hand_card_upper4 current pos Hcurrent ltac:(lia)) as Hread4.
  change (0 <= Znth pos current 0) in Hread0.
  change (Znth pos current 0 <= 4) in Hread4.
  apply _derivable1_andp_intros; apply dump_spatial_left.
  - change (Znth pos current 0 - amount <= 2147483647). lia.
  - change (-2147483648 <= Znth pos current 0 - amount). lia.
Qed.

Lemma restore_integer_checked : cards_try_safety_wit_13.
Proof.
  unfold cards_try_safety_wit_13. left.
  intros old address lo hi count a b width current pos optimum amount
    Hamount Hamount0 Hamount8 Hpos15 Hold Hpos0 Hposbound
    Hcount1 Hcount4 Hwidth0 Hwidth2 Hresidual Hmin Hfeasible Hrestore.
  destruct Hrestore as [_ [[_ [_ [_ Hsuffix]]] _]].
  specialize (Hsuffix pos ltac:(lia)).
  set (residual := subtract_need old lo hi count a b width) in *.
  change (Znth pos current 0 = Znth pos residual 0) in Hsuffix.
  pose proof (hand_card_nonneg residual pos Hresidual ltac:(lia)) as Hread0.
  pose proof (hand_card_upper4 residual pos Hresidual ltac:(lia)) as Hread4.
  change (0 <= Znth pos residual 0) in Hread0.
  change (Znth pos residual 0 <= 4) in Hread4.
  apply _derivable1_andp_intros; apply dump_spatial_left.
  - change (Znth pos current 0 + amount <= 2147483647). lia.
  - change (-2147483648 <= Znth pos current 0 + amount). lia.
Qed.
