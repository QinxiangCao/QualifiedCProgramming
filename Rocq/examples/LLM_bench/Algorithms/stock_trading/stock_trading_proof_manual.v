From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.stock_trading Require Import stock_trading_goal.
From SimpleC.EE.LLM_bench.Algorithms.stock_trading Require Import stock_trading_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.stock_trading.stock_trading_lib.
Local Open Scope sac.

Lemma proof_of_stock_init_storage_entail_wit_1_split_goal_1 : stock_init_storage_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_nil; reflexivity.
Qed.

Lemma proof_of_stock_init_storage_entail_wit_1 : stock_init_storage_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stock_init_storage_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_stock_init_storage_entail_wit_2_split_goal_1 : stock_init_storage_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_stock_init_storage_entail_wit_2 : stock_init_storage_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_stock_init_storage_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_safety_wit_78_split_goal_1 : maximum_profit_safety_wit_78_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqueue : Legacy.StockSellQueueExpiring dp_l queue_l source_day
    bid_price (j + 2) (j + sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_expiring_facts dp_l queue_l source_day bid_price (j + 2) (j + sell_cap) head tail ltac:(lia))).
    split; [lia | assumption]. }
  unfold Legacy.StockSellQueueExpiring, Legacy.StockSellQueue,
    Legacy.StockFiniteIndexInWindow in Hqueue.
  destruct Hqueue as [Hqueue | Hqueue];
    destruct Hqueue as [_ [Hentries _]];
    specialize (Hentries head ltac:(lia));
    destruct Hentries as [_ [_ [_ Hindex]]];
    dump_pre_spatial; lia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_78_split_goal_2 : maximum_profit_safety_wit_78_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqueue : Legacy.StockSellQueueExpiring dp_l queue_l source_day
    bid_price (j + 2) (j + sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_expiring_facts dp_l queue_l source_day bid_price (j + 2) (j + sell_cap) head tail ltac:(lia))).
    split; [lia | assumption]. }
  unfold Legacy.StockSellQueueExpiring, Legacy.StockSellQueue,
    Legacy.StockFiniteIndexInWindow in Hqueue.
  destruct Hqueue as [Hqueue | Hqueue];
    destruct Hqueue as [_ [Hentries _]];
    specialize (Hentries head ltac:(lia));
    destruct Hentries as [_ [_ [_ Hindex]]];
    dump_pre_spatial; lia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_78 : maximum_profit_safety_wit_78.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_78_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_78_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_89_split_goal_1 : maximum_profit_safety_wit_89_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day (j + 1) inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_89_split_goal_2 : maximum_profit_safety_wit_89_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day (j + 1) inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_89 : maximum_profit_safety_wit_89.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_89_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_89_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_97_split_goal_1 : maximum_profit_safety_wit_97_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day (j + 1) inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_97_split_goal_2 : maximum_profit_safety_wit_97_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day (j + 1) inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_97 : maximum_profit_safety_wit_97.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_97_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_97_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_105_split_goal_1 : maximum_profit_safety_wit_105_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day last_index inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_105_split_goal_2 : maximum_profit_safety_wit_105_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day last_index inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_105 : maximum_profit_safety_wit_105.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_105_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_105_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_121_split_goal_1 : maximum_profit_safety_wit_121_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day best_index inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_121_split_goal_2 : maximum_profit_safety_wit_121_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day best_index inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_121 : maximum_profit_safety_wit_121.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_121_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_121_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_123_split_goal_1 : maximum_profit_safety_wit_123_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day best_index inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_123_split_goal_2 : maximum_profit_safety_wit_123_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)); split; assumption. }
  pose proof (stock_cell_bounded__sell_safety dp_l days max_stock
    source_day best_index inhabitant Hshape ltac:(assumption) ltac:(assumption)
    ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_123 : maximum_profit_safety_wit_123.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_123_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_123_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_144_split_goal_1 : maximum_profit_safety_wit_144_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqueue : Legacy.StockBuyQueueExpiring dp_l queue_l source_day ask_price
    (j - buy_cap) (j - 2) head tail).
  { apply (proj2 (stock_buy_queue_expiring_facts dp_l queue_l source_day ask_price
      (j - buy_cap) (j - 2) head tail ltac:(lia))). split; [lia | assumption]. }
  unfold Legacy.StockBuyQueueExpiring in Hqueue.
  destruct Hqueue as [Hqueue | Hqueue];
    unfold Legacy.StockBuyQueue in Hqueue;
    destruct Hqueue as [_ [Hentries _]];
    specialize (Hentries head ltac:(lia));
    unfold Legacy.StockFiniteIndexInWindow in Hentries;
    dump_pre_spatial; int_auto; lia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_144_split_goal_2 : maximum_profit_safety_wit_144_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqueue : Legacy.StockBuyQueueExpiring dp_l queue_l source_day ask_price
    (j - buy_cap) (j - 2) head tail).
  { apply (proj2 (stock_buy_queue_expiring_facts dp_l queue_l source_day ask_price
      (j - buy_cap) (j - 2) head tail ltac:(lia))). split; [lia | assumption]. }
  unfold Legacy.StockBuyQueueExpiring in Hqueue.
  destruct Hqueue as [Hqueue | Hqueue];
    unfold Legacy.StockBuyQueue in Hqueue;
    destruct Hqueue as [_ [Hentries _]];
    specialize (Hentries head ltac:(lia));
    unfold Legacy.StockFiniteIndexInWindow in Hentries;
    dump_pre_spatial; int_auto; lia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_144 : maximum_profit_safety_wit_144.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_144_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_144_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_155_split_goal_1 : maximum_profit_safety_wit_155_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    (j - 1) inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_155_split_goal_2 : maximum_profit_safety_wit_155_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    (j - 1) inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_155 : maximum_profit_safety_wit_155.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_155_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_155_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_163_split_goal_1 : maximum_profit_safety_wit_163_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    (j - 1) inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_163_split_goal_2 : maximum_profit_safety_wit_163_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    (j - 1) inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_163 : maximum_profit_safety_wit_163.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_163_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_163_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_171_split_goal_1 : maximum_profit_safety_wit_171_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    last_index inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_171_split_goal_2 : maximum_profit_safety_wit_171_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    last_index inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_171 : maximum_profit_safety_wit_171.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_171_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_171_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_187_split_goal_1 : maximum_profit_safety_wit_187_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    best_index inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_187_split_goal_2 : maximum_profit_safety_wit_187_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    best_index inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_187 : maximum_profit_safety_wit_187.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_187_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_187_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_safety_wit_189_split_goal_1 : maximum_profit_safety_wit_189_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    best_index inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_189_split_goal_2 : maximum_profit_safety_wit_189_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (stock_cell_bounded__buy_safety dp_l days max_stock source_day
    best_index inhabitant ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia) ltac:(lia)) as Hcell.
  dump_pre_spatial; int_auto; nia.
Qed.

Lemma proof_of_maximum_profit_safety_wit_189 : maximum_profit_safety_wit_189.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_safety_wit_189_split_goal_1.
  - Goal_apply proof_of_maximum_profit_safety_wit_189_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_entail_wit_1_split_goal_spatial : maximum_profit_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Opaque IntArray.full IntArray.seg IntArray.undef_full IntArray.undef_seg IntArray2.full.
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&( "dp" )) ((days+1)*(max_stock+1)) 982081 ltac:(nia)).
  sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&( "queue_index" )) (max_stock+1) 991 ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&( "dp" )) 0 ((days+1)*(max_stock+1))).
  sep_apply_l_atomic (IntArray.undef_seg_to_undef_full (&( "queue_index" )) 0 (max_stock+1)).
  simpl. rewrite !Z.add_0_r, !Z.sub_0_r. cancel.
  Transparent IntArray.full IntArray.seg IntArray.undef_full IntArray.undef_seg IntArray2.full.
Qed.

Lemma proof_of_maximum_profit_entail_wit_1 : maximum_profit_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximum_profit_entail_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_maximum_profit_entail_wit_2 : maximum_profit_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hflat_rec__storage_layout : forall (k : nat) x lo m l,
    0 <= m ->
    IntArray.seg x (lo * m) ((lo + Z.of_nat k) * m) l |--
    EX rows, “ Zlength rows = Z.of_nat k /\ Forall (fun row => Zlength row = m) rows ” &&
      store_array_rec (IntArray2.row_store m) x lo (lo + Z.of_nat k) rows).
  { induction k as [|k IH]; intros x lo m l Hm.
    - simpl. replace (lo + 0) with lo by lia.
      prop_apply (IntArray.seg_Zlength x (lo*m) (lo*m) l). Intros.
      assert (l = nil) by (apply Zlength_nil_inv; lia). subst l.
      rewrite IntArray.seg_empty. Intros.
      Exists (@nil (list Z)). simpl.
      split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto].

    - rewrite Nat2Z.inj_succ.
      replace (lo + Z.succ (Z.of_nat k)) with ((lo + 1) + Z.of_nat k) by lia.
      sep_apply (IntArray.seg_split_to_seg x (lo*m) ((lo+1)*m)
        (((lo+1)+Z.of_nat k)*m) l); [|nia].
      sep_apply (IH x (lo+1) m (sublist ((lo+1)*m-lo*m)
        (((lo+1)+Z.of_nat k)*m-lo*m) l) Hm).
      Intros rows.
      sep_apply (IntArray.seg_to_full x (lo*m) ((lo+1)*m)
        (sublist 0 ((lo+1)*m-lo*m) l)).
      replace ((lo+1)*m-lo*m) with m by ring.
      prop_apply IntArray.full_Zlength. Intros.
      Exists ((sublist 0 m l) :: rows).
      rewrite Zlength_cons. simpl store_array_rec.
      unfold IntArray2.row_store, IntArray2.row_addr.
      split_pure_spatial; [cancel | split_pures; dump_pre_spatial; intuition auto; try lia].
      change (IntArray.full (x + lo*m*sizeof(INT)) m (sublist 0 m l) |--
        IntArray.full (x + lo*m*sizeof(INT)) m (sublist 0 m l)).
      cancel.
  }
  assert (Hflat__storage_layout : forall x n m l, 0 <= n -> 0 <= m ->
    IntArray.full x (n*m) l |--
    EX rows, “ Zlength rows = n /\ Forall (fun row => Zlength row = m) rows ” &&
      IntArray2.full x n m rows).
  { intros x n m l Hn Hm.
    sep_apply (IntArray.full_to_seg x (n*m) l).
    replace 0 with (0*m) at 1 by ring.
    replace (n*m) with ((0+Z.of_nat (Z.to_nat n))*m) by (rewrite Z2Nat.id by lia; ring).
    sep_apply (Hflat_rec__storage_layout (Z.to_nat n) x 0 m l Hm).
    Intros rows. Intros. Exists rows.
    unfold IntArray2.full, store_array.
    rewrite Z2Nat.id in * by lia. replace (0+n) with n by lia.
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; tauto].
  }
  simpl. rewrite !Z.add_0_r.
  sep_apply (Hflat__storage_layout (&( "dp" )) (days+1) (max_stock+1) cells_2 ltac:(lia) ltac:(lia)).
  Intros rows. Intros.
  assert (Hrows : Forall (fun row => Zlength row = max_stock + 1) rows) by tauto.
  Exists cells rows.
  split_pure_spatial.
  - cancel (IntArray.full ap days ap_l).
    cancel (IntArray.full bp days bp_l).
    cancel (IntArray.full buy_limit days buy_l).
    cancel (IntArray.full sell_limit days sell_l).
    cancel (IntArray.full (&( "queue_index" )) (max_stock+1) cells).
    cancel (IntArray.undef_seg (&( "queue_index" )) (max_stock+1) 991).
    cancel (IntArray2.full (&( "dp" )) (days+1) (max_stock+1) rows).
    cancel.
  - split_pures; dump_pre_spatial; try tauto; try lia.
    rewrite Forall_map. eapply Forall_impl; [|exact Hrows].
    intros row Hrow. unfold StockRowLength. symmetry. exact Hrow.
Qed.

Lemma proof_of_maximum_profit_entail_wit_4_split_goal_1 : maximum_profit_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_maximum_profit_entail_wit_4 : maximum_profit_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximum_profit_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_5_split_goal_1 : maximum_profit_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StockFillRows. intros; lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_5 : maximum_profit_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximum_profit_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_6_split_goal_1 : maximum_profit_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj2 (stock_shape_explicit dp_l days max_stock) (conj PreH25 PreH26)) as Hshape.
  destruct Hshape as [Hlen Hrows].
  rewrite (Znth_indep dp_l i inhabitant nil) by lia.
  apply Hrows; lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_6_split_goal_2 : maximum_profit_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StockFillCells. intros; lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_6 : maximum_profit_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximum_profit_entail_wit_6_split_goal_1.
  Goal_apply proof_of_maximum_profit_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_entail_wit_7_1 : maximum_profit_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit dp_l days max_stock)); split; assumption. }
  assert (Hrows0 : Legacy.StockFillRows dp_l days max_stock i).
  { apply (proj2 (stock_fill_rows_facts dp_l days max_stock i)); split; [lia|]; split; assumption. }
  assert (Hcells0 : Legacy.StockFillCells (Znth i dp_l inhabitant) max_stock i j).
  { apply (proj2 (stock_fill_cells_facts _ max_stock i j)); split; [lia|]; split; assumption. }
  set (row' := replace_Znth j 0 (Znth i dp_l inhabitant)).
  set (dp_after := replace_Znth i row' dp_l).
  Exists queue_l dp_after.
  split_pure_spatial.
  - pose proof
      (IntArray.missing_i_merge_to_full
         ((&( "dp" )) + i * width * sizeof (INT)) j width 0
         (Znth i dp_l inhabitant)) as Hrow_merge.
    assert (Haddr :
      (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
      (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia.
    rewrite <- Haddr.
    sep_apply Hrow_merge; try lia.
    fold row'.
    pose proof
      (IntArray2.missing_i_merge_to_full
         (&( "dp" )) i (days + 1) width dp_l row') as Htable_merge.
    change
      (IntArray2.ElemArray.full
         (IntArray2.row_addr (&( "dp" )) width i) width row')
      with
      (IntArray.full ((&( "dp" )) + i * width * sizeof (INT)) width row')
      in Htable_merge.
    sep_apply Htable_merge; try lia.
    fold dp_after. cancel.
  - assert (Hvalue : 0 = Legacy.StockInitialCell i j).
    { subst i j. unfold Legacy.StockInitialCell.
      destruct (Z.eq_dec 0 0); [reflexivity | contradiction]. }
    pose proof
      (stock_fill_update_step__init_copy
         dp_l days max_stock i j 0 inhabitant
         Hrows0 Hcells0 ltac:(lia) ltac:(lia) Hvalue) as Hstep.
    simpl in Hstep.
    change
      (Legacy.StockFillRows dp_after days max_stock i /\
       Legacy.StockFillCells (Znth i dp_after inhabitant)
         max_stock i (j + 1)) in Hstep.
    destruct Hstep as [Hrows Hcells].
    pose proof (stock_fill_rows_math _ _ _ _ Hrows) as Hrowsmath.
    pose proof (stock_fill_cells_math _ _ _ _ Hcells) as Hcellsmath.
    destruct Hrows as [_ [Hshape1 _]].
    pose proof (proj1 (stock_shape_explicit _ _ _) Hshape1) as [Hlen1 Hwidth1].
    destruct Hcells as [_ [Hcelllen _]].
    split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_maximum_profit_entail_wit_7_2 : maximum_profit_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit dp_l days max_stock)); split; assumption. }
  assert (Hrows0 : Legacy.StockFillRows dp_l days max_stock i).
  { apply (proj2 (stock_fill_rows_facts dp_l days max_stock i)); split; [lia|]; split; assumption. }
  assert (Hcells0 : Legacy.StockFillCells (Znth i dp_l inhabitant) max_stock i j).
  { apply (proj2 (stock_fill_cells_facts _ max_stock i j)); split; [lia|]; split; assumption. }
  set (row' := replace_Znth j neg_inf
    (Znth i dp_l inhabitant)).
  set (dp_after := replace_Znth i row' dp_l).
  Exists queue_l dp_after.
  split_pure_spatial.
  - pose proof
      (IntArray.missing_i_merge_to_full
         ((&( "dp" )) + i * width * sizeof (INT)) j width neg_inf
         (Znth i dp_l inhabitant)) as Hrow_merge.
    assert (Haddr :
      (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
      (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia.
    rewrite <- Haddr.
    sep_apply Hrow_merge; try lia.
    fold row'.
    pose proof
      (IntArray2.missing_i_merge_to_full
         (&( "dp" )) i (days + 1) width dp_l row') as Htable_merge.
    change
      (IntArray2.ElemArray.full
         (IntArray2.row_addr (&( "dp" )) width i) width row')
      with
      (IntArray.full ((&( "dp" )) + i * width * sizeof (INT)) width row')
      in Htable_merge.
    sep_apply Htable_merge; try lia.
    fold dp_after. cancel.
  - assert (Hvalue : neg_inf = Legacy.StockInitialCell i j).
    { subst neg_inf. unfold Legacy.StockInitialCell.
      destruct (Z.eq_dec i 0); [contradiction | reflexivity]. }
    pose proof
      (stock_fill_update_step__init_copy
         dp_l days max_stock i j neg_inf inhabitant
         Hrows0 Hcells0 ltac:(lia) ltac:(lia) Hvalue) as Hstep.
    simpl in Hstep.
    change
      (Legacy.StockFillRows dp_after days max_stock i /\
       Legacy.StockFillCells (Znth i dp_after inhabitant)
         max_stock i (j + 1)) in Hstep.
    destruct Hstep as [Hrows Hcells].
    pose proof (stock_fill_rows_math _ _ _ _ Hrows) as Hrowsmath.
    pose proof (stock_fill_cells_math _ _ _ _ Hcells) as Hcellsmath.
    destruct Hrows as [_ [Hshape1 _]].
    pose proof (proj1 (stock_shape_explicit _ _ _) Hshape1) as [Hlen1 Hwidth1].
    destruct Hcells as [_ [Hcelllen _]].
    split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_maximum_profit_entail_wit_7_3 : maximum_profit_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit dp_l days max_stock)); split; assumption. }
  assert (Hrows0 : Legacy.StockFillRows dp_l days max_stock i).
  { apply (proj2 (stock_fill_rows_facts dp_l days max_stock i)); split; [lia|]; split; assumption. }
  assert (Hcells0 : Legacy.StockFillCells (Znth i dp_l inhabitant) max_stock i j).
  { apply (proj2 (stock_fill_cells_facts _ max_stock i j)); split; [lia|]; split; assumption. }
  set (row' := replace_Znth j neg_inf
    (Znth i dp_l inhabitant)).
  set (dp_after := replace_Znth i row' dp_l).
  Exists queue_l dp_after.
  split_pure_spatial.
  - pose proof
      (IntArray.missing_i_merge_to_full
         ((&( "dp" )) + i * width * sizeof (INT)) j width neg_inf
         (Znth i dp_l inhabitant)) as Hrow_merge.
    assert (Haddr :
      (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
      (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia.
    rewrite <- Haddr.
    sep_apply Hrow_merge; try lia.
    fold row'.
    pose proof
      (IntArray2.missing_i_merge_to_full
         (&( "dp" )) i (days + 1) width dp_l row') as Htable_merge.
    change
      (IntArray2.ElemArray.full
         (IntArray2.row_addr (&( "dp" )) width i) width row')
      with
      (IntArray.full ((&( "dp" )) + i * width * sizeof (INT)) width row')
      in Htable_merge.
    sep_apply Htable_merge; try lia.
    fold dp_after. cancel.
  - assert (Hvalue : neg_inf = Legacy.StockInitialCell i j).
    { subst i neg_inf. unfold Legacy.StockInitialCell.
      destruct (Z.eq_dec 0 0); [|contradiction].
      destruct (Z.eq_dec j 0); [contradiction | reflexivity]. }
    pose proof
      (stock_fill_update_step__init_copy
         dp_l days max_stock i j neg_inf inhabitant
         Hrows0 Hcells0 ltac:(lia) ltac:(lia) Hvalue) as Hstep.
    simpl in Hstep.
    change
      (Legacy.StockFillRows dp_after days max_stock i /\
       Legacy.StockFillCells (Znth i dp_after inhabitant)
         max_stock i (j + 1)) in Hstep.
    destruct Hstep as [Hrows Hcells].
    pose proof (stock_fill_rows_math _ _ _ _ Hrows) as Hrowsmath.
    pose proof (stock_fill_cells_math _ _ _ _ Hcells) as Hcellsmath.
    destruct Hrows as [_ [Hshape1 _]].
    pose proof (proj1 (stock_shape_explicit _ _ _) Hshape1) as [Hlen1 Hwidth1].
    destruct Hcells as [_ [Hcelllen _]].
    split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_maximum_profit_entail_wit_8_split_goal_1 : maximum_profit_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StockFillRows in *.
  intros r stock Hr Hstock.
  destruct (Z_lt_dec r i).
  - apply PreH25; lia.
  - assert (r = i) by lia. subst r.
    rewrite <- (Znth_indep dp_l i inhabitant nil) by lia.
    apply PreH26. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_8 : maximum_profit_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximum_profit_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_9_split_goal_1 : maximum_profit_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hinputs : Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock).
  { apply stock_inputs_from_explicit; first [assumption | lia]. }
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply stock_shape_explicit. split; assumption. }
  assert (Hrows : Legacy.StockFillRows dp_l days max_stock (days+1)).
  { apply stock_fill_rows_facts. split; [lia|]. split; [exact Hshape|].
    replace (days+1) with i by lia. exact PreH23. }
  pose proof (stock_completed_initial_table_days_done__init_copy
    ap_l bp_l buy_l sell_l dp_l days max_stock wait_days
    PreH8 Hinputs Hrows) as [Hdone _].
  pose proof (proj1 (stock_days_facts _ _ _ _ _ _ _ _) Hdone) as [_ [Hb _]].
  rewrite PreH12 in Hb.
  pose proof (proj1 (stock_bounds_explicit _ _ _ Hshape) Hb) as [Hl Hu].
  exact Hu.
Qed.

Lemma proof_of_maximum_profit_entail_wit_9_split_goal_2 : maximum_profit_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hinputs : Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock).
  { apply stock_inputs_from_explicit; first [assumption | lia]. }
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply stock_shape_explicit. split; assumption. }
  assert (Hrows : Legacy.StockFillRows dp_l days max_stock (days+1)).
  { apply stock_fill_rows_facts. split; [lia|]. split; [exact Hshape|].
    replace (days+1) with i by lia. exact PreH23. }
  pose proof (stock_completed_initial_table_days_done__init_copy
    ap_l bp_l buy_l sell_l dp_l days max_stock wait_days
    PreH8 Hinputs Hrows) as [Hdone _].
  pose proof (proj1 (stock_days_facts _ _ _ _ _ _ _ _) Hdone) as [_ [Hb _]].
  rewrite PreH12 in Hb.
  pose proof (proj1 (stock_bounds_explicit _ _ _ Hshape) Hb) as [Hl Hu].
  exact Hl.
Qed.

Lemma proof_of_maximum_profit_entail_wit_9_split_goal_3 : maximum_profit_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hinputs : Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock).
  { apply stock_inputs_from_explicit; first [assumption | lia]. }
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply stock_shape_explicit. split; assumption. }
  assert (Hrows : Legacy.StockFillRows dp_l days max_stock (days+1)).
  { apply stock_fill_rows_facts. split; [lia|]. split; [exact Hshape|].
    replace (days+1) with i by lia. exact PreH23. }
  pose proof (stock_completed_initial_table_days_done__init_copy
    ap_l bp_l buy_l sell_l dp_l days max_stock wait_days
    PreH8 Hinputs Hrows) as [Hdone _].
  apply stock_days_math. exact Hdone.
Qed.

Lemma proof_of_maximum_profit_entail_wit_9 : maximum_profit_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_maximum_profit_entail_wit_9_split_goal_3.

Qed.

Lemma proof_of_maximum_profit_entail_wit_10_split_goal_1 : maximum_profit_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StockCopyProgress. split; [assumption|].
  change (Forall2 (@eq Z) nil nil). constructor.
Qed.

Lemma proof_of_maximum_profit_entail_wit_10 : maximum_profit_entail_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximum_profit_entail_wit_10_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_11 : maximum_profit_entail_wit_11.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  Exists queue_l dp_l.
  split_pure_spatial.
  - pose proof
    (IntArray.missing_i_merge_to_full
       ((&( "dp" )) + (i - 1) * width * sizeof (INT)) j width
       (Znth j (Znth (i - 1) dp_l inhabitant) 0)
       (Znth (i - 1) dp_l inhabitant)) as Hrowmerge.
  assert (Hcell_addr :
    (&( "dp" )) + (i - 1) * width * sizeof (INT) + j * sizeof (INT) =
    (&( "dp" )) + ((i - 1) * width + j) * sizeof (INT)) by lia.
  rewrite <- Hcell_addr.
  sep_apply_l_atomic (Hrowmerge ltac:(lia)).
  rewrite replace_Znth_Znth by lia.
  change
    (IntArray.full
       ((&( "dp" )) + (i - 1) * width * sizeof (INT)) width
       (Znth (i - 1) dp_l inhabitant) **
     IntArray2.missing_i (&( "dp" )) (i - 1) 0
       (days + 1) width dp_l)
    with
    (IntArray2.ElemArray.full
       (IntArray2.row_addr (&( "dp" )) width (i - 1)) width
       (Znth (i - 1) dp_l inhabitant) **
     IntArray2.missing_i (&( "dp" )) (i - 1) 0
       (days + 1) width dp_l).
  pose proof (IntArray2.missing_i_merge_to_full
    (&( "dp" )) (i - 1) (days + 1) width dp_l
    (Znth (i - 1) dp_l inhabitant)) as Htablemerge.
  change (IntArray2.ElemArray.full
    (IntArray2.row_addr (&( "dp" )) width (i - 1)) width
    (Znth (i - 1) dp_l inhabitant)) with
    (IntArray.full ((&( "dp" )) + (i - 1) * width * sizeof (INT)) width
      (Znth (i - 1) dp_l inhabitant)) in Htablemerge.
  sep_apply_l_atomic (Htablemerge ltac:(lia)).
  rewrite replace_Znth_Znth by lia.
  cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_12 : maximum_profit_entail_wit_12.
Proof.
LLM_pre_process ltac:(lia || int_auto).
  assert (ReusePreH17 : Legacy.StockTableShape dp_l days max_stock).
  { apply stock_shape_explicit. split; assumption. }
  assert (HshapeAsk : Legacy.StockTableShape dp_l (Zlength ap_l) max_stock).
  { rewrite PreH15. exact ReusePreH17. }
  assert (Hb : Legacy.StockTableValuesBounded dp_l (Zlength ap_l) max_stock).
  { apply (proj2 (stock_bounds_explicit _ _ _ HshapeAsk)). split; assumption. }
  assert (ReusePreH16 : Legacy.StockCopyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j).
  { apply (proj2 (stock_copy_facts ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j ltac:(lia))).
    split; [exact HshapeAsk|]. split; [exact Hb|]. split; [lia|]. split; [lia|exact PreH26]. }
  set (row' := replace_Znth j previous_value
      (Znth i dp_l inhabitant)).
  set (dp_after := replace_Znth i row' dp_l).
  Exists queue_l dp_after.
  split_pure_spatial.
  - pose proof
      (IntArray.missing_i_merge_to_full
         ((&( "dp" )) + i * width * sizeof (INT)) j width previous_value
         (Znth i dp_l inhabitant)) as Hrowmerge.
    assert (Hcell_addr :
      (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
      (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia.
    rewrite <- Hcell_addr.
    sep_apply_l_atomic (Hrowmerge ltac:(lia)).
    fold row'.
    change
      (IntArray.full ((&( "dp" )) + i * width * sizeof (INT)) width row')
      with
      (IntArray2.ElemArray.full
         (IntArray2.row_addr (&( "dp" )) width i) width row').
    pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) i (days + 1) width dp_l row') as Htablemerge.
    sep_apply_l_atomic (Htablemerge ltac:(lia)).
    fold dp_after. cancel.
  - assert (HshapeA : Legacy.StockTableShape dp_l (Zlength ap_l) max_stock).
    { unfold Legacy.StockCopyProgress in ReusePreH16.
      destruct ReusePreH16 as [HD _]. unfold Legacy.StockDaysDone in HD. tauto. }
    assert (Hasklen : Zlength ap_l = days).
    { unfold Legacy.StockTableShape in HshapeA, ReusePreH17.
      destruct HshapeA as [HA _]. destruct ReusePreH17 as [HD _]. lia. }
    assert (Hprev : 0 <= i - 1 < Zlength dp_l).
    { unfold Legacy.StockTableShape in ReusePreH17. destruct ReusePreH17 as [Hlen _]. lia. }
    assert (Hcur : 0 <= i < Zlength dp_l).
    { unfold Legacy.StockTableShape in ReusePreH17. destruct ReusePreH17 as [Hlen _]. lia. }
    assert (Hvalue0 : previous_value = Znth j (Znth (i - 1) dp_l nil) 0).
    { rewrite (Znth_indep dp_l (i - 1) inhabitant nil)
        in PreH14 by exact Hprev. exact PreH14. }
    assert (Hroweq : row' = replace_Znth j previous_value (Znth i dp_l nil)).
    { unfold row'. rewrite (Znth_indep dp_l i inhabitant nil)
        by exact Hcur. reflexivity. }
    pose proof
      (stock_copy_update_step__init_copy
        ap_l bp_l buy_l sell_l dp_l max_stock wait_days
        i j previous_value HshapeA ReusePreH16 Hvalue0
        ltac:(rewrite Hasklen; lia) ltac:(lia) ltac:(lia)) as Hstep.
    simpl in Hstep. rewrite <- Hroweq in Hstep.
    change
      (Legacy.StockCopyProgress ap_l bp_l buy_l sell_l dp_after max_stock
         wait_days i (j + 1) /\
       Legacy.StockTableShape dp_after (Zlength ap_l) max_stock) in Hstep.
    destruct Hstep as [Hcopy' Hshape'].
    pose proof (proj1 (stock_copy_facts ap_l bp_l buy_l sell_l dp_after max_stock wait_days i (j+1) ltac:(lia)) Hcopy') as [_ [Hb' [_ [_ Hmath]]]].
    pose proof (proj1 (stock_bounds_explicit _ _ _ Hshape') Hb') as [Hlo Hhi].
    pose proof (proj1 (stock_shape_explicit _ _ _) Hshape') as [Hlen Hrows].
    rewrite Hasklen in Hlen.
    split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_13_split_goal_1 : maximum_profit_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH15 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH16 : (Legacy.StockCopyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH17 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  unfold Legacy.StockInputsBounded in ReusePreH15.
  destruct ReusePreH15 as [_ [_ [_ [_ [_ [_ Hdaily]]]]]].
  specialize (Hdaily i ltac:(lia)).
  destruct Hdaily as [_ [_ [Hbuy _]]]; lia.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_13_split_goal_2 : maximum_profit_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH15 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH16 : (Legacy.StockCopyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH17 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  ltac:(match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end).
  pose proof ReusePreH15 as Hinputs.
  unfold Legacy.StockInputsBounded in Hinputs.
  destruct Hinputs as [_ [_ [_ [_ [_ [_ Hdaily]]]]]].
  specialize (Hdaily i ltac:(lia)).
  destruct Hdaily as [_ [_ [Hbuy _]]].
  unfold Legacy.StockEarlyBuyProgress.
  unfold Legacy.StockCopyProgress in ReusePreH16.
  destruct ReusePreH16 as [HD [Hi [Hcol Hcopy]]].
  split; [exact HD |].
  split; [exact Hi |].
  split; [lia |].
  split.
  - apply Hcopy; lia.
  - intros stock Hstock.
    destruct (Z_lt_dec stock 1); [lia |].
    apply Hcopy; lia.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_13_split_goal_3 : maximum_profit_entail_wit_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH15 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH16 : (Legacy.StockCopyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH17 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  unfold Legacy.StockInputsBounded in ReusePreH15.
  destruct ReusePreH15 as [_ [_ [_ [_ [_ [_ Hdaily]]]]]].
  specialize (Hdaily i ltac:(lia)).
  destruct Hdaily as [_ [_ [Hbuy _]]]; lia.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_13_split_goal_4 : maximum_profit_entail_wit_13_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH15 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH16 : (Legacy.StockCopyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH17 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  unfold Legacy.StockInputsBounded in ReusePreH15.
  destruct ReusePreH15 as [_ [_ [_ [_ [_ [_ Hdaily]]]]]].
  specialize (Hdaily i ltac:(lia)).
  destruct Hdaily as [_ [Haskmax _]]; lia.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_13_split_goal_5 : maximum_profit_entail_wit_13_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH15 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH16 : (Legacy.StockCopyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH17 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  unfold Legacy.StockInputsBounded in ReusePreH15.
  destruct ReusePreH15 as [_ [_ [_ [_ [_ [_ Hdaily]]]]]].
  specialize (Hdaily i ltac:(lia)).
  destruct Hdaily as [Hbidask _]; lia.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_13_split_goal_6 : maximum_profit_entail_wit_13_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH15 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH16 : (Legacy.StockCopyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH17 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  unfold Legacy.StockInputsBounded in ReusePreH15.
  destruct ReusePreH15 as [_ [_ [_ [_ [_ [_ Hdaily]]]]]].
  specialize (Hdaily i ltac:(lia)).
  destruct Hdaily as [_ [_ [Hbuy _]]]; lia.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_13_split_goal_7 : maximum_profit_entail_wit_13_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH15 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH16 : (Legacy.StockCopyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH17 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  unfold Legacy.StockInputsBounded in ReusePreH15.
  destruct ReusePreH15 as [_ [_ [_ [_ [_ [_ Hdaily]]]]]].
  specialize (Hdaily i ltac:(lia)).
  destruct Hdaily as [_ [_ [Hbuy _]]]; lia.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_13 : maximum_profit_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_13_split_goal_2.
  - Goal_apply proof_of_maximum_profit_entail_wit_13_split_goal_3.
  - Goal_apply proof_of_maximum_profit_entail_wit_13_split_goal_4.
  - Goal_apply proof_of_maximum_profit_entail_wit_13_split_goal_5.
  - Goal_apply proof_of_maximum_profit_entail_wit_13_split_goal_6.
  - Goal_apply proof_of_maximum_profit_entail_wit_13_split_goal_7.
Qed.

Lemma proof_of_maximum_profit_entail_wit_14_1 : maximum_profit_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH23 : (Legacy.StockEarlyBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH24 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  set (value := (- j) * ask_price).
  set (row' := replace_Znth j value (Znth i dp_l inhabitant)).
  set (dp_after := replace_Znth i row' dp_l).
  Exists queue_l dp_after. split_pure_spatial.
  - pose proof (IntArray.missing_i_merge_to_full
      ((&( "dp" )) + i * width * sizeof (INT)) j width value
      (Znth i dp_l inhabitant)) as Hrowmerge.
    assert (Haddr : (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
      (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia.
    rewrite <- Haddr. sep_apply Hrowmerge; try lia. fold row'.
    change (IntArray.full ((&( "dp" )) + i * width * sizeof (INT)) width row')
      with (IntArray2.ElemArray.full
        (IntArray2.row_addr (&( "dp" )) width i) width row').
    pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) i (days + 1) width dp_l row') as Htablemerge.
    sep_apply Htablemerge; try lia.
    fold dp_after. cancel.
  - assert (Hcur : 0 <= i < Zlength dp_l).
    { unfold Legacy.StockTableShape in ReusePreH24. destruct ReusePreH24 as [Hlen _]. lia. }
    assert (Hroweq : row' = replace_Znth j value (Znth i dp_l nil)).
    { unfold row'. rewrite (Znth_indep dp_l i inhabitant nil)
        by exact Hcur. reflexivity. }
    pose proof ReusePreH23 as Hprogress.
    unfold Legacy.StockEarlyBuyProgress in Hprogress.
    destruct Hprogress as [Hdone [Hday [Hnext [Hzero Hcells]]]].
    specialize (Hcells j ltac:(lia)). destruct (Z_lt_dec j j); [lia |].
    rewrite <- (Legacy.same_index_different_default i dp_l inhabitant Hcur)
      in PreH1.
    assert (Hmax : value = Z.max (Znth j (Znth (i - 1) dp_l nil) 0)
      (- j * Znth (i - 1) ap_l 0)).
    { unfold value. subst ask_price. rewrite <- Hcells. symmetry.
      apply Z.max_r. lia. }
    pose proof (stock_early_buy_update_step__early_buy
      ap_l bp_l buy_l sell_l dp_l max_stock wait_days
      i j value days ReusePreH22 ReusePreH23 ltac:(lia) ltac:(lia) Hmax) as Hstep.
    simpl in Hstep. rewrite <- Hroweq in Hstep.
    change (Legacy.StockEarlyBuyProgress ap_l bp_l buy_l sell_l dp_after max_stock
      wait_days i (j + 1) /\ Legacy.StockTableShape dp_after days max_stock)
      in Hstep.
    destruct Hstep as [Hprogress' Hshape']. (split_pures; try ltac:(match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end)).
    all: (dump_pre_spatial; try ltac:(match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end)).
    all: try assumption; try lia.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_14_2 : maximum_profit_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH23 : (Legacy.StockEarlyBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH24 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  set (value := Znth j (Znth i dp_l inhabitant) 0).
  set (row' := replace_Znth j value (Znth i dp_l inhabitant)).
  set (dp_after := replace_Znth i row' dp_l).
  Exists queue_l dp_after. split_pure_spatial.
  - pose proof (IntArray.missing_i_merge_to_full
      ((&( "dp" )) + i * width * sizeof (INT)) j width value
      (Znth i dp_l inhabitant)) as Hrowmerge.
    assert (Haddr : (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
      (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia.
    rewrite <- Haddr. sep_apply Hrowmerge; try lia. fold row'.
    change (IntArray.full ((&( "dp" )) + i * width * sizeof (INT)) width row')
      with (IntArray2.ElemArray.full
        (IntArray2.row_addr (&( "dp" )) width i) width row').
    pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) i (days + 1) width dp_l row') as Htablemerge.
    sep_apply Htablemerge; try lia.
    fold dp_after. cancel.
  - assert (Hcur : 0 <= i < Zlength dp_l).
    { unfold Legacy.StockTableShape in ReusePreH24. destruct ReusePreH24 as [Hlen _]. lia. }
    assert (Hroweq : row' = replace_Znth j value (Znth i dp_l nil)).
    { unfold row'. rewrite (Znth_indep dp_l i inhabitant nil)
        by exact Hcur. reflexivity. }
    pose proof ReusePreH23 as Hprogress.
    unfold Legacy.StockEarlyBuyProgress in Hprogress.
    destruct Hprogress as [Hdone [Hday [Hnext [Hzero Hcells]]]].
    specialize (Hcells j ltac:(lia)). destruct (Z_lt_dec j j); [lia |].
    rewrite <- (Legacy.same_index_different_default i dp_l inhabitant Hcur)
      in PreH1.
    assert (Hmax : value = Z.max (Znth j (Znth (i - 1) dp_l nil) 0)
      (- j * Znth (i - 1) ap_l 0)).
    { unfold value.
      rewrite <- (Legacy.same_index_different_default i dp_l inhabitant Hcur).
      subst ask_price. rewrite Hcells. symmetry. apply Z.max_l. lia. }
    pose proof (stock_early_buy_update_step__early_buy
      ap_l bp_l buy_l sell_l dp_l max_stock wait_days
      i j value days ReusePreH22 ReusePreH23 ltac:(lia) ltac:(lia) Hmax) as Hstep.
    simpl in Hstep. rewrite <- Hroweq in Hstep.
    change (Legacy.StockEarlyBuyProgress ap_l bp_l buy_l sell_l dp_after max_stock
      wait_days i (j + 1) /\ Legacy.StockTableShape dp_after days max_stock)
      in Hstep.
    destruct Hstep as [Hprogress' Hshape']. (split_pures; try ltac:(match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end)).
    all: (dump_pre_spatial; try ltac:(match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end)).
    all: try assumption; try lia.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_15_split_goal_1 : maximum_profit_entail_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply stock_shape_explicit. split; assumption. }
  unfold StockSellQueue. split.
  - cbn [sublist]. constructor.
  - split.
    + intros left right Hr. lia.
    + intros candidate Hc. unfold StockFiniteIndexInWindow in Hc.
      destruct Hshape as [_ Hrows].
      specialize (Hrows (i - wait_days - 1) ltac:(lia)).
      destruct Hc as [_ [Hlen [_ [Hlow _]]]]. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_15_split_goal_2 : maximum_profit_entail_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply stock_shape_explicit. split; assumption. }
  unfold StockCopyProgress in PreH26. destruct PreH26 as [Hdone Hcopy].
  assert (Hcells : forall k, 0 <= k < j -> Znth k (Znth i dp_l []) 0 = Znth k (Znth (i-1) dp_l []) 0).
  { apply (proj1 (stock_row_prefix_eq_Forall2 dp_l days max_stock i j Hshape ltac:(lia) ltac:(lia))). exact Hcopy. }
  unfold StockSellProgress. split; [exact Hdone|]. split.
  - apply (proj2 (stock_row_prefix_eq_Forall2 dp_l days max_stock i (max_stock-1+1) Hshape ltac:(lia) ltac:(lia))).
    intros k Hk. apply Hcells. lia.
  - split; [intros k Hk; lia|]. apply Hcells. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_15_split_goal_3 : maximum_profit_entail_wit_15_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge max_stock) 0 sell_l) PreH25 (i-1) ltac:(lia)). lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_15_split_goal_4 : maximum_profit_entail_wit_15_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 1) 0 sell_l) PreH24 (i-1) ltac:(lia)).
Qed.

Lemma proof_of_maximum_profit_entail_wit_15_split_goal_5 : maximum_profit_entail_wit_15_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 1000) 0 ap_l) PreH20 (i-1) ltac:(lia)).
  apply (proj1 (Forall2_nth_iff _ _ _ _ _ 0 0)) in PreH21.
  destruct PreH21 as [_ Hrel].
  specialize (Hrel (Z.to_nat (i-1)) ltac:(rewrite Zlength_correct in PreH16; lia)).
  change (Znth (i-1) bp_l 0 <= Znth (i-1) ap_l 0) in Hrel. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_15_split_goal_6 : maximum_profit_entail_wit_15_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 1) 0 bp_l) PreH19 (i-1) ltac:(lia)).
Qed.

Lemma proof_of_maximum_profit_entail_wit_15 : maximum_profit_entail_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_15_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_15_split_goal_2.
  - Goal_apply proof_of_maximum_profit_entail_wit_15_split_goal_3.
  - Goal_apply proof_of_maximum_profit_entail_wit_15_split_goal_4.
  - Goal_apply proof_of_maximum_profit_entail_wit_15_split_goal_5.
  - Goal_apply proof_of_maximum_profit_entail_wit_15_split_goal_6.
Qed.

Lemma proof_of_maximum_profit_entail_wit_16_split_goal_1 : maximum_profit_entail_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst source_day. unfold StockSellQueueExpiring. left. exact PreH39.
Qed.

Lemma proof_of_maximum_profit_entail_wit_16 : maximum_profit_entail_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_16_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_17_split_goal_1 : maximum_profit_entail_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hexp : Legacy.StockSellQueueExpiring dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_expiring_facts dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail ltac:(lia))). split; [lia|exact PreH40]. }
  subst source_day. unfold StockSellQueueExpiring. right.
  apply stock_sell_queue_ready_math; [lia|].
  eapply Legacy.StockSellQueue_drop_expired__sell_expire; [exact Hexp|lia|lia].
Qed.

Lemma proof_of_maximum_profit_entail_wit_17 : maximum_profit_entail_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_17_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_18_1_split_goal_1 : maximum_profit_entail_wit_18_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hexp : Legacy.StockSellQueueExpiring dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_expiring_facts dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail ltac:(lia))). split; [lia|exact PreH39]. }
  subst source_day. apply stock_sell_queue_ready_math; [lia|].
  eapply Legacy.StockSellQueueExpiring_empty__sell_expire; [exact Hexp|lia].
Qed.

Lemma proof_of_maximum_profit_entail_wit_18_1 : maximum_profit_entail_wit_18_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_18_1_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_18_2_split_goal_1 : maximum_profit_entail_wit_18_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hexp : Legacy.StockSellQueueExpiring dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_expiring_facts dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail ltac:(lia))). split; [lia|exact PreH40]. }
  subst source_day. apply stock_sell_queue_ready_math; [lia|].
  eapply Legacy.StockSellQueueExpiring_head_bounded__sell_expire; [exact Hexp|lia|lia].
Qed.

Lemma proof_of_maximum_profit_entail_wit_18_2_split_goal_2 : maximum_profit_entail_wit_18_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hexp : Legacy.StockSellQueueExpiring dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_expiring_facts dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail ltac:(lia))). split; [lia|exact PreH40]. }
  unfold Legacy.StockSellQueueExpiring in Hexp.
  destruct Hexp as [HQ|HQ]; unfold Legacy.StockSellQueue in HQ;
    destruct HQ as [_ [Helems _]];
    specialize (Helems head ltac:(lia));
    unfold StockFiniteIndexInWindow in Helems; lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_18_2 : maximum_profit_entail_wit_18_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_18_2_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_18_2_split_goal_2.
Qed.

Lemma proof_of_maximum_profit_entail_wit_19_1 : maximum_profit_entail_wit_19_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit dp_l days max_stock)); split; assumption. }
  assert (Hsrc : 0 <= source_day < Zlength dp_l) by lia.
  pose proof (proj2 Hshape source_day ltac:(lia)) as Hrow.
  assert (Hdefault : Znth source_day dp_l inhabitant = Znth source_day dp_l nil).
  { apply Znth_indep. exact Hsrc. }
  rewrite Hdefault in *.
  assert (HQ : Legacy.StockSellQueue dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_ready_facts dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail ltac:(lia))). split; [lia|assumption]. }
  assert (HP : StockSellQueuePopping dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail).
  { apply (proj1 (stock_sell_queue_popping_facts dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail ltac:(lia))).
    eapply Legacy.StockSellQueue_begin_popping__sell_pop_append; try lia.
    - unfold Legacy.STOCK_NEG_INF. congruence.
    - replace (j+1+1) with (j+2) by lia. exact HQ. }
  assert (Hrange : forall pos, head <= pos < tail -> 0 <= Znth pos queue_l 0 <= max_stock).
  { intros pos Hpos. destruct HQ as [_ [Hv _]]. specialize (Hv pos Hpos).
    unfold Legacy.StockFiniteIndexInWindow in Hv. rewrite Hrow in Hv. lia. }
  Exists queue_l dp_l. rewrite Hdefault.
  split_pure_spatial.
  2: { split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia;
       try (pose proof (Hrange (tail-1) ltac:(lia)); lia);
       try (pose proof (Hrange (tail-1-1) ltac:(lia)); lia).
       all: match goal with
       | |- Forall ?P (sublist ?h ?t ?q) =>
          apply (proj2 (stock_Forall_sublist P q h t ltac:(lia) ltac:(lia)));
          intros pos Hpos; pose proof (Hrange pos ltac:(lia)); lia
       end. }
  assert (Haddr : (&("dp")) + source_day * width * sizeof(INT) + (j+1) * sizeof(INT) =
    (&("dp")) + (source_day * width + (j+1)) * sizeof(INT)) by lia.
  rewrite <- Haddr.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    ((&("dp")) + source_day * width * sizeof(INT)) (j+1) width
    (Znth (j+1) (Znth source_day dp_l nil) 0) (Znth source_day dp_l nil)).
  1: { dump_pre_spatial. lia. }
  rewrite replace_Znth_Znth by (rewrite Hrow; lia).
  pose proof (IntArray2.missing_i_merge_to_full (&("dp")) source_day (days+1) width dp_l
    (Znth source_day dp_l nil)) as Hmerge.
  change (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) width source_day) width
    (Znth source_day dp_l nil)) with
    (IntArray.full ((&("dp")) + source_day * width * sizeof(INT)) width (Znth source_day dp_l nil)) in Hmerge.
  sep_apply_l_atomic Hmerge.
  1: { dump_pre_spatial. lia. }
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_maximum_profit_entail_wit_19_2 : maximum_profit_entail_wit_19_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit dp_l days max_stock)); split; assumption. }
  assert (Hsrc : 0 <= source_day < Zlength dp_l) by lia.
  pose proof (proj2 Hshape source_day ltac:(lia)) as Hrow.
  assert (Hdefault : Znth source_day dp_l inhabitant = Znth source_day dp_l nil).
  { apply Znth_indep. exact Hsrc. }
  rewrite Hdefault in *.
  assert (HQ : Legacy.StockSellQueue dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_ready_facts dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail ltac:(lia))). split; [lia|assumption]. }
  assert (HP : StockSellQueuePopping dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail).
  { apply (proj1 (stock_sell_queue_popping_facts dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail ltac:(lia))).
    eapply Legacy.StockSellQueue_begin_popping__sell_pop_append; try lia.
    - unfold Legacy.STOCK_NEG_INF. congruence.
    - replace (j+1+1) with (j+2) by lia. exact HQ. }
  assert (Hrange : forall pos, head <= pos < tail -> 0 <= Znth pos queue_l 0 <= max_stock).
  { intros pos Hpos. destruct HQ as [_ [Hv _]]. specialize (Hv pos Hpos).
    unfold Legacy.StockFiniteIndexInWindow in Hv. rewrite Hrow in Hv. lia. }
  Exists queue_l dp_l. rewrite Hdefault.
  split_pure_spatial.
  2: { split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia;
       try (pose proof (Hrange (tail-1) ltac:(lia)); lia);
       try (pose proof (Hrange (tail-1-1) ltac:(lia)); lia).
       all: match goal with
       | |- Forall ?P (sublist ?h ?t ?q) =>
          apply (proj2 (stock_Forall_sublist P q h t ltac:(lia) ltac:(lia)));
          intros pos Hpos; pose proof (Hrange pos ltac:(lia)); lia
       end. }
  assert (Haddr : (&("dp")) + source_day * width * sizeof(INT) + (j+1) * sizeof(INT) =
    (&("dp")) + (source_day * width + (j+1)) * sizeof(INT)) by lia.
  rewrite <- Haddr.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    ((&("dp")) + source_day * width * sizeof(INT)) (j+1) width
    (Znth (j+1) (Znth source_day dp_l nil) 0) (Znth source_day dp_l nil)).
  1: { dump_pre_spatial. lia. }
  rewrite replace_Znth_Znth by (rewrite Hrow; lia).
  pose proof (IntArray2.missing_i_merge_to_full (&("dp")) source_day (days+1) width dp_l
    (Znth source_day dp_l nil)) as Hmerge.
  change (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) width source_day) width
    (Znth source_day dp_l nil)) with
    (IntArray.full ((&("dp")) + source_day * width * sizeof(INT)) width (Znth source_day dp_l nil)) in Hmerge.
  sep_apply_l_atomic Hmerge.
  1: { dump_pre_spatial. lia. }
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_maximum_profit_entail_wit_20_1 : maximum_profit_entail_wit_20_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit dp_l days max_stock)); split; assumption. }
  assert (Hsrc : 0 <= source_day < Zlength dp_l) by lia.
  pose proof (proj2 Hshape source_day ltac:(lia)) as Hrow.
  assert (Hdefault : Znth source_day dp_l inhabitant = Znth source_day dp_l nil).
  { apply Znth_indep. exact Hsrc. }
  rewrite Hdefault in *.
  assert (HQ : Legacy.StockSellQueuePopping dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_popping_facts dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail ltac:(lia))). split; [lia|assumption]. }
  assert (HP : StockSellQueuePopping dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head (tail-1)).
  { apply (proj1 (stock_sell_queue_popping_facts dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head (tail-1) ltac:(lia))).
    eapply Legacy.StockSellQueuePopping_drop_tail__sell_pop_append; [exact HQ|lia|].
    unfold Legacy.StockSellScore. rewrite <- (PreH28 ltac:(lia)). rewrite PreH27 in PreH2. exact PreH2. }
  assert (Hrange : forall pos, head <= pos < tail -> 0 <= Znth pos queue_l 0 <= max_stock).
  { intros pos Hpos. destruct HQ as [_ [_ [Hv _]]]. specialize (Hv pos Hpos).
    unfold Legacy.StockFiniteIndexInWindow in Hv. rewrite Hrow in Hv. lia. }
  Exists queue_l dp_l. rewrite Hdefault.
  split_pure_spatial.
  2: { split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia;
       try (pose proof (Hrange (tail-1) ltac:(lia)); lia);
       try (pose proof (Hrange (tail-1-1) ltac:(lia)); lia).
       all: match goal with
       | |- Forall ?P (sublist ?h ?t ?q) =>
          apply (proj2 (stock_Forall_sublist P q h t ltac:(lia) ltac:(lia)));
          intros pos Hpos; pose proof (Hrange pos ltac:(lia)); lia
       end. }
  assert (Haddr : (&("dp")) + source_day * width * sizeof(INT) + last_index * sizeof(INT) =
    (&("dp")) + (source_day * width + last_index) * sizeof(INT)) by lia.
  rewrite <- Haddr.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    ((&("dp")) + source_day * width * sizeof(INT)) last_index width
    (Znth last_index (Znth source_day dp_l nil) 0) (Znth source_day dp_l nil)).
  1: { dump_pre_spatial. lia. }
  rewrite replace_Znth_Znth by (rewrite Hrow; lia).
  pose proof (IntArray2.missing_i_merge_to_full (&("dp")) source_day (days+1) width dp_l
    (Znth source_day dp_l nil)) as Hmerge.
  change (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) width source_day) width
    (Znth source_day dp_l nil)) with
    (IntArray.full ((&("dp")) + source_day * width * sizeof(INT)) width (Znth source_day dp_l nil)) in Hmerge.
  sep_apply_l_atomic Hmerge.
  1: { dump_pre_spatial. lia. }
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_maximum_profit_entail_wit_20_2 : maximum_profit_entail_wit_20_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit dp_l days max_stock)); split; assumption. }
  assert (Hsrc : 0 <= source_day < Zlength dp_l) by lia.
  pose proof (proj2 Hshape source_day ltac:(lia)) as Hrow.
  assert (Hdefault : Znth source_day dp_l inhabitant = Znth source_day dp_l nil).
  { apply Znth_indep. exact Hsrc. }
  rewrite Hdefault in *.
  assert (HQ : Legacy.StockSellQueuePopping dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail).
  { apply (proj2 (stock_sell_queue_popping_facts dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail ltac:(lia))). split; [lia|assumption]. }
  assert (HP : StockSellQueuePopping dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head (tail-1)).
  { apply (proj1 (stock_sell_queue_popping_facts dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head (tail-1) ltac:(lia))).
    eapply Legacy.StockSellQueuePopping_drop_tail__sell_pop_append; [exact HQ|lia|].
    unfold Legacy.StockSellScore. rewrite <- (PreH28 ltac:(lia)). rewrite PreH27 in PreH2. exact PreH2. }
  assert (Hrange : forall pos, head <= pos < tail -> 0 <= Znth pos queue_l 0 <= max_stock).
  { intros pos Hpos. destruct HQ as [_ [_ [Hv _]]]. specialize (Hv pos Hpos).
    unfold Legacy.StockFiniteIndexInWindow in Hv. rewrite Hrow in Hv. lia. }
  Exists queue_l dp_l. rewrite Hdefault.
  split_pure_spatial.
  2: { split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia;
       try (pose proof (Hrange (tail-1) ltac:(lia)); lia);
       try (pose proof (Hrange (tail-1-1) ltac:(lia)); lia).
       all: match goal with
       | |- Forall ?P (sublist ?h ?t ?q) =>
          apply (proj2 (stock_Forall_sublist P q h t ltac:(lia) ltac:(lia)));
          intros pos Hpos; pose proof (Hrange pos ltac:(lia)); lia
       end. }
  assert (Haddr : (&("dp")) + source_day * width * sizeof(INT) + last_index * sizeof(INT) =
    (&("dp")) + (source_day * width + last_index) * sizeof(INT)) by lia.
  rewrite <- Haddr.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    ((&("dp")) + source_day * width * sizeof(INT)) last_index width
    (Znth last_index (Znth source_day dp_l nil) 0) (Znth source_day dp_l nil)).
  1: { dump_pre_spatial. lia. }
  rewrite replace_Znth_Znth by (rewrite Hrow; lia).
  pose proof (IntArray2.missing_i_merge_to_full (&("dp")) source_day (days+1) width dp_l
    (Znth source_day dp_l nil)) as Hmerge.
  change (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) width source_day) width
    (Znth source_day dp_l nil)) with
    (IntArray.full ((&("dp")) + source_day * width * sizeof(INT)) width (Znth source_day dp_l nil)) in Hmerge.
  sep_apply_l_atomic Hmerge.
  1: { dump_pre_spatial. lia. }
  rewrite replace_Znth_Znth by lia.
  cancel.
Qed.

Lemma proof_of_maximum_profit_entail_wit_21_1_split_goal_1 : maximum_profit_entail_wit_21_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_21_1_split_goal_2 : maximum_profit_entail_wit_21_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_21_1_split_goal_3 : maximum_profit_entail_wit_21_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst source_day.
  assert (Hcap : 1 <= sell_cap).
  { rewrite PreH17. apply (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 sell_l) PreH36). lia. }
  apply stock_sell_queue_ready_math; [rewrite Zlength_replace_Znth; lia|].
  apply Legacy.StockSellQueuePending_append__sell_pop_append; [lia|].
  apply (proj2 (stock_sell_queue_pending_facts dp_l queue_l (i-wait_days-1) bid_price (j+1) (j+sell_cap) head tail ltac:(lia))).
  split; [lia|]. unfold StockSellQueuePending. split; [assumption|]. intros. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_21_1 : maximum_profit_entail_wit_21_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_21_1_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_21_1_split_goal_2.
  - Goal_apply proof_of_maximum_profit_entail_wit_21_1_split_goal_3.
Qed.

Lemma proof_of_maximum_profit_entail_wit_21_2 : maximum_profit_entail_wit_21_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsrc : 0 <= source_day < Zlength dp_l) by lia.
  assert (Hdefault : Znth source_day dp_l [] = Znth source_day dp_l inhabitant).
  { apply Legacy.same_index_different_default. exact Hsrc. }
  assert (Hcap : 1 <= sell_cap).
  { rewrite PreH18. apply (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 sell_l) PreH37). lia. }
  assert (Hready : StockSellQueue dp_l (replace_Znth tail (j+1) queue_l)
    source_day bid_price (j+1) (j+sell_cap) head (tail+1)).
  { apply stock_sell_queue_ready_math; [rewrite Zlength_replace_Znth; lia|].
    apply Legacy.StockSellQueuePending_append__sell_pop_append; [lia|].
    unfold Legacy.StockSellQueuePending. split.
    - apply (proj2 (stock_sell_queue_popping_facts dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail ltac:(lia))). split; [lia|assumption].
    - split; [lia|]. intro Hht. unfold Legacy.StockSellScore.
      rewrite <- (PreH27 Hht), Hdefault. rewrite PreH26 in PreH1. lia. }
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)). split; assumption. }
  assert (Hrowlen : Zlength (Znth source_day dp_l inhabitant) = width).
  { rewrite <- Hdefault. destruct Hshape as [_ Hrows]. rewrite Hrows by lia. lia. }
  Exists (replace_Znth tail (j+1) queue_l) dp_l.
  split_pure_spatial.
  -
    pose proof (IntArray.missing_i_merge_to_full
      ((&( "dp" )) + source_day * width * sizeof (INT)) last_index width
      (Znth last_index (Znth source_day dp_l inhabitant) 0)
      (Znth source_day dp_l inhabitant)) as Hcell.
    assert (Haddr : (&( "dp" )) + source_day * width * sizeof (INT) + last_index * sizeof (INT) =
      (&( "dp" )) + (source_day * width + last_index) * sizeof (INT)) by ring.
    rewrite <- Haddr.
    sep_apply_l_atomic Hcell; [try (dump_pre_spatial; lia)|].
    rewrite replace_Znth_Znth by lia.
    pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) source_day (days + 1) width dp_l
      (Znth source_day dp_l inhabitant)) as Htable.
    change (IntArray2.ElemArray.full (IntArray2.row_addr (&( "dp" )) width source_day) width
      (Znth source_day dp_l inhabitant)) with
      (IntArray.full ((&( "dp" )) + source_day * width * sizeof (INT)) width
      (Znth source_day dp_l inhabitant)) in Htable.
    sep_apply_l_atomic Htable; [try (dump_pre_spatial; lia)|].
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try (rewrite Zlength_replace_Znth); lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_22_2 : maximum_profit_entail_wit_22_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsrc : 0 <= source_day < Zlength dp_l) by lia.
  assert (Hdefault : Znth source_day dp_l [] = Znth source_day dp_l inhabitant).
  { apply Legacy.same_index_different_default. exact Hsrc. }
  assert (Hready : StockSellQueue dp_l queue_l source_day bid_price (j+1) (j+sell_cap) head tail).
  { apply stock_sell_queue_ready_math; [lia|].
    apply Legacy.stock_sell_queue_extend_lower_neg_inf__sell_cell_progress.
    - rewrite Hdefault. unfold Legacy.STOCK_NEG_INF. lia.
    - replace (j+1+1) with (j+2) by lia.
      apply (proj2 (stock_sell_queue_ready_facts dp_l queue_l source_day bid_price (j+2) (j+sell_cap) head tail ltac:(lia))). split; [lia|assumption]. }
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)). split; assumption. }
  assert (Hrowlen : Zlength (Znth source_day dp_l inhabitant) = width).
  { rewrite <- Hdefault. destruct Hshape as [_ Hrows]. rewrite Hrows by lia. lia. }
  Exists queue_l dp_l.
  split_pure_spatial.
  -
    pose proof (IntArray.missing_i_merge_to_full
      ((&( "dp" )) + source_day * width * sizeof (INT)) (j+1) width
      (Znth (j+1) (Znth source_day dp_l inhabitant) 0)
      (Znth source_day dp_l inhabitant)) as Hcell.
    assert (Haddr : (&( "dp" )) + source_day * width * sizeof (INT) + (j+1) * sizeof (INT) =
      (&( "dp" )) + (source_day * width + (j+1)) * sizeof (INT)) by ring.
    rewrite <- Haddr.
    sep_apply_l_atomic Hcell; [try (dump_pre_spatial; lia)|].
    rewrite replace_Znth_Znth by lia.
    pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) source_day (days + 1) width dp_l
      (Znth source_day dp_l inhabitant)) as Htable.
    change (IntArray2.ElemArray.full (IntArray2.row_addr (&( "dp" )) width source_day) width
      (Znth source_day dp_l inhabitant)) with
      (IntArray.full ((&( "dp" )) + source_day * width * sizeof (INT)) width
      (Znth source_day dp_l inhabitant)) in Htable.
    sep_apply_l_atomic Htable; [try (dump_pre_spatial; lia)|].
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_23_split_goal_1 : maximum_profit_entail_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  unfold Legacy.StockSellQueue in ReusePreH24.
  destruct ReusePreH24 as [_ [Hentries _]].
  specialize (Hentries head ltac:(lia)).
  destruct Hentries as [_ [Hrow [_ Hbounds]]].
  unfold Legacy.StockTableShape in ReusePreH25.
  destruct ReusePreH25 as [_ Hshape].
  specialize (Hshape ((i - wait_days) - 1) ltac:(lia)).
  rewrite Hshape in Hrow.
  lia.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_23_split_goal_2 : maximum_profit_entail_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  unfold Legacy.StockSellQueue in ReusePreH24.
  destruct ReusePreH24 as [_ [Hentries _]].
  specialize (Hentries head ltac:(lia)).
  destruct Hentries as [Hidx _].
  exact Hidx.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_23_split_goal_3 : maximum_profit_entail_wit_23_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  unfold Legacy.StockInputsBounded in ReusePreH22.
  destruct ReusePreH22 as [_ [_ [_ [_ [_ [_ Hinput]]]]]].
  specialize (Hinput i ltac:(lia)).
  destruct Hinput as [Hbid [Hask _]].
  rewrite <- PreH17 in Hbid.
  lia.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_23_split_goal_4 : maximum_profit_entail_wit_23_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  unfold Legacy.StockInputsBounded in ReusePreH22.
  destruct ReusePreH22 as [_ [_ [_ [_ [_ [_ Hinput]]]]]].
  specialize (Hinput i ltac:(lia)).
  destruct Hinput as [Hbid _].
  rewrite <- PreH17 in Hbid.
  lia.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_23 : maximum_profit_entail_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_23_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_23_split_goal_2.
  - Goal_apply proof_of_maximum_profit_entail_wit_23_split_goal_3.
  - Goal_apply proof_of_maximum_profit_entail_wit_23_split_goal_4.
Qed.

Lemma proof_of_maximum_profit_entail_wit_24 : maximum_profit_entail_wit_24.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH26 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH27 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH28 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH29 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  Exists queue_l dp_l.
  split_pure_spatial.
  2: (split_pures; try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
stock_weaken__sell_cell ())).
  all: try (dump_pre_spatial; try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
stock_weaken__sell_cell ())).
  all: try assumption; try lia.
  pose proof
    (IntArray.missing_i_merge_to_full
       ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof (INT)) best_index width
       (Znth best_index (Znth ((i - wait_days) - 1) dp_l inhabitant) 0)
       (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hrowmerge.
  assert (Hcell_addr :
    (&( "dp" )) + ((i - wait_days) - 1) * width * sizeof (INT) + best_index * sizeof (INT) =
    (&( "dp" )) + (((i - wait_days) - 1) * width + best_index) * sizeof (INT)) by lia.
  rewrite <- Hcell_addr.
  sep_apply Hrowmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  pose proof
    (IntArray2.missing_i_merge_to_full
       (&( "dp" )) ((i - wait_days) - 1) (days + 1) width dp_l
       (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Htablemerge.
  change
    (IntArray2.ElemArray.full
       (IntArray2.row_addr (&( "dp" )) width ((i - wait_days) - 1)) width
       (Znth ((i - wait_days) - 1) dp_l inhabitant))
    with
    (IntArray.full
       ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof (INT)) width
       (Znth ((i - wait_days) - 1) dp_l inhabitant))
    in Htablemerge.
  sep_apply Htablemerge; try lia.
  rewrite replace_Znth_Znth by lia.
  cancel.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_25_1 : maximum_profit_entail_wit_25_1.
Proof.

  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH25 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH26 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH28 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH29 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  pose proof ReusePreH25 as Hinput_bounds0.
  unfold Legacy.StockInputsBounded in Hinput_bounds0.
  destruct Hinput_bounds0 as [_ [_ [_ [_ [_ [_ Hinput_at0]]]]]].
  specialize (Hinput_at0 i ltac:(lia)).
  destruct Hinput_at0 as
    [Hbid_bounds0 [Hask_bound0 [_ Hsell_bounds0]]].
  rewrite <- PreH23 in Hbid_bounds0.
  rewrite <- PreH24 in Hsell_bounds0.
  pose proof ReusePreH26 as Hprogress_bounds0.
  unfold Legacy.StockSellProgress in Hprogress_bounds0.
  destruct Hprogress_bounds0 as
    [_ [_ [Hsource_eq0 [Hsource_range0 _]]]].
  assert (Hpost :
    Legacy.StockSellProgress ap_l bp_l buy_l sell_l (replace_Znth i (replace_Znth j sell_candidate (Znth i dp_l inhabitant)) dp_l)
      max_stock wait_days i (i - wait_days - 1) (j-1) /\
    Legacy.StockSellQueue (replace_Znth i (replace_Znth j sell_candidate (Znth i dp_l inhabitant)) dp_l) queue_l (i - wait_days - 1) bid_price
      ((j-1)+2) (((j-1)+sell_cap)+1) head tail /\
    Legacy.StockTableShape (replace_Znth i (replace_Znth j sell_candidate (Znth i dp_l inhabitant)) dp_l) days max_stock).
  { split; [|split].
  3: {
    unfold Legacy.StockTableShape in *.
    destruct ReusePreH29 as [Htable_len Hrow_len].
    split.
    - rewrite Zlength_replace_Znth. exact Htable_len.
    - intros row Hrow.
      destruct (Z.eq_dec row i) as [-> | Hneq].
      + rewrite Znth_replace_Znth_Same by lia.
        rewrite Zlength_replace_Znth.
        assert (Hi_len : 0 <= i < Zlength dp_l) by
          (rewrite Htable_len; lia).
        rewrite <- (Legacy.same_index_different_default i dp_l
          inhabitant) by exact Hi_len.
        apply Hrow_len. lia.
      + rewrite Znth_replace_Znth_Diff by lia.
        apply Hrow_len. lia.
  }
  2: {
    replace (j - 1 + 2) with (j + 1) by lia.
    replace (j - 1 + sell_cap + 1) with (j + sell_cap) by lia.
    assert (Hsrc: 0 <= ((i - wait_days) - 1) < Zlength dp_l).
    { unfold Legacy.StockTableShape in ReusePreH29. lia. }
    unfold Legacy.StockSellQueue in *.
    destruct ReusePreH28 as [Hheadtail [Hentries [Horder Hcover]]].
    split; [exact Hheadtail |].
    split; [intros pos Hpos |].
    + specialize (Hentries pos Hpos).
      destruct Hentries as [Hnonneg [Hlen [Hninf Hrange]]].
      split; [exact Hnonneg |].
      split.
      * rewrite Znth_replace_Znth_Diff.
        -- exact Hlen.
        -- unfold Legacy.StockTableShape in ReusePreH29. lia.
        -- exact Hsrc.
        -- lia.
      * split; [| exact Hrange].
        rewrite Znth_replace_Znth_Diff.
        -- exact Hninf.
        -- unfold Legacy.StockTableShape in ReusePreH29. lia.
        -- exact Hsrc.
        -- lia.
    + split.
      * intros left right Hlr.
        destruct (Horder left right Hlr) as [Horder_stock Horder_score].
        split; [exact Horder_stock |].
        unfold Legacy.StockSellScore.
        rewrite Znth_replace_Znth_Diff.
        -- unfold Legacy.StockSellScore in Horder_score. exact Horder_score.
        -- unfold Legacy.StockTableShape in ReusePreH29. lia.
        -- exact Hsrc.
        -- lia.
      * intros candidate Hcandidate.
        destruct Hcandidate as [Hnonneg [Hlen [Hninf Hrange]]].
        unfold Legacy.StockTableShape in ReusePreH29.
        destruct ReusePreH29 as [Htable_len _].
        assert (Hsource_row :
          Znth ((i - wait_days) - 1)
            (replace_Znth i
               (replace_Znth j sell_candidate
                  (Znth i dp_l inhabitant)) dp_l) (@nil Z) =
          Znth ((i - wait_days) - 1) dp_l (@nil Z)).
        { rewrite Znth_replace_Znth_Diff.
          - reflexivity.
          - rewrite Htable_len. lia.
          - exact Hsrc.
          - lia. }
        try rewrite Hsource_row in Hlen, Hninf.
        unfold Legacy.StockSellScore.
        try rewrite Hsource_row.
        apply Hcover.
        repeat split; try assumption; lia.
  }
  unfold Legacy.StockSellProgress in ReusePreH26 |- *.
  destruct ReusePreH26 as [Hdone [Hday [Hsource [Hsrange
      [Hjrange [Hcopy [Hcells Hlast]]]]]]].
    unfold Legacy.StockSellQueue in ReusePreH28.
    destruct ReusePreH28 as [Hht [Hentries [Horder Hcover]]].
    pose proof (Hentries head ltac:(lia)) as Hbest.
    destruct Hbest as [Hbest0 [Hbestlen [Hbestfinite Hbestrange]]].
    rewrite <- PreH19 in Hbest0, Hbestlen, Hbestfinite, Hbestrange.
    unfold Legacy.StockDaysDone in Hdone.
    destruct Hdone as [Hshape [Hbounded [Hdone0 Hportfolio]]].
    unfold Legacy.StockTableShape in Hshape.
    destruct Hshape as [Htablelen Hrowlen].
    assert (Hasklen : Zlength ap_l = days).
    { pose proof ReusePreH25 as Hinputs_copy.
      unfold Legacy.StockInputsBounded in Hinputs_copy. tauto. }
    rewrite Hasklen in Htablelen, Hrowlen, Hbounded.
    assert (Hirow : 0 <= i < Zlength dp_l) by (rewrite Htablelen; lia).
    assert (Hsrcrow : 0 <= ((i - wait_days) - 1) < Zlength dp_l) by
      (rewrite Htablelen; lia).
    assert (Hrowi : Zlength (Znth i dp_l (@nil Z)) = max_stock + 1).
    { apply Hrowlen. lia. }
    assert (Hsrcdefault :
      Znth ((i - wait_days) - 1) dp_l inhabitant =
      Znth ((i - wait_days) - 1) dp_l (@nil Z)).
    { symmetry. apply Legacy.same_index_different_default. exact Hsrcrow. }
    assert (Hidefault :
      Znth i dp_l inhabitant = Znth i dp_l (@nil Z)).
    { symmetry. apply Legacy.same_index_different_default. exact Hirow. }
    assert (Hfeasible : Legacy.StockFeasiblePortfolio ap_l bp_l buy_l sell_l
      max_stock wait_days ((i - wait_days) - 1) best_index
      (Znth best_index (Znth ((i - wait_days) - 1) dp_l (@nil Z)) 0)).
    { pose proof (Hportfolio ((i - wait_days) - 1) best_index ltac:(lia)
        ltac:(lia)) as Hvalue.
      unfold Legacy.StockPortfolioValue in Hvalue.
      destruct Hvalue as [_ [[Hneg Hnone] | [Hfeas _]]].
      - exfalso. apply Hbestfinite. exact Hneg.
      - exact Hfeas. }
    assert (Hnewhist : Legacy.StockTradingHistory ap_l bp_l buy_l sell_l
      max_stock wait_days i j sell_candidate).
    { unfold Legacy.StockFeasiblePortfolio in Hfeasible.
      destruct Hfeasible as [[Hstock0 Hprofit0] |
        [last_day [[Hlastlo Hlasthi] Hhist]]].
      - subst best_index.
        exfalso. lia.
      - rewrite Hsrcdefault in PreH37.
        rewrite PreH23 in PreH37.
        replace j with (best_index - (best_index - j)) by lia.
        replace sell_candidate with
          (Znth best_index (Znth ((i - wait_days) - 1) dp_l (@nil Z)) 0 +
           (best_index - j) * Znth (i - 1) bp_l 0) by lia.
        eapply Legacy.StockTradingHistory_sell with
          (previous_day := last_day) (previous_stock := best_index)
          (previous_profit := Znth best_index
             (Znth ((i - wait_days) - 1) dp_l (@nil Z)) 0)
          (amount := best_index - j).
        + exact Hhist.
        + lia.
        + rewrite <- PreH24. lia.
        + lia. }
    assert (Hsellbounded : Legacy.STOCK_NEG_INF <= sell_candidate <= Legacy.STOCK_MAX_PROFIT).
    { pose proof (stock_trading_history_profit_bound__sell_cell_progress
        ap_l bp_l buy_l sell_l max_stock wait_days i j
        sell_candidate days ReusePreH25 PreH8 PreH12 Hnewhist) as Hb.
      unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *.
      nia. }
    assert (Hshape' : Legacy.StockTableShape
      (replace_Znth i
        (replace_Znth j sell_candidate
          (Znth i dp_l inhabitant)) dp_l)
      days max_stock).
    { unfold Legacy.StockTableShape. split.
      - rewrite Zlength_replace_Znth. exact Htablelen.
      - intros row Hrow.
        destruct (Z.eq_dec row i) as [-> | Hneq].
        + rewrite Znth_replace_Znth_Same by exact Hirow.
          rewrite Zlength_replace_Znth, Hidefault. exact Hrowi.
        + rewrite Znth_replace_Znth_Diff by (try rewrite Htablelen; lia).
          apply Hrowlen. lia. }
    assert (Hbounded' : Legacy.StockTableValuesBounded
      (replace_Znth i
        (replace_Znth j sell_candidate
          (Znth i dp_l inhabitant)) dp_l)
      days max_stock).
    { unfold Legacy.StockTableValuesBounded in *.
      intros row stock Hrow Hstock.
      destruct (Z.eq_dec row i) as [-> | Hneq].
      - rewrite Znth_replace_Znth_Same by exact Hirow.
        destruct (Z.eq_dec stock j) as [-> | Hstockneq].
        + rewrite Znth_replace_Znth_Same by (rewrite Hidefault, Hrowi; lia).
          exact Hsellbounded.
        + rewrite Znth_replace_Znth_Diff by
            (try rewrite Hidefault, Hrowi; lia).
          rewrite Hidefault. apply Hbounded; lia.
      - rewrite Znth_replace_Znth_Diff by (try rewrite Htablelen; lia).
        apply Hbounded; lia. }
    assert (Hdone' : Legacy.StockDaysDone ap_l bp_l buy_l sell_l
      (replace_Znth i
        (replace_Znth j sell_candidate
          (Znth i dp_l inhabitant)) dp_l)
      max_stock wait_days i).
    { unfold Legacy.StockDaysDone. rewrite Hasklen.
      split; [exact Hshape' |].
      split; [exact Hbounded' |]. split; [exact Hdone0 |].
      intros row stock Hrow Hstock.
      rewrite Znth_replace_Znth_Diff by (try rewrite Htablelen; lia).
      apply Hportfolio; lia. }
    assert (Hsource_new : Znth ((i - wait_days) - 1)
      (replace_Znth i
        (replace_Znth j sell_candidate
          (Znth i dp_l inhabitant)) dp_l) (@nil Z) =
      Znth ((i - wait_days) - 1) dp_l (@nil Z)).
    { rewrite Znth_replace_Znth_Diff by (try rewrite Htablelen; lia).
      reflexivity. }
    assert (Hprev_new : Znth (i - 1)
      (replace_Znth i
        (replace_Znth j sell_candidate
          (Znth i dp_l inhabitant)) dp_l) (@nil Z) =
      Znth (i - 1) dp_l (@nil Z)).
    { rewrite Znth_replace_Znth_Diff by (try rewrite Htablelen; lia).
      reflexivity. }
  split; [exact Hdone' |]. split; [exact Hday |].
  split; [exact Hsource |]. split; [exact Hsrange |].
  split; [lia |]. split.
  - intros stock Hstock.
      rewrite Znth_replace_Znth_Same by exact Hirow.
      rewrite Znth_replace_Znth_Diff by
        (try rewrite Hidefault, Hrowi; lia).
      rewrite Hidefault.
      rewrite Znth_replace_Znth_Diff by (try rewrite Htablelen; lia).
      apply Hcopy. lia.
  - split.
    + intros stock Hstock.
      destruct (Z.eq_dec stock j) as [-> | Hneq].
      { rewrite Znth_replace_Znth_Same by exact Hirow.
        rewrite Znth_replace_Znth_Same by
          (rewrite Hidefault, Hrowi; lia).
        unfold Legacy.StockSellCellValue. split.
        -- exists (best_index - j). unfold Legacy.StockSellCandidate. right.
           split; [rewrite <- PreH24; lia |].
           split; [lia |]. split.
           ++ replace (j + (best_index - j)) with best_index by lia.
              try rewrite Hsource_new. exact Hbestfinite.
           ++ rewrite Znth_replace_Znth_Diff by
                (try rewrite Htablelen; lia).
              rewrite PreH37, PreH23.
              replace (j + (best_index - j)) with best_index by lia.
              rewrite Hsrcdefault. ring.
        -- intros amount candidate Hcand.
           unfold Legacy.StockSellCandidate in Hcand.
           destruct Hcand as [[Hzero Hval] |
             [Hamount [Hstockbound [Hfinite Hval]]]].
           ++ subst amount candidate.
              rewrite Hprev_new in *.
              specialize (Hcopy j ltac:(lia)).
              rewrite <- Hcopy, <- Hidefault. lia.
           ++ assert (Hwindow : Legacy.StockFiniteIndexInWindow dp_l ((i - wait_days) - 1)
                (j + 1) (j + sell_cap) (j + amount)).
               { unfold Legacy.StockFiniteIndexInWindow.
                 split; [lia |].
                 split.
                 - pose proof (Hrowlen ((i - wait_days) - 1) ltac:(lia)) as Hsrclen.
                   rewrite Hsrclen. lia.
                 - split.
                   + try rewrite Hsource_new in Hfinite. exact Hfinite.
                   + split; [lia |].
                     rewrite PreH24. lia. }
              destruct (Hcover (j + amount) Hwindow) as
                [pos [Hpos [Hindex Hscore]]].
              assert (Hheadscore : Legacy.StockSellScore dp_l ((i - wait_days) - 1) bid_price
                (Znth pos queue_l 0) <=
                Legacy.StockSellScore dp_l ((i - wait_days) - 1) bid_price best_index).
              { destruct (Z.eq_dec pos head) as [-> | Hneqpos].
                - rewrite PreH19. lia.
                - destruct (Horder head pos ltac:(lia)) as [_ Hord].
                  rewrite <- PreH19 in Hord. lia. }
              unfold Legacy.StockSellScore in *.
              try rewrite Hsource_new in Hval.
              rewrite <- PreH23 in Hval.
              rewrite Hsrcdefault in PreH37.
              lia. }
      { rewrite Znth_replace_Znth_Same by exact Hirow.
         rewrite Znth_replace_Znth_Diff by
           (try rewrite Hidefault, Hrowi; lia).
         rewrite Hidefault.
         rewrite Hidefault in Hsource_new, Hprev_new.
         specialize (Hcells stock ltac:(lia)).
         unfold Legacy.StockSellCellValue, Legacy.StockSellCandidate in *.
         try rewrite Hsource_new, Hprev_new.
         exact Hcells. }
    + rewrite Znth_replace_Znth_Same by exact Hirow.
      rewrite Znth_replace_Znth_Diff by
        (try rewrite Hidefault, Hrowi; lia).
      rewrite Hidefault.
      rewrite Hidefault in Hprev_new.
      rewrite Hprev_new. exact Hlast.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).

  }
  destruct Hpost as [Hprogress_new [Hqueue_new Hshape_new]].
  Exists queue_l (replace_Znth i
    (replace_Znth j sell_candidate
      (Znth i dp_l inhabitant)) dp_l).
  split_pure_spatial.
  - pose proof
    (IntArray.missing_i_merge_to_full
       ((&( "dp" )) + i * width * sizeof (INT)) j width sell_candidate
       (Znth i dp_l inhabitant)) as Hrowmerge.
  assert (Hcell_addr :
    (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
    (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia.
  rewrite <- Hcell_addr.
  sep_apply Hrowmerge; try lia.
  pose proof
    (IntArray2.missing_i_merge_to_full
       (&( "dp" )) i (days + 1) width dp_l
       (replace_Znth j sell_candidate
         (Znth i dp_l inhabitant))) as Htablemerge.
  change
    (IntArray2.ElemArray.full
       (IntArray2.row_addr (&( "dp" )) width i) width
       (replace_Znth j sell_candidate
         (Znth i dp_l inhabitant)))
    with
    (IntArray.full
       ((&( "dp" )) + i * width * sizeof (INT)) width
       (replace_Znth j sell_candidate
         (Znth i dp_l inhabitant)))
    in Htablemerge.
  sep_apply Htablemerge; try lia.
  cancel.
  - split_pures.
    all: dump_pre_spatial.
    Unshelve.
  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).

Qed.

Lemma proof_of_maximum_profit_entail_wit_25_2 : maximum_profit_entail_wit_25_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH25 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH26 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH28 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH29 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (Hprogress' : Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l
    max_stock wait_days i ((i - wait_days) - 1) (j - 1)).
  { unfold Legacy.StockSellProgress in ReusePreH26 |- *.
    destruct ReusePreH26 as [Hdone [Hday [Hsource [Hsrange
      [Hjrange [Hcopy [Hcells Hlast]]]]]]].
    unfold Legacy.StockSellQueue in ReusePreH28.
    destruct ReusePreH28 as [Hht [Hentries [Horder Hcover]]].
    unfold Legacy.StockTableShape in ReusePreH29.
    destruct ReusePreH29 as [Htablelen Hrowlen].
    assert (Hsrcrow : 0 <= ((i - wait_days) - 1) < Zlength dp_l) by
      (rewrite Htablelen; lia).
    assert (Hirow : 0 <= i < Zlength dp_l) by
      (rewrite Htablelen; lia).
    assert (Hsrcdefault :
      Znth ((i - wait_days) - 1) dp_l inhabitant =
      Znth ((i - wait_days) - 1) dp_l (@nil Z)).
    { symmetry. apply Legacy.same_index_different_default. exact Hsrcrow. }
    assert (Hidefault :
      Znth i dp_l inhabitant = Znth i dp_l (@nil Z)).
    { symmetry. apply Legacy.same_index_different_default. exact Hirow. }
    split; [exact Hdone |].
    split; [exact Hday |].
    split; [exact Hsource |].
    split; [exact Hsrange |].
    split; [lia |].
    split.
    - intros stock Hstock. apply Hcopy. lia.
    - split.
      + intros stock Hstock.
        destruct (Z.eq_dec stock j) as [-> | Hneq].
        { unfold Legacy.StockSellCellValue, Legacy.StockSellCandidate.
          split.
          - exists 0. left. split; [lia |]. apply Hcopy. lia.
          - intros amount candidate Hcand.
            destruct Hcand as [[Hzero Hval] |
              [Hamount [Hstockbound [Hfinite Hval]]]].
            + subst amount candidate. specialize (Hcopy j ltac:(lia)). lia.
            + assert (Hwindow : Legacy.StockFiniteIndexInWindow dp_l ((i - wait_days) - 1)
                 (j + 1) (j + sell_cap) (j + amount)).
              { unfold Legacy.StockFiniteIndexInWindow.
                split; [lia |]. split.
                - pose proof (Hrowlen ((i - wait_days) - 1) ltac:(lia)) as Hsrclen.
                  rewrite Hsrclen. lia.
                - split; [exact Hfinite |].
                  split; [lia |]. rewrite PreH24. lia. }
              destruct (Hcover (j + amount) Hwindow) as
                [pos [Hpos [Hindex Hscore]]].
              assert (Hheadscore : Legacy.StockSellScore dp_l ((i - wait_days) - 1) bid_price
                (Znth pos queue_l 0) <=
                Legacy.StockSellScore dp_l ((i - wait_days) - 1) bid_price best_index).
              { destruct (Z.eq_dec pos head) as [-> | Hneqpos].
                - rewrite PreH19. lia.
                - destruct (Horder head pos ltac:(lia)) as [_ Hord].
                  rewrite <- PreH19 in Hord. lia. }
              unfold Legacy.StockSellScore in *.
              rewrite Hsrcdefault in PreH37.
              rewrite Hidefault in PreH1.
              rewrite <- PreH23 in Hval.
              lia. }
        { apply Hcells. lia. }
      + exact Hlast. }
  pose proof ReusePreH25 as Hinputs_copy.
  unfold Legacy.StockInputsBounded in Hinputs_copy.
  destruct Hinputs_copy as [_ [_ [_ [_ [_ [_ Hinput_at]]]]]].
  specialize (Hinput_at i ltac:(lia)).
  destruct Hinput_at as [Hbid_bounds [Hask_bounds [_ Hsell_bounds]]].
  rewrite <- PreH23 in Hbid_bounds.
  rewrite <- PreH24 in Hsell_bounds.
  assert (Hsource_pos : 0 < ((i - wait_days) - 1)).
  { unfold Legacy.StockSellProgress in ReusePreH26. tauto. }
  assert (Hsource_eq : ((i - wait_days) - 1) = i - wait_days - 1).
  { unfold Legacy.StockSellProgress in ReusePreH26. tauto. }
  Exists queue_l dp_l.
  split_pure_spatial.
  2: (split_pures; try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
stock_weaken__sell_cell ())).
  all: try (dump_pre_spatial; try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
stock_weaken__sell_cell ())).
  all: try assumption; try lia.
  pose proof
    (IntArray.missing_i_merge_to_full
       ((&( "dp" )) + i * width * sizeof (INT)) j width
       (Znth j (Znth i dp_l inhabitant) 0)
       (Znth i dp_l inhabitant)) as Hrowmerge.
  assert (Hcell_addr :
    (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
    (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia.
  rewrite <- Hcell_addr.
  sep_apply Hrowmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  pose proof
    (IntArray2.missing_i_merge_to_full
       (&( "dp" )) i (days + 1) width dp_l
       (Znth i dp_l inhabitant)) as Htablemerge.
  change
    (IntArray2.ElemArray.full
       (IntArray2.row_addr (&( "dp" )) width i) width
       (Znth i dp_l inhabitant))
    with
    (IntArray.full
       ((&( "dp" )) + i * width * sizeof (INT)) width
       (Znth i dp_l inhabitant))
    in Htablemerge.
  sep_apply Htablemerge; try lia.
  rewrite replace_Znth_Znth by lia.
  cancel.
  Unshelve.
  - replace (j - 1 + 2) with (j + 1) by lia.
    replace (j - 1 + sell_cap + 1) with (j + sell_cap) by lia.
    exact ReusePreH28.
  all: try assumption; try lia; try exact Hprogress'.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_25_3_split_goal_1 : maximum_profit_entail_wit_25_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
stock_weaken__sell_cell ()).
  replace (j - 1 + 2) with (j + 1) by lia.
  replace (j - 1 + sell_cap + 1) with (j + sell_cap) by lia.
  exact ReusePreH24.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_25_3_split_goal_2 : maximum_profit_entail_wit_25_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
stock_weaken__sell_cell ()).
  unfold Legacy.StockInputsBounded in ReusePreH22.
  destruct ReusePreH22 as [Hasklen [Hbidlen [Hbuylen [Hselllen
    [Hdays [Hmaxstock Hinputs]]]]]].
  specialize (Hinputs i ltac:(lia)).
  destruct Hinputs as [Hbid [Hask [Hbuy Hsell]]].
  unfold Legacy.StockSellProgress in ReusePreH23 |- *.
  destruct ReusePreH23 as [Hdone [Hday [Hsource [Hsrange
    [Hjrange [Hcopy [Hcells Hlast]]]]]]].
  split; [exact Hdone |].
  split; [exact Hday |].
  split; [exact Hsource |].
  split; [exact Hsrange |].
  split; [lia |].
  split.
  - intros stock Hstock. apply Hcopy. lia.
  - split.
    + intros stock Hstock.
    destruct (Z.eq_dec stock j) as [-> | Hneq].
      * unfold Legacy.StockSellCellValue, Legacy.StockSellCandidate.
        split.
        -- exists 0. left. split; [lia |]. apply Hcopy. lia.
        -- intros amount candidate Hcand.
           destruct Hcand as [[Hzero Hval] |
             [Hamount [Hstockbound [Hfinite Hval]]]].
           ++ subst amount candidate. specialize (Hcopy j ltac:(lia)). lia.
           ++ unfold Legacy.StockSellQueue in ReusePreH24.
              destruct ReusePreH24 as [_ [_ [_ Hcover]]].
              assert (Hwindow : Legacy.StockFiniteIndexInWindow dp_l ((i - wait_days) - 1)
                (j + 1) (j + sell_cap) (j + amount)).
              { unfold Legacy.StockTableShape in ReusePreH25.
                destruct ReusePreH25 as [_ Hrowlen].
                unfold Legacy.StockFiniteIndexInWindow.
                split; [lia |]. split.
                - pose proof (Hrowlen ((i - wait_days) - 1) ltac:(lia)) as Hsrclen.
                  rewrite Hsrclen. lia.
                - split; [exact Hfinite |].
                  split; [lia |]. rewrite PreH18. lia. }
              destruct (Hcover (j + amount) Hwindow) as [pos [Hpos _]].
              lia.
      * apply Hcells. lia.
    + exact Hlast.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_25_3_split_goal_3 : maximum_profit_entail_wit_25_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  unfold Legacy.StockInputsBounded in ReusePreH22.
  destruct ReusePreH22 as [_ [_ [_ [_ [_ [_ Hinputs]]]]]].
  specialize (Hinputs i ltac:(lia)).
  destruct Hinputs as [[Hbidlo Hbidhi] [Hask [Hbuy [Hselllo Hsellhi]]]].
  unfold Legacy.StockSellProgress in ReusePreH23.
  destruct ReusePreH23 as [_ [_ [_ [_ [Hjrange _]]]]].
  lia.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_25_3_split_goal_4 : maximum_profit_entail_wit_25_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  unfold Legacy.StockInputsBounded in ReusePreH22.
  destruct ReusePreH22 as [_ [_ [_ [_ [_ [_ Hinputs]]]]]].
  specialize (Hinputs i ltac:(lia)).
  destruct Hinputs as [[Hbidlo Hbidhi] [Hask [Hbuy [Hselllo Hsellhi]]]].
  unfold Legacy.StockSellProgress in ReusePreH23.
  destruct ReusePreH23 as [_ [_ [_ [_ [Hjrange _]]]]].
  lia.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_25_3_split_goal_5 : maximum_profit_entail_wit_25_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  unfold Legacy.StockInputsBounded in ReusePreH22.
  destruct ReusePreH22 as [_ [_ [_ [_ [_ [_ Hinputs]]]]]].
  specialize (Hinputs i ltac:(lia)).
  destruct Hinputs as [[Hbidlo Hbidhi] [Hask [Hbuy [Hselllo Hsellhi]]]].
  unfold Legacy.StockSellProgress in ReusePreH23.
  destruct ReusePreH23 as [_ [_ [_ [_ [Hjrange _]]]]].
  lia.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_25_3_split_goal_6 : maximum_profit_entail_wit_25_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH22 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH23 : (Legacy.StockSellProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH24 : (Legacy.StockSellQueue dp_l queue_l ((i - wait_days) - 1) bid_price (j + 1 ) (j + sell_cap ) head tail )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  assert (ReusePreH25 : (Legacy.StockTableShape dp_l days max_stock )) by (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
stock_restore__sell_cell ()).
  unfold Legacy.StockInputsBounded in ReusePreH22.
  destruct ReusePreH22 as [_ [_ [_ [_ [_ [_ Hinputs]]]]]].
  specialize (Hinputs i ltac:(lia)).
  destruct Hinputs as [[Hbidlo Hbidhi] [Hask [Hbuy [Hselllo Hsellhi]]]].
  unfold Legacy.StockSellProgress in ReusePreH23.
  destruct ReusePreH23 as [_ [_ [_ [_ [Hjrange _]]]]].
  lia.

  all: try (let stock_arith__sell_cell := fun dummy => ltac:(unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia) in
let rec stock_restore__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); (stock_restore__sell_cell ())
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; (stock_restore__sell_cell ())
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); (stock_restore__sell_cell ())
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:((stock_arith__sell_cell ())))); split; (stock_restore__sell_cell ())
  end | (split; (stock_restore__sell_cell ()))]) in
let stock_weaken__sell_cell := fun dummy => ltac:(match goal with
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:((stock_arith__sell_cell ())))
  end) in
let rec stock_finish__sell_cell dummy := ltac:(first [assumption | solve [(stock_arith__sell_cell ())] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:((stock_arith__sell_cell ())) ltac:((stock_arith__sell_cell ()))));
             intros; (stock_arith__sell_cell ())]
  end | solve [(stock_weaken__sell_cell ()); assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by (stock_restore__sell_cell ());
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | (stock_arith__sell_cell ())]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; (stock_finish__sell_cell ())
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; (stock_finish__sell_cell ())
  end]) in
stock_finish__sell_cell ()).
Qed.

Lemma proof_of_maximum_profit_entail_wit_25_3 : maximum_profit_entail_wit_25_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_25_3_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_25_3_split_goal_2.
  - Goal_apply proof_of_maximum_profit_entail_wit_25_3_split_goal_3.
  - Goal_apply proof_of_maximum_profit_entail_wit_25_3_split_goal_4.
  - Goal_apply proof_of_maximum_profit_entail_wit_25_3_split_goal_5.
  - Goal_apply proof_of_maximum_profit_entail_wit_25_3_split_goal_6.
Qed.

Lemma proof_of_maximum_profit_entail_wit_26_split_goal_1 : maximum_profit_entail_wit_26_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 unfold StockBuyQueue. cbn [sublist].
 split; [constructor|]. split; [intros; lia|].
 intros c Hc. unfold StockFiniteIndexInWindow in Hc. intuition lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_26_split_goal_2 : maximum_profit_entail_wit_26_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 subst source_day. unfold StockSellProgress in PreH38.
 destruct PreH38 as [Hd [_ [Hcells Hmax]]].
 assert (Hall : forall s, 0 <= s <= max_stock ->
 StockSellCellValue bp_l sell_l dp_l max_stock i (i-wait_days-1) s
 (Znth s (Znth i dp_l []) 0)).
 { intros s Hs. destruct (Z.eq_dec s max_stock) as [->|Hne].
   - apply stock_sell_value_legacy. unfold Legacy.StockSellCellValue.
     split.
     + exists 0. unfold Legacy.StockSellCandidate. left. auto.
     + intros a v Hv. unfold Legacy.StockSellCandidate in Hv.
       destruct Hv as [[_ ->]|[Ha [Hm _]]]; lia.
   - apply Hcells. lia. }
 unfold StockBuyProgress. split; [exact Hd|]. split.
 - intros s Hs. assert (s=0) by lia. subst s.
   apply stock_buy_value_legacy. unfold Legacy.StockBuyCellValue.
   pose proof (proj1 (stock_sell_value_legacy _ _ _ _ _ _ _ _) (Hall 0 ltac:(lia))) as Hzero.
   split; [split|].
   + exists 0. unfold Legacy.StockBuyCandidate. left. auto.
   + intros a v Hv. unfold Legacy.StockBuyCandidate in Hv.
     destruct Hv as [[_ Hv]|[Ha [Hamount _]]]; [|lia].
     destruct Hzero as [_ Hbound]. destruct Hv as [[a0 Ha0] _].
     exact (Hbound a0 v Ha0).
   + eexists. exact Hzero.
 - intros s Hs. apply Hall. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_26_split_goal_3 : maximum_profit_entail_wit_26_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge max_stock) 0 buy_l) PreH35 (i-1) ltac:(lia)). lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_26_split_goal_4 : maximum_profit_entail_wit_26_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 1) 0 buy_l) PreH34 (i-1) ltac:(lia)). lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_26_split_goal_5 : maximum_profit_entail_wit_26_split_goal_5.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 1000) 0 ap_l) PreH32 (i-1) ltac:(lia)). lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_26_split_goal_6 : maximum_profit_entail_wit_26_split_goal_6.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 apply (proj1 (Forall2_nth_iff _ _ _ _ _ 0 0)) in PreH33.
 destruct PreH33 as [_ Hr].
 specialize (Hr (Z.to_nat (i-1)) ltac:(rewrite Zlength_correct in PreH28; lia)).
 change (Znth (i-1) bp_l 0 <= Znth (i-1) ap_l 0) in Hr. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_26 : maximum_profit_entail_wit_26.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_maximum_profit_entail_wit_26_split_goal_1.
 Goal_apply proof_of_maximum_profit_entail_wit_26_split_goal_2.
 Goal_apply proof_of_maximum_profit_entail_wit_26_split_goal_3.
 Goal_apply proof_of_maximum_profit_entail_wit_26_split_goal_4.
 Goal_apply proof_of_maximum_profit_entail_wit_26_split_goal_5.
 Goal_apply proof_of_maximum_profit_entail_wit_26_split_goal_6.
Qed.

Lemma proof_of_maximum_profit_entail_wit_27_split_goal_1 : maximum_profit_entail_wit_27_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 subst source_day. left. exact PreH41.
Qed.

Lemma proof_of_maximum_profit_entail_wit_27 : maximum_profit_entail_wit_27.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_maximum_profit_entail_wit_27_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_28_split_goal_1 : maximum_profit_entail_wit_28_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 subst source_day.
 assert (Hbounds : 0 <= head <= tail) by lia.
 pose proof (proj2 (stock_buy_queue_expiring_facts dp_l queue_l (i-wait_days-1) ask_price (j-buy_cap) (j-2) head tail ltac:(lia)) (conj Hbounds PreH42)) as Hlegacy.
 right.
 eapply stock_buy_queue_ready_math; [lia|].
 eapply buy_expiring_drop__buy_expire; eauto; lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_28 : maximum_profit_entail_wit_28.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_maximum_profit_entail_wit_28_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_29_1_split_goal_1 : maximum_profit_entail_wit_29_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 subst source_day.
 assert (Hbounds : 0 <= head <= tail) by lia.
 pose proof (proj2 (stock_buy_queue_expiring_facts dp_l queue_l (i-wait_days-1) ask_price (j-buy_cap) (j-2) head tail ltac:(lia)) (conj Hbounds PreH41)) as Hlegacy.
 eapply stock_buy_queue_ready_math; [lia|].
 eapply buy_expiring_empty__buy_expire; eauto; lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_29_1 : maximum_profit_entail_wit_29_1.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_maximum_profit_entail_wit_29_1_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_29_2_split_goal_1 : maximum_profit_entail_wit_29_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 subst source_day.
 assert (Hbounds : 0 <= head <= tail) by lia.
 pose proof (proj2 (stock_buy_queue_expiring_facts dp_l queue_l (i-wait_days-1) ask_price (j-buy_cap) (j-2) head tail ltac:(lia)) (conj Hbounds PreH42)) as Hlegacy.
 eapply stock_buy_queue_ready_math; [lia|].
 eapply buy_expiring_bounded__buy_expire; eauto; lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_29_2 : maximum_profit_entail_wit_29_2.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_maximum_profit_entail_wit_29_2_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_30_1 : maximum_profit_entail_wit_30_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH30 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 2 ) head tail )) by (apply (proj2 (Modern.stock_buy_queue_ready_facts dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 2 ) head tail ltac:(lia))); auto).
  assert (ReusePreH31 : (Legacy.StockTableShape dp_l days max_stock )) by (apply (proj2 (Modern.stock_shape_explicit dp_l days max_stock)); auto).
  Exists queue_l dp_l.
  split_pure_spatial.
  - pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) ((i - wait_days) - 1) (days + 1) width dp_l
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hmerge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&( "dp" )) width ((i - wait_days) - 1)) width
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) with
      (IntArray.full ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT ))
        width (Znth ((i - wait_days) - 1) dp_l inhabitant)) in Hmerge.
    pose proof (IntArray.missing_i_merge_to_full
      ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT )) (j - 1) width
      (Znth (j - 1) (Znth ((i - wait_days) - 1) dp_l inhabitant) 0)
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hcell.
    assert (Haddr :
      (&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT ) +
        (j - 1) * sizeof ( INT ) =
      (&( "dp" )) + (((i - wait_days) - 1) * width + (j - 1)) * sizeof ( INT )) by lia.
    rewrite <- Haddr.
    sep_apply Hcell; try lia.
    rewrite replace_Znth_Znth by lia.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption; try lia.
    all: try match goal with
    | |- Modern.StockBuyQueuePopping ?t ?q ?src ?price ?lo ?incoming ?h ?ta =>
      apply (Modern.stock_buy_queue_popping_math t q src price lo incoming h ta ltac:(lia))
    end.
    + unfold Legacy.StockBuyQueue in ReusePreH30.
      destruct ReusePreH30 as [_ [Hvalid _]].
      specialize (Hvalid (tail - 1) ltac:(lia)).
      unfold Legacy.StockFiniteIndexInWindow in Hvalid. tauto.
    + unfold Legacy.StockBuyQueue in ReusePreH30.
      destruct ReusePreH30 as [_ [Hvalid _]].
      specialize (Hvalid (tail - 1) ltac:(lia)).
      destruct Hvalid as [_ [Hlt _]].
      unfold Legacy.StockTableShape in ReusePreH31.
      destruct ReusePreH31 as [_ Hrows].
      specialize (Hrows ((i - wait_days) - 1) ltac:(lia)). rewrite Hrows in Hlt. lia.
    + eapply (Legacy.StockBuyQueue_begin_popping__buy_pop_append
        dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap) (j - 1)
        head tail).
      * lia.
      * unfold Legacy.StockTableShape in ReusePreH31.
        destruct ReusePreH31 as [_ Hrows].
        specialize (Hrows ((i - wait_days) - 1) ltac:(lia)). rewrite Hrows. lia.
      * assert (Hsource_len : 0 <= ((i - wait_days) - 1) < Zlength dp_l).
        { unfold Legacy.StockTableShape in ReusePreH31.
          destruct ReusePreH31 as [Hlen _]. rewrite Hlen. lia. }
        rewrite (Legacy.same_index_different_default ((i - wait_days) - 1) dp_l
          inhabitant Hsource_len).
        unfold Legacy.STOCK_NEG_INF. rewrite <- PreH3. exact PreH2.
      * replace (j - 1 - 1) with (j - 2) by lia. exact ReusePreH30.


Qed.

Lemma proof_of_maximum_profit_entail_wit_30_2 : maximum_profit_entail_wit_30_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH30 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 2 ) head tail )) by (apply (proj2 (Modern.stock_buy_queue_ready_facts dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 2 ) head tail ltac:(lia))); auto).
  assert (ReusePreH31 : (Legacy.StockTableShape dp_l days max_stock )) by (apply (proj2 (Modern.stock_shape_explicit dp_l days max_stock)); auto).
  Exists queue_l dp_l.
  split_pure_spatial.
  - pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) ((i - wait_days) - 1) (days + 1) width dp_l
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hmerge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&( "dp" )) width ((i - wait_days) - 1)) width
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) with
      (IntArray.full ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT ))
        width (Znth ((i - wait_days) - 1) dp_l inhabitant)) in Hmerge.
    pose proof (IntArray.missing_i_merge_to_full
      ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT )) (j - 1) width
      (Znth (j - 1) (Znth ((i - wait_days) - 1) dp_l inhabitant) 0)
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hcell.
    assert (Haddr :
      (&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT ) +
        (j - 1) * sizeof ( INT ) =
      (&( "dp" )) + (((i - wait_days) - 1) * width + (j - 1)) * sizeof ( INT )) by lia.
    rewrite <- Haddr.
    sep_apply Hcell; try lia.
    rewrite replace_Znth_Znth by lia.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption; try lia.
    all: try match goal with
    | |- Modern.StockBuyQueuePopping ?t ?q ?src ?price ?lo ?incoming ?h ?ta =>
      apply (Modern.stock_buy_queue_popping_math t q src price lo incoming h ta ltac:(lia))
    end.
    eapply (Legacy.StockBuyQueue_begin_popping__buy_pop_append
      dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap) (j - 1)
      head tail).
    + lia.
    + unfold Legacy.StockTableShape in ReusePreH31.
      destruct ReusePreH31 as [_ Hrows].
      specialize (Hrows ((i - wait_days) - 1) ltac:(lia)). rewrite Hrows. lia.
    + assert (Hsource_len : 0 <= ((i - wait_days) - 1) < Zlength dp_l).
      { unfold Legacy.StockTableShape in ReusePreH31.
        destruct ReusePreH31 as [Hlen _]. rewrite Hlen. lia. }
      rewrite (Legacy.same_index_different_default ((i - wait_days) - 1) dp_l
        inhabitant Hsource_len).
      unfold Legacy.STOCK_NEG_INF. rewrite <- PreH3. exact PreH2.
    + replace (j - 1 - 1) with (j - 2) by lia. exact ReusePreH30.


Qed.

Lemma proof_of_maximum_profit_entail_wit_31_1 : maximum_profit_entail_wit_31_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH33 : (Legacy.StockBuyQueuePopping dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by (apply (proj2 (Modern.stock_buy_queue_popping_facts dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail ltac:(lia))); auto).
  assert (ReusePreH34 : (Legacy.StockTableShape dp_l days max_stock )) by (apply (proj2 (Modern.stock_shape_explicit dp_l days max_stock)); auto).
  Exists queue_l dp_l.
  split_pure_spatial.
  - pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) ((i - wait_days) - 1) (days + 1) width dp_l
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hmerge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&( "dp" )) width ((i - wait_days) - 1)) width
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) with
      (IntArray.full ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT ))
        width (Znth ((i - wait_days) - 1) dp_l inhabitant)) in Hmerge.
    pose proof (IntArray.missing_i_merge_to_full
      ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT )) last_index width
      (Znth last_index (Znth ((i - wait_days) - 1) dp_l inhabitant) 0)
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hcell.
    assert (Haddr :
      (&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT ) +
        last_index * sizeof ( INT ) =
      (&( "dp" )) + (((i - wait_days) - 1) * width + last_index) * sizeof ( INT )) by lia.
    rewrite <- Haddr.
    sep_apply Hcell; try lia.
    rewrite replace_Znth_Znth by lia.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption; try lia.
    all: try match goal with
    | |- Modern.StockBuyQueuePopping ?t ?q ?src ?price ?lo ?incoming ?h ?ta =>
      apply (Modern.stock_buy_queue_popping_math t q src price lo incoming h ta ltac:(lia))
    end.
    + unfold Legacy.StockBuyQueuePopping in ReusePreH33.
      destruct ReusePreH33 as [_ [_ [Hentries _]]].
      specialize (Hentries (tail - 1 - 1) ltac:(lia)).
      unfold Legacy.StockFiniteIndexInWindow in Hentries. tauto.
    + unfold Legacy.StockBuyQueuePopping in ReusePreH33.
      destruct ReusePreH33 as [_ [_ [Hentries _]]].
      specialize (Hentries (tail - 1 - 1) ltac:(lia)).
      unfold Legacy.StockFiniteIndexInWindow in Hentries.
      unfold Legacy.StockTableShape in ReusePreH34.
      destruct ReusePreH34 as [_ Hrowlen].
      pose proof (Hrowlen ((i - wait_days) - 1) ltac:(lia)) as Hsource_len.
      lia.
    + eapply Legacy.StockBuyQueuePopping_drop_tail__buy_pop_append.
      * exact ReusePreH33.
      * lia.
      * unfold Legacy.StockBuyScore.
        assert (Hsource_len : 0 <= ((i - wait_days) - 1) < Zlength dp_l).
        { unfold Legacy.StockTableShape in ReusePreH34.
          destruct ReusePreH34 as [Hlen _]. rewrite Hlen. lia. }
        rewrite (Legacy.same_index_different_default ((i - wait_days) - 1) dp_l
          inhabitant Hsource_len).
        rewrite <- PreH29.
        rewrite (PreH30 PreH3) in PreH2. exact PreH2.


Qed.

Lemma proof_of_maximum_profit_entail_wit_31_2 : maximum_profit_entail_wit_31_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH33 : (Legacy.StockBuyQueuePopping dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by (apply (proj2 (Modern.stock_buy_queue_popping_facts dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail ltac:(lia))); auto).
  assert (ReusePreH34 : (Legacy.StockTableShape dp_l days max_stock )) by (apply (proj2 (Modern.stock_shape_explicit dp_l days max_stock)); auto).
  Exists queue_l dp_l.
  split_pure_spatial.
  - pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) ((i - wait_days) - 1) (days + 1) width dp_l
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hmerge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&( "dp" )) width ((i - wait_days) - 1)) width
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) with
      (IntArray.full ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT ))
        width (Znth ((i - wait_days) - 1) dp_l inhabitant)) in Hmerge.
    pose proof (IntArray.missing_i_merge_to_full
      ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT )) last_index width
      (Znth last_index (Znth ((i - wait_days) - 1) dp_l inhabitant) 0)
      (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hcell.
    assert (Haddr :
      (&( "dp" )) + ((i - wait_days) - 1) * width * sizeof ( INT ) +
        last_index * sizeof ( INT ) =
      (&( "dp" )) + (((i - wait_days) - 1) * width + last_index) * sizeof ( INT )) by lia.
    rewrite <- Haddr.
    sep_apply Hcell; try lia.
    rewrite replace_Znth_Znth by lia.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption; try lia.
    all: try match goal with
    | |- Modern.StockBuyQueuePopping ?t ?q ?src ?price ?lo ?incoming ?h ?ta =>
      apply (Modern.stock_buy_queue_popping_math t q src price lo incoming h ta ltac:(lia))
    end.
    eapply Legacy.StockBuyQueuePopping_drop_tail__buy_pop_append.
    + exact ReusePreH33.
    + lia.
    + unfold Legacy.StockBuyScore.
      assert (Hsource_len : 0 <= ((i - wait_days) - 1) < Zlength dp_l).
      { unfold Legacy.StockTableShape in ReusePreH34.
        destruct ReusePreH34 as [Hlen _]. rewrite Hlen. lia. }
      rewrite (Legacy.same_index_different_default ((i - wait_days) - 1) dp_l
        inhabitant Hsource_len).
      rewrite <- PreH29.
      rewrite (PreH30 PreH3) in PreH2. exact PreH2.


Qed.

Lemma proof_of_maximum_profit_entail_wit_32_1_split_goal_1 : maximum_profit_entail_wit_32_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_32_1_split_goal_2 : maximum_profit_entail_wit_32_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_32_1_split_goal_3 : maximum_profit_entail_wit_32_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst source_day.
  apply stock_append__buy_append; try lia.
  - pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 1) 0 buy_l) PreH36 (i-1) ltac:(lia)). lia.
  - unfold Modern.StockBuyQueuePending. split; [assumption|]. intros Hlt. lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_32_1 : maximum_profit_entail_wit_32_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_32_1_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_32_1_split_goal_2.
  - Goal_apply proof_of_maximum_profit_entail_wit_32_1_split_goal_3.
Qed.

Lemma proof_of_maximum_profit_entail_wit_32_2 : maximum_profit_entail_wit_32_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsrc : 0 <= source_day < Zlength dp_l) by lia.
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply stock_shape_explicit. split; assumption. }
  assert (Hrow : Zlength (Znth source_day dp_l inhabitant) = max_stock + 1).
  { rewrite <- (same_index_different_default source_day dp_l inhabitant Hsrc).
    apply Hshape. lia. }
  assert (HReady : Modern.StockBuyQueue dp_l (replace_Znth tail (j-1) queue_l)
    source_day ask_price (j-buy_cap) (j-1) head (tail+1)).
  { apply stock_append__buy_append; try lia.
    - pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 1) 0 buy_l) PreH37 (i-1) ltac:(lia)). lia.
    - unfold Modern.StockBuyQueuePending. split; [assumption|].
      intro Hlt. unfold StockBuyScore.
      rewrite (same_index_different_default source_day dp_l inhabitant Hsrc).
      rewrite <- (PreH29 Hlt), <- PreH28. lia. }
  Exists (replace_Znth tail (j - 1) queue_l) dp_l.
  split_pure_spatial.
  - pose proof (IntArray2.missing_i_merge_to_full
      (&( "dp" )) source_day (days + 1) width dp_l
      (Znth source_day dp_l inhabitant)) as Hmerge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&( "dp" )) width source_day) width
      (Znth source_day dp_l inhabitant)) with
      (IntArray.full ((&( "dp" )) + source_day * width * sizeof ( INT ))
        width (Znth source_day dp_l inhabitant)) in Hmerge.
    pose proof (IntArray.missing_i_merge_to_full
      ((&( "dp" )) + source_day * width * sizeof ( INT )) last_index width
      (Znth last_index (Znth source_day dp_l inhabitant) 0)
      (Znth source_day dp_l inhabitant)) as Hcell.
    assert (Haddr :
      (&( "dp" )) + source_day * width * sizeof ( INT ) +
        last_index * sizeof ( INT ) =
      (&( "dp" )) + (source_day * width + last_index) * sizeof ( INT )) by lia.
    rewrite <- Haddr.
    sep_apply Hcell; try lia.
    rewrite replace_Znth_Znth by lia.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption;
      try (rewrite Zlength_replace_Znth; lia); try lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_33_2 : maximum_profit_entail_wit_33_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsrc : 0 <= source_day < Zlength dp_l) by lia.
  assert (Hshape : Legacy.StockTableShape dp_l days max_stock).
  { apply stock_shape_explicit. split; assumption. }
  assert (Hrow : Zlength (Znth source_day dp_l inhabitant) = max_stock + 1).
  { rewrite <- (same_index_different_default source_day dp_l inhabitant Hsrc).
    apply Hshape. lia. }
  assert (HReady : Modern.StockBuyQueue dp_l queue_l source_day ask_price
    (j-buy_cap) (j-1) head tail).
  { apply stock_buy_queue_ready_math; [lia|].
    apply Legacy.StockBuyQueue_extend_invalid__buy_cell_progress.
    - replace (j-1-1) with (j-2) by lia.
      apply (proj2 (stock_buy_queue_ready_facts dp_l queue_l source_day ask_price
        (j-buy_cap) (j-2) head tail ltac:(lia))). split; [lia|assumption].
    - rewrite (same_index_different_default source_day dp_l inhabitant Hsrc). lia.
    - rewrite (same_index_different_default source_day dp_l inhabitant Hsrc).
      unfold STOCK_NEG_INF. lia. }
  Exists queue_l dp_l.
  split_pure_spatial.
  - pose proof
      (IntArray.missing_i_merge_to_full
         ((&( "dp" )) + source_day * width * sizeof (INT)) (j - 1) width
         (Znth (j - 1) (Znth source_day dp_l inhabitant) 0)
         (Znth source_day dp_l inhabitant)) as Hrowmerge.
    assert (Hcell_addr :
      (&( "dp" )) + source_day * width * sizeof (INT) + (j - 1) * sizeof (INT) =
      (&( "dp" )) + (source_day * width + (j - 1)) * sizeof (INT)) by lia.
    rewrite <- Hcell_addr.
    sep_apply Hrowmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    pose proof
      (IntArray2.missing_i_merge_to_full
         (&( "dp" )) source_day (days + 1) width dp_l
         (Znth source_day dp_l inhabitant)) as Htablemerge.
    change
      (IntArray2.ElemArray.full
         (IntArray2.row_addr (&( "dp" )) width source_day) width
         (Znth source_day dp_l inhabitant))
      with
      (IntArray.full
         ((&( "dp" )) + source_day * width * sizeof (INT)) width
         (Znth source_day dp_l inhabitant))
      in Htablemerge.
    sep_apply Htablemerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption;
      try (rewrite Zlength_replace_Znth; lia); try lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_34_split_goal_1 : maximum_profit_entail_wit_34_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  unfold Legacy.StockBuyQueue in ReusePreH25;
  destruct ReusePreH25 as [_ [Hentries _]];
  specialize (Hentries head ltac:(lia));
  unfold Legacy.StockFiniteIndexInWindow in Hentries;
  destruct Hentries as [Hidx [_ [_ [_ Hupper]]]];
  lia;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_34_split_goal_2 : maximum_profit_entail_wit_34_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  unfold Legacy.StockBuyQueue in ReusePreH25;
  destruct ReusePreH25 as [_ [Hentries _]];
  specialize (Hentries head ltac:(lia));
  unfold Legacy.StockFiniteIndexInWindow in Hentries;
  destruct Hentries as [Hidx _];
  exact Hidx;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_34_split_goal_3 : maximum_profit_entail_wit_34_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  unfold Legacy.StockInputsBounded in ReusePreH23;
  destruct ReusePreH23 as [_ [_ [_ [_ [_ [_ Hinput]]]]]];
  specialize (Hinput i ltac:(lia));
  destruct Hinput as [Hbidask [Hask _]];
  rewrite <- PreH18 in Hask;
  exact Hask;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_34_split_goal_4 : maximum_profit_entail_wit_34_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  unfold Legacy.StockInputsBounded in ReusePreH23;
  destruct ReusePreH23 as [_ [_ [_ [_ [_ [_ Hinput]]]]]];
  specialize (Hinput i ltac:(lia));
  destruct Hinput as [Hbidask _];
  rewrite <- PreH18 in Hbidask;
  lia;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_34 : maximum_profit_entail_wit_34.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_34_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_34_split_goal_2.
  - Goal_apply proof_of_maximum_profit_entail_wit_34_split_goal_3.
  - Goal_apply proof_of_maximum_profit_entail_wit_34_split_goal_4.
Qed.

Lemma proof_of_maximum_profit_entail_wit_35 : maximum_profit_entail_wit_35.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH27 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH28 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH29 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH30 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  Exists queue_l dp_l;
  split_pure_spatial;
  [ pose proof
      (IntArray.missing_i_merge_to_full
         ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof (INT)) best_index width
         (Znth best_index (Znth ((i - wait_days) - 1) dp_l inhabitant) 0)
         (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Hrowmerge;
    assert (Hcell_addr :
      (&( "dp" )) + ((i - wait_days) - 1) * width * sizeof (INT) + best_index * sizeof (INT) =
      (&( "dp" )) + (((i - wait_days) - 1) * width + best_index) * sizeof (INT)) by lia;
    rewrite <- Hcell_addr;
    sep_apply Hrowmerge; try lia;
    rewrite replace_Znth_Znth by lia;
    pose proof
      (IntArray2.missing_i_merge_to_full
         (&( "dp" )) ((i - wait_days) - 1) (days + 1) width dp_l
         (Znth ((i - wait_days) - 1) dp_l inhabitant)) as Htablemerge;
    change
      (IntArray2.ElemArray.full
         (IntArray2.row_addr (&( "dp" )) width ((i - wait_days) - 1)) width
         (Znth ((i - wait_days) - 1) dp_l inhabitant))
      with
      (IntArray.full
         ((&( "dp" )) + ((i - wait_days) - 1) * width * sizeof (INT)) width
         (Znth ((i - wait_days) - 1) dp_l inhabitant))
      in Htablemerge;
    sep_apply Htablemerge; try lia;
    rewrite replace_Znth_Znth by lia;
    cancel
  | (split_pures; try stock_weaken tt);
    (dump_pre_spatial; try stock_weaken tt); try assumption; try lia; try reflexivity ];
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_36_1 : maximum_profit_entail_wit_36_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH26 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH27 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH29 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH30 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  assert (Hsrc : 0 <= ((i - wait_days) - 1) < Zlength dp_l) by (unfold Legacy.StockTableShape in ReusePreH30; lia);
  assert (Hirow : 0 <= i < Zlength dp_l) by (unfold Legacy.StockTableShape in ReusePreH30; lia);
  rewrite <- (Legacy.same_index_different_default ((i - wait_days) - 1) dp_l
    inhabitant Hsrc) in PreH38;
  rewrite <- (Legacy.same_index_different_default i dp_l
    inhabitant Hirow) in PreH1;
  assert (Hcell : Legacy.StockBuyCellValue ap_l bp_l buy_l sell_l dp_l
    max_stock i ((i - wait_days) - 1) j buy_candidate) by (eapply Legacy.StockBuyCellValue_improve__buy_cell_progress with
      (queue := queue_l) (price := ask_price) (buy_cap := buy_cap)
      (head := head) (tail := tail) (best := best_index); eauto; try lia);
  pose proof (Legacy.StockBuyProgress_replace_improved_step__buy_semantics
    ap_l bp_l buy_l sell_l dp_l days max_stock wait_days
    i ((i - wait_days) - 1) j buy_candidate ReusePreH26 ltac:(lia) ReusePreH30 ReusePreH27
    ltac:(lia) ltac:(lia) Hcell) as Hstep;
  cbn in Hstep;
  destruct Hstep as [Hprogress Hshape];
  rewrite (Legacy.same_index_different_default i dp_l
    inhabitant Hirow) in Hprogress, Hshape;
  assert (HqueueNext : Legacy.StockBuyQueue
    (replace_Znth i
      (replace_Znth j buy_candidate (Znth i dp_l inhabitant))
      dp_l)
    queue_l ((i - wait_days) - 1) ask_price
    (j + 1 - buy_cap - 1) (j + 1 - 2) head tail) by (replace (j + 1 - buy_cap - 1) with (j - buy_cap) by lia;
    replace (j + 1 - 2) with (j - 1) by lia;
    eapply Legacy.StockBuyQueue_replace_other_row__buy_cell_progress; eauto; lia);
  pose proof ReusePreH26 as Hinputs;
  unfold Legacy.StockInputsBounded in Hinputs;
  destruct Hinputs as [_ [_ [_ [_ [_ [_ Hdayinput]]]]]];
  specialize (Hdayinput i ltac:(lia));
  destruct Hdayinput as [Hbidask [Hask [Hbuy _]]];
  rewrite <- PreH21 in Hbidask, Hask;
  rewrite <- PreH22 in Hbuy;
  pose proof ReusePreH27 as Hprogress0;
  unfold Legacy.StockBuyProgress in Hprogress0;
  destruct Hprogress0 as [_ [_ [Hsource [Hsrange _]]]];
  Exists queue_l (replace_Znth i
    (replace_Znth j buy_candidate (Znth i dp_l inhabitant))
    dp_l);
  split_pure_spatial;
  [ pose proof
      (IntArray.missing_i_merge_to_full
         ((&( "dp" )) + i * width * sizeof (INT)) j width buy_candidate
         (Znth i dp_l inhabitant)) as Hrowmerge;
    assert (Hcell_addr :
      (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
      (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia;
    rewrite <- Hcell_addr;
    sep_apply Hrowmerge; try lia;
    pose proof
      (IntArray2.missing_i_merge_to_full (&( "dp" )) i (days + 1) width dp_l
         (replace_Znth j buy_candidate
           (Znth i dp_l inhabitant))) as Htablemerge;
    change
      (IntArray2.ElemArray.full (IntArray2.row_addr (&( "dp" )) width i) width
        (replace_Znth j buy_candidate
          (Znth i dp_l inhabitant)))
      with
      (IntArray.full ((&( "dp" )) + i * width * sizeof (INT)) width
        (replace_Znth j buy_candidate
          (Znth i dp_l inhabitant))) in Htablemerge;
    sep_apply Htablemerge; try lia;
    cancel
  | (split_pures; try stock_weaken tt);
    (dump_pre_spatial; try stock_weaken tt); try exact HqueueNext; try exact Hprogress;
      try exact Hshape; try assumption; try lia; try reflexivity ];
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_36_2 : maximum_profit_entail_wit_36_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH26 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH27 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH29 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH30 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  assert (Hsrc : 0 <= ((i - wait_days) - 1) < Zlength dp_l) by (unfold Legacy.StockTableShape in ReusePreH30; lia);
  assert (Hirow : 0 <= i < Zlength dp_l) by (unfold Legacy.StockTableShape in ReusePreH30; lia);
  rewrite <- (Legacy.same_index_different_default ((i - wait_days) - 1) dp_l
    inhabitant Hsrc) in PreH38;
  rewrite <- (Legacy.same_index_different_default i dp_l
    inhabitant Hirow) in PreH1;
  assert (Hcell : Legacy.StockBuyCellValue ap_l bp_l buy_l sell_l dp_l
    max_stock i ((i - wait_days) - 1) j (Znth j (Znth i dp_l nil) 0)) by (eapply Legacy.StockBuyCellValue_keep__buy_cell_progress with
      (queue := queue_l) (price := ask_price) (buy_cap := buy_cap)
      (head := head) (tail := tail) (best := best_index)
      (value := buy_candidate); eauto; try lia);
  pose proof (Legacy.StockBuyProgress_step_same__buy_cell_progress
    ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j
    ReusePreH27 ltac:(lia) Hcell) as Hnext;
  pose proof ReusePreH26 as Hinputs;
  unfold Legacy.StockInputsBounded in Hinputs;
  destruct Hinputs as [_ [_ [_ [_ [_ [_ Hdayinput]]]]]];
  specialize (Hdayinput i ltac:(lia));
  destruct Hdayinput as [Hbidask [Hask [Hbuy _]]];
  pose proof ReusePreH27 as Hprogress;
  unfold Legacy.StockBuyProgress in Hprogress;
  destruct Hprogress as [_ [_ [Hsource [Hsrange _]]]];
  rewrite <- PreH21 in Hbidask, Hask;
  rewrite <- PreH22 in Hbuy;
  assert (HqueueNext : Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price
    (j + 1 - buy_cap - 1) (j + 1 - 2) head tail) by (replace (j + 1 - buy_cap - 1) with (j - buy_cap) by lia;
    replace (j + 1 - 2) with (j - 1) by lia; exact ReusePreH29);
  Exists queue_l dp_l;
  split_pure_spatial;
  [ pose proof
      (IntArray.missing_i_merge_to_full
         ((&( "dp" )) + i * width * sizeof (INT)) j width
         (Znth j (Znth i dp_l inhabitant) 0)
         (Znth i dp_l inhabitant)) as Hrowmerge;
    assert (Hcell_addr :
      (&( "dp" )) + i * width * sizeof (INT) + j * sizeof (INT) =
      (&( "dp" )) + (i * width + j) * sizeof (INT)) by lia;
    rewrite <- Hcell_addr;
    sep_apply Hrowmerge; try lia;
    rewrite replace_Znth_Znth by lia;
    pose proof
      (IntArray2.missing_i_merge_to_full (&( "dp" )) i (days + 1) width dp_l
         (Znth i dp_l inhabitant)) as Htablemerge;
    change
      (IntArray2.ElemArray.full (IntArray2.row_addr (&( "dp" )) width i) width
        (Znth i dp_l inhabitant))
      with
      (IntArray.full ((&( "dp" )) + i * width * sizeof (INT)) width
        (Znth i dp_l inhabitant)) in Htablemerge;
    sep_apply Htablemerge; try lia;
    rewrite replace_Znth_Znth by lia;
    cancel
  | (split_pures; try stock_weaken tt);
    (dump_pre_spatial; try stock_weaken tt); try exact HqueueNext; try exact Hnext;
      try assumption; try lia; try reflexivity ];
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_36_3_split_goal_1 : maximum_profit_entail_wit_36_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  stock_weaken tt;
  replace (j + 1 - buy_cap - 1) with (j - buy_cap) by lia;
  replace (j + 1 - 2) with (j - 1) by lia;
  exact ReusePreH25;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_36_3_split_goal_2 : maximum_profit_entail_wit_36_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  stock_weaken tt;
  assert (Hrowlen : j < Zlength (Znth ((i - wait_days) - 1) dp_l nil)) by (unfold Legacy.StockTableShape in ReusePreH26;
    destruct ReusePreH26 as [_ Hrows];
    specialize (Hrows ((i - wait_days) - 1) ltac:(lia)); lia);
  assert (Hcell : Legacy.StockBuyCellValue ap_l bp_l buy_l sell_l dp_l
    max_stock i ((i - wait_days) - 1) j (Znth j (Znth i dp_l nil) 0)) by (eapply Legacy.StockBuyCellValue_empty_queue__buy_cell_progress; eauto; try lia);
  pose proof (Legacy.StockBuyProgress_step_same__buy_cell_progress
    ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j
    ReusePreH24 ltac:(lia) Hcell) as Hnext;
  exact Hnext;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_36_3_split_goal_3 : maximum_profit_entail_wit_36_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  unfold Legacy.StockInputsBounded in ReusePreH23;
  destruct ReusePreH23 as [_ [_ [_ [_ [_ [_ Hdayinput]]]]]];
  specialize (Hdayinput i ltac:(lia));
  destruct Hdayinput as [_ [_ [Hbuy _]]];
  rewrite <- PreH19 in Hbuy;
  lia;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_36_3_split_goal_4 : maximum_profit_entail_wit_36_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  unfold Legacy.StockInputsBounded in ReusePreH23;
  destruct ReusePreH23 as [_ [_ [_ [_ [_ [_ Hdayinput]]]]]];
  specialize (Hdayinput i ltac:(lia));
  destruct Hdayinput as [_ [_ [Hbuy _]]];
  rewrite <- PreH19 in Hbuy;
  lia;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_36_3_split_goal_5 : maximum_profit_entail_wit_36_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  unfold Legacy.StockInputsBounded in ReusePreH23;
  destruct ReusePreH23 as [_ [_ [_ [_ [_ [_ Hdayinput]]]]]];
  specialize (Hdayinput i ltac:(lia));
  destruct Hdayinput as [_ [Hask _]];
  rewrite <- PreH18 in Hask;
  exact Hask;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_36_3_split_goal_6 : maximum_profit_entail_wit_36_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  let stock_arith _ :=
    unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *;
  try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil;
  lia in
  let rec stock_restore _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
      apply (Modern.stock_inputs_from_explicit a b u s d m); stock_restore tt
  | |- Legacy.StockTableShape ?t ?d ?m =>
      apply (proj2 (Modern.stock_shape_explicit t d m)); split; stock_restore tt
  | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      apply (proj2 (Modern.stock_bounds_explicit t d m Hs)); split; stock_restore tt
  | |- Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (proj2 (Modern.stock_days_facts a b u s t m w n)); stock_restore tt
  | |- Legacy.StockFillRows ?t ?d ?m ?r =>
      apply (proj2 (Modern.stock_fill_rows_facts t d m r)); stock_restore tt
  | |- Legacy.StockFillCells ?r ?m ?d ?c =>
      apply (proj2 (Modern.stock_fill_cells_facts r m d c)); stock_restore tt
  | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt))); stock_restore tt
  | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); stock_restore tt
  | |- Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_sell_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (proj2 (Modern.stock_buy_progress_facts a b u s t m w d src n)); stock_restore tt
  | |- Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (proj2 (Modern.stock_answer_facts a b u s t d m w n ans)); stock_restore tt
  | |- Legacy.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_sell_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_ready_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_expiring_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_popping_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  | |- Legacy.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (proj2 (Modern.stock_buy_queue_pending_facts t q src p l u h tail ltac:(stock_arith tt))); split; stock_restore tt
  end | (split; stock_restore tt)] in
  let stock_weaken _ :=
    match goal with
  | |- Modern.StockMaximumProfit ?a ?b ?u ?s ?d ?m ?w ?ans =>
      apply (proj2 (Modern.stock_maximum_legacy a b u s d m w ans))
  | |- Modern.StockPortfolioValue ?a ?b ?u ?s ?m ?w ?d ?st ?v =>
      apply (proj2 (Modern.stock_portfolio_legacy a b u s m w d st v))
  | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
      apply (Modern.stock_days_math a b u s t m w n)
  | |- Modern.StockFillRows ?t ?d ?m ?r => apply (Modern.stock_fill_rows_math t d m r)
  | |- Modern.StockFillCells ?r ?m ?d ?c => apply (Modern.stock_fill_cells_math r m d c)
  | |- Modern.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
      apply (Modern.stock_copy_math a b u s t m w d c ltac:(stock_arith tt))
  | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
      apply (Modern.stock_early_math a b u s t m w d n)
  | |- Modern.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_sell_progress_math a b u s t m w d src n)
  | |- Modern.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n =>
      apply (Modern.stock_buy_progress_math a b u s t m w d src n)
  | |- Modern.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans =>
      apply (Modern.stock_answer_math a b u s t d m w n ans)
  | |- Modern.StockSellQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockSellQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_sell_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueue ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_ready_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueueExpiring ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_expiring_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePopping ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_popping_math t q src p l u h tail ltac:(stock_arith tt))
  | |- Modern.StockBuyQueuePending ?t ?q ?src ?p ?l ?u ?h ?tail =>
      apply (Modern.stock_buy_queue_pending_math t q src p l u h tail ltac:(stock_arith tt))
  end in
  let rec stock_finish _ :=
    first [assumption | solve [stock_arith tt] |
  match goal with
  | |- Forall ?P (sublist ?h ?t ?q) =>
      solve [apply (proj2 (Modern.stock_Forall_sublist P q h t ltac:(stock_arith tt) ltac:(stock_arith tt)));
             intros; stock_arith tt]
  end | solve [stock_weaken tt; assumption] |
  match goal with
  | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
      let Hs := fresh "Hshape" in
      assert (Hs : Legacy.StockTableShape t d m) by stock_restore tt;
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_bounds_explicit t d m Hs) H) as HF;
      solve [tauto]
  | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
      let HF := fresh "HF" in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF;
      solve [tauto | stock_arith tt]
  | H : Legacy.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n |- _ =>
      let HB := fresh "HB" in
      pose proof (proj1 (Modern.stock_days_facts a b u s t m w n) H) as HB;
      clear H; destruct HB as [? [? [? ?]]]; stock_finish tt
  | H : Legacy.StockFillRows ?t ?d ?m ?r |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_rows_facts t d m r) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockFillCells ?r ?m ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_fill_cells_facts r m d c) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_copy_facts a b u s t m w d c ltac:(stock_arith tt)) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockSellProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_sell_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?src ?n |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_buy_progress_facts a b u s t m w d src n) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  | H : Legacy.StockAnswerProgress ?a ?b ?u ?s ?t ?d ?m ?w ?n ?ans |- _ =>
      let HF := fresh "HF" in
      pose proof (proj1 (Modern.stock_answer_facts a b u s t d m w n ans) H) as HF;
      clear H; decompose [and] HF; stock_finish tt
  end] in
  (
try subst source_day;
  assert (ReusePreH23 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by stock_restore tt;
  assert (ReusePreH24 : (Legacy.StockBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i ((i - wait_days) - 1) j )) by stock_restore tt;
  assert (ReusePreH25 : (Legacy.StockBuyQueue dp_l queue_l ((i - wait_days) - 1) ask_price (j - buy_cap ) (j - 1 ) head tail )) by stock_restore tt;
  assert (ReusePreH26 : (Legacy.StockTableShape dp_l days max_stock )) by stock_restore tt;
  unfold Legacy.StockInputsBounded in ReusePreH23;
  destruct ReusePreH23 as [_ [_ [_ [_ [_ [_ Hdayinput]]]]]];
  specialize (Hdayinput i ltac:(lia));
  destruct Hdayinput as [Hbidask _];
  rewrite <- PreH18 in Hbidask;
  lia;
  try stock_finish tt
  ).
Qed.

Lemma proof_of_maximum_profit_entail_wit_36_3 : maximum_profit_entail_wit_36_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_36_3_split_goal_1.
  - Goal_apply proof_of_maximum_profit_entail_wit_36_3_split_goal_2.
  - Goal_apply proof_of_maximum_profit_entail_wit_36_3_split_goal_3.
  - Goal_apply proof_of_maximum_profit_entail_wit_36_3_split_goal_4.
  - Goal_apply proof_of_maximum_profit_entail_wit_36_3_split_goal_5.
  - Goal_apply proof_of_maximum_profit_entail_wit_36_3_split_goal_6.
Qed.

Lemma proof_of_maximum_profit_entail_wit_37_1_split_goal_1 : maximum_profit_entail_wit_37_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hinputs : Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock).
  { apply stock_inputs_from_explicit; auto; lia. }
  assert (Hshape : Legacy.StockTableShape dp_l (Zlength ap_l) max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)).
    split; [lia | exact PreH48]. }
  assert (Hbounds : Legacy.StockTableValuesBounded dp_l (Zlength ap_l) max_stock).
  { apply (proj2 (stock_bounds_explicit _ _ _ Hshape)).
    split; assumption. }
  apply stock_days_math.
  eapply Legacy.StockBuyProgress_complete_day__buy_semantics with
    (days := days) (source := source_day) (next_stock := j); try eassumption; try lia.
  apply (proj2 (stock_buy_progress_facts ap_l bp_l buy_l sell_l dp_l max_stock wait_days i source_day j)).
  repeat first [assumption | split | lia].
Qed.

Lemma proof_of_maximum_profit_entail_wit_37_1 : maximum_profit_entail_wit_37_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximum_profit_entail_wit_37_1_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_37_2_split_goal_1 : maximum_profit_entail_wit_37_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst source_day.
  assert (ReusePreH21 : (Legacy.StockInputsBounded ap_l bp_l buy_l sell_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH22 : (Legacy.StockEarlyBuyProgress ap_l bp_l buy_l sell_l dp_l max_stock wait_days i j )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  assert (ReusePreH23 : (Legacy.StockTableShape dp_l days max_stock )) by ltac:(let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt).
  ltac:(match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end).
  assert (HDone :
    Legacy.StockDaysDone ap_l bp_l buy_l sell_l dp_l max_stock
      wait_days (i + 1)).
  { eapply stock_early_buy_complete__early_buy; eauto; lia. }
  exact HDone.

  all: try ltac:(let rec finish dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] | solve [match goal with
 | |- Modern.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (Modern.stock_early_math a b u s t m w d n)
 | |- Modern.StockDaysDone ?a ?b ?u ?s ?t ?m ?w ?n =>
   apply (Modern.stock_days_math a b u s t m w n)
 end; assumption] |
 match goal with
 | H : Legacy.StockTableValuesBounded ?t ?d ?m |- _ =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (let rec restore dummy :=
 first [assumption | solve [unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia] |
 match goal with
 | |- Legacy.StockInputsBounded ?a ?b ?u ?s ?d ?m =>
   apply (Modern.stock_inputs_from_explicit a b u s d m); restore tt
 | |- Legacy.StockTableShape ?t ?d ?m =>
   apply (proj2 (Modern.stock_shape_explicit t d m)); split; restore tt
 | |- Legacy.StockTableValuesBounded ?t ?d ?m =>
   let HS := fresh in assert (HS : Legacy.StockTableShape t d m) by (restore tt);
   apply (proj2 (Modern.stock_bounds_explicit t d m HS)); split; restore tt
 | |- Legacy.StockCopyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?c =>
   apply (proj2 (Modern.stock_copy_facts a b u s t m w d c ltac:(lia))); restore tt
 | |- Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n =>
   apply (proj2 (Modern.stock_early_facts a b u s t m w d n)); restore tt
 end | (split; restore tt)] in restore tt);
   let HF := fresh in pose proof (proj1 (Modern.stock_bounds_explicit t d m HS) H) as HF; solve [tauto]
 | H : Legacy.StockTableShape ?t ?d ?m |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_shape_explicit t d m) H) as HF; solve [tauto | unfold Legacy.STOCK_NEG_INF, Legacy.STOCK_MAX_PROFIT in *; try rewrite ?Zlength_replace_Znth, ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia]
 | H : Legacy.StockEarlyBuyProgress ?a ?b ?u ?s ?t ?m ?w ?d ?n |- _ =>
   let HF := fresh in pose proof (proj1 (Modern.stock_early_facts a b u s t m w d n) H) as HF;
   clear H; decompose [and] HF; finish tt
 end] in finish tt).
Qed.

Lemma proof_of_maximum_profit_entail_wit_37_2 : maximum_profit_entail_wit_37_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_37_2_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_38_split_goal_1 : maximum_profit_entail_wit_38_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StockAnswerProgress.
  split.
  - replace (days + 1) with i by lia. assumption.
  - left. auto.
Qed.

Lemma proof_of_maximum_profit_entail_wit_38 : maximum_profit_entail_wit_38.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximum_profit_entail_wit_38_split_goal_1.
Qed.

Lemma proof_of_maximum_profit_entail_wit_39_1 : maximum_profit_entail_wit_39_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : Znth days dp_l inhabitant = Znth days dp_l nil).
  { apply Znth_indep. lia. }
  rewrite Hrow in *.
  assert (Hshape : Legacy.StockTableShape dp_l (Zlength ap_l) max_stock).
  { apply stock_shape_explicit. unfold StockRowLength in *. split; [lia|assumption]. }
  assert (Hbounded : Legacy.StockTableValuesBounded dp_l (Zlength ap_l) max_stock).
  { apply (proj2 (stock_bounds_explicit dp_l (Zlength ap_l) max_stock Hshape)). split; assumption. }
  assert (Hlegacy : Legacy.StockAnswerProgress ap_l bp_l buy_l sell_l dp_l days max_stock wait_days j answer).
  { apply (proj2 (stock_answer_facts _ _ _ _ _ _ _ _ _ _)). split; [exact Hshape|]. split; [exact Hbounded|]. split; [lia|]. split; [lia|]. split; [lia|assumption]. }
  assert (Hcellbound : Znth j (Znth days dp_l nil) 0 <= 1000000000).
  { pose proof (Hbounded days j ltac:(lia) ltac:(lia)). unfold STOCK_MAX_PROFIT in *. lia. }
  pose proof (Legacy.stock_answer_improve__outer_answer ap_l bp_l buy_l sell_l dp_l days max_stock wait_days j answer (Znth j (Znth days dp_l nil) 0) ltac:(lia) ltac:(lia) ltac:(lia) Hlegacy eq_refl ltac:(lia)) as HnextL.
  pose proof (stock_answer_math _ _ _ _ _ _ _ _ _ _ HnextL) as Hnext.
  Exists queue_l dp_l.
  split_pure_spatial.
  - replace ((&("dp")) + (days * width + j) * sizeof(INT))
      with (((&("dp")) + days * width * sizeof(INT)) + j * sizeof(INT)) by ring.
    sep_apply (IntArray.missing_i_merge_to_full
      ((&("dp")) + days * width * sizeof(INT)) j width
      (Znth j (Znth days dp_l nil) 0) (Znth days dp_l nil)); try lia.
    rewrite replace_Znth_Znth by lia.
    pose proof (IntArray2.missing_i_merge_to_full (&("dp")) days (days+1) width dp_l (Znth days dp_l nil)) as Hmerge.
    change (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) width days) width (Znth days dp_l nil))
      with (IntArray.full ((&("dp")) + days * width * sizeof(INT)) width (Znth days dp_l nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_39_2 : maximum_profit_entail_wit_39_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : Znth days dp_l inhabitant = Znth days dp_l nil).
  { apply Znth_indep. lia. }
  rewrite Hrow in *.
  assert (Hshape : Legacy.StockTableShape dp_l (Zlength ap_l) max_stock).
  { apply stock_shape_explicit. unfold StockRowLength in *. split; [lia|assumption]. }
  assert (Hbounded : Legacy.StockTableValuesBounded dp_l (Zlength ap_l) max_stock).
  { apply (proj2 (stock_bounds_explicit dp_l (Zlength ap_l) max_stock Hshape)). split; assumption. }
  assert (Hlegacy : Legacy.StockAnswerProgress ap_l bp_l buy_l sell_l dp_l days max_stock wait_days j answer).
  { apply (proj2 (stock_answer_facts _ _ _ _ _ _ _ _ _ _)). split; [exact Hshape|]. split; [exact Hbounded|]. split; [lia|]. split; [lia|]. split; [lia|assumption]. }
  assert (Hcellbound : Znth j (Znth days dp_l nil) 0 <= 1000000000).
  { pose proof (Hbounded days j ltac:(lia) ltac:(lia)). unfold STOCK_MAX_PROFIT in *. lia. }
  pose proof (Legacy.stock_answer_keep__outer_answer ap_l bp_l buy_l sell_l dp_l days max_stock wait_days j answer (Znth j (Znth days dp_l nil) 0) ltac:(lia) ltac:(lia) Hlegacy eq_refl ltac:(lia)) as HnextL.
  pose proof (stock_answer_math _ _ _ _ _ _ _ _ _ _ HnextL) as Hnext.
  Exists queue_l dp_l.
  split_pure_spatial.
  - replace ((&("dp")) + (days * width + j) * sizeof(INT))
      with (((&("dp")) + days * width * sizeof(INT)) + j * sizeof(INT)) by ring.
    sep_apply (IntArray.missing_i_merge_to_full
      ((&("dp")) + days * width * sizeof(INT)) j width
      (Znth j (Znth days dp_l nil) 0) (Znth days dp_l nil)); try lia.
    rewrite replace_Znth_Znth by lia.
    pose proof (IntArray2.missing_i_merge_to_full (&("dp")) days (days+1) width dp_l (Znth days dp_l nil)) as Hmerge.
    change (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) width days) width (Znth days dp_l nil))
      with (IntArray.full ((&("dp")) + days * width * sizeof(INT)) width (Znth days dp_l nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_maximum_profit_entail_wit_40_split_goal_1 : maximum_profit_entail_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hs : Legacy.StockTableShape dp_l (Zlength ap_l) max_stock).
  { apply (proj2 (stock_shape_explicit _ _ _)). rewrite PreH14.
    split; [exact PreH30 | exact PreH31]. }
  assert (Hb : Legacy.StockTableValuesBounded dp_l (Zlength ap_l) max_stock).
  { apply (proj2 (stock_bounds_explicit _ _ _ Hs)).
    split; [exact PreH27 | exact PreH28]. }
  apply (proj2 (stock_maximum_legacy _ _ _ _ _ _ _ _)).
  apply (stock_answer_finish__outer_answer ap_l bp_l buy_l sell_l dp_l
    days max_stock wait_days j answer); try lia.
  apply (proj2 (stock_answer_facts _ _ _ _ _ _ _ _ _ _)).
  split; [exact Hs|]. split; [exact Hb|]. split; [lia|]. split; [lia|]. split; assumption.
Qed.

Lemma proof_of_maximum_profit_entail_wit_40_split_goal_spatial : maximum_profit_entail_wit_40_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst width.
  assert (Hrows : forall rows x lo hi m,
    0 <= m ->
    store_array_rec (IntArray2.row_store m) x lo hi rows |--
    IntArray.undef_seg x (lo*m) (hi*m)).
  { induction rows as [|row rows IH]; intros x lo hi m Hm.
    - simpl. Intros. subst hi. rewrite IntArray.undef_seg_empty. cancel.
    - simpl store_array_rec.
      prop_apply (store_array_rec_valid (list Z) (IntArray2.row_store m) x (lo+1) hi rows).
      Intros.
      sep_apply (IH x (lo+1) hi m Hm).
      unfold IntArray2.row_store, IntArray2.row_addr.
      sep_apply (IntArray.full_to_undef_full (x+lo*m*sizeof(INT)) m row).
      sep_apply (IntArray.undef_full_to_undef_seg (x+lo*m*sizeof(INT)) m).
      rewrite <- IntArray.undef_seg_shift.
      replace (lo*m+0) with (lo*m) by ring.
      replace (lo*m+m) with ((lo+1)*m) by ring.
      sep_apply (IntArray.undef_seg_merge_to_undef_seg x (lo*m) ((lo+1)*m) (hi*m)); [|nia].
      cancel. }
  sep_apply (IntArray.full_to_undef_full (&( "queue_index" )) (max_stock+1) queue_l).
  sep_apply (IntArray.undef_full_to_undef_seg (&( "queue_index" )) (max_stock+1)).
  sep_apply (IntArray.undef_seg_merge_to_undef_full (&( "queue_index" )) 0 (max_stock+1) 991 ltac:(lia)).
  unfold IntArray2.full, store_array.
  Intros.
  sep_apply (Hrows dp_l (&( "dp" )) 0 (days+1) (max_stock+1) ltac:(lia)).
  replace (0*(max_stock+1)) with 0 by ring.
  sep_apply (IntArray.undef_seg_merge_to_undef_full (&( "dp" )) 0 ((days+1)*(max_stock+1)) 982081 ltac:(nia)).
  simpl. rewrite !Z.add_0_r. cancel.
Qed.

Lemma proof_of_maximum_profit_entail_wit_40 : maximum_profit_entail_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_profit_entail_wit_40_split_goal_spatial.
  - Goal_apply proof_of_maximum_profit_entail_wit_40_split_goal_1.
Qed.

