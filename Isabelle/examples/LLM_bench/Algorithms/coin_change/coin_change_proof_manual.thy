theory coin_change_proof_manual
  imports coin_change_goal coin_change_proof_auto

  coin_change_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: coin_change_goal.coin_change_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all"), ("greater_eq", "Orderings.greater_eq")]\<close>











lemma proof_of_coinChange_entail_wit_5_2_split_goal_1: "vc.coinChange_entail_wit_5_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for coins coinsSize amount dp i coin j
    apply (rule progress_zero_step__all[OF _ H(11) H(2) H(1) H(13)])
    using H(9) by linarith
  done

lemma proof_of_coinChange_entail_wit_6_1_split_goal_1: "vc.coinChange_entail_wit_6_1_split_goal_1"
  apply (intro allI impI)
  subgoal for coins size amount dp i coin j
  proof -
    assume H: "amount < j" "size \<le> 100000" "amount \<le> 100000" "0 \<le> i" "i < size"
      "list_all ((\<le>) 1) coins" "coin = Znth i coins 0" "1 \<le> coin" "coin \<le> amount"
      "coin \<le> j" "j \<le> amount+1" "DpCoinInnerProgress (sublist 0 i coins) coin dp j amount"
    have J: "j=amount+1" using H(1,11) by linarith
    have I: "i < Zlength coins"
      using H(4,7,8) unfolding Znth_def by (auto split: if_splits)
    have B: "0\<le>i \<and> i<Zlength coins" using H(4) I by (blast 6)
    have E0: "sublist 0 (i+1) coins = sublist 0 i coins @ [Znth i coins 0]"
      by (rule sublist_0_succ_app[OF B])
    have E: "sublist 0 (i+1) coins = sublist 0 i coins @ [coin]"
      using E0 H(7) by metis
    show ?thesis using H(12) unfolding E J DpCoinInnerProgress_def DpReachableTable_def by (blast 6)
  qed
  done

lemma proof_of_coinChange_entail_wit_6_2_split_goal_1: "vc.coinChange_entail_wit_6_2_split_goal_1"
  apply (intro allI impI)
  subgoal for coins size amount dp i
  proof -
    assume H: "amount < Znth i coins 0" "i < size" "size \<le> 100000" "0 \<le> amount"
      "amount \<le> 100000" "0 \<le> i" "i \<le> size" "list_all ((\<le>) 1) coins"
      "DpReachableTable (sublist 0 i coins) dp (amount+1)"
    have I: "i < Zlength coins" using H(1,4,6) unfolding Znth_def by (auto split: if_splits)
    have E: "sublist 0 (i+1) coins = sublist 0 i coins @ [Znth i coins 0]"
      by (rule sublist_0_succ_app) (use H(6) I in simp)
    have EQ: "ReachableAmount (sublist 0 (i+1) coins) k = ReachableAmount (sublist 0 i coins) k"
      if K: "0\<le>k" "k<amount+1" for k
    proof -
      have C: "0<Znth i coins 0" and B: "0\<le>k \<and> k<Znth i coins 0" using H(1,4) K by linarith+
      show ?thesis unfolding E by (rule ReachableAmount_app_single_below[OF C B])
    qed
    show ?thesis using H(9) EQ unfolding DpReachableTable_def by (blast 6)
  qed
  done





lemma proof_of_coinChange_entail_wit_8_split_goal_1: "vc.coinChange_entail_wit_8_split_goal_1"
  proof (intro allI impI)
  fix coins amount dp res
  assume Z: "Znth res dp 0 = 0" and P: "0 < res" and L: "0 \<le> res"
    and U: "res \<le> amount" and T: "DpReachableTable coins dp (amount+1)"
    and N: "NoReachableAbove coins amount res"
  have E: "Znth res dp 0 \<noteq> 0 \<longleftrightarrow> ReachableAmount coins res"
    using T L U unfolding DpReachableTable_def by auto
  have NR: "\<not> ReachableAmount coins res" using E Z by (blast 6)
  show "NoReachableAbove coins amount (res-1)"
    unfolding NoReachableAbove_def
  proof (intro allI impI)
    fix k assume K: "res-1 < k \<and> k \<le> amount"
    show "\<not> ReachableAmount coins k"
    proof (cases "k=res")
      case True then show ?thesis using NR by metis
    next
      case False
      have R: "res<k" using K False by linarith
      show ?thesis using N R K unfolding NoReachableAbove_def by (blast 6)
    qed
  qed
qed

lemma proof_of_coinChange_entail_wit_9_1_split_goal_1: "vc.coinChange_entail_wit_9_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for coins amount dp res
proof -
  have Z: "res=0" using H(1,2) by linarith
  have R: "ReachableAmount coins res"
    using Z ReachableAmount_zero[of coins] by metis
  have M: "MaxReachableAmount coins amount res"
    by (rule MaxReachableAmount_intro_no_above[OF R H(2,3,5)])
  show ?thesis using M unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
qed
  done

lemma proof_of_coinChange_entail_wit_9_1_split_goal_spatial: "vc.coinChange_entail_wit_9_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for coins amount dp res
  proof -
    have LO: "0\<le>amount+1" using H(2,3) by linarith
    note W = IntArray.full_to_undef_full[where x="cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''" and n="amount+1" and xs=dp]
    note V = IntArray.undef_seg_valid[where x="cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''" and lo="amount+1" and hi=100001]
    note F = IntArray.undef_full_to_undef_seg[where x="cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''" and n="amount+1"]
    show ?thesis
    proof (cases "amount+1\<le>100001")
      case True
      note G = IntArray.undef_seg_merge_to_undef_full[OF LO True, where x="cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''"]
      let ?p = "cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''"
      have U: "IntArray.full ?p (amount+1) dp \<subseteq> IntArray.undef_seg ?p 0 (amount+1)"
        using W F unfolding DerivedNamesSig.derivable1_def by (blast 6)
      have M: "DerivedNamesSig.sepcon FunAssertion.SL.join
        (IntArray.undef_seg ?p 0 (amount+1)) (IntArray.undef_seg ?p (amount+1) 100001)
        \<subseteq> IntArray.undef_full ?p 100001"
        using G unfolding DerivedNamesSig.derivable1_def subset_iff by simp
      show ?thesis using U M unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by (blast 6)
    next
      case False
      show ?thesis using V False unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def DerivedNamesSig.coq_prop_def by auto
    qed
  qed
  done

lemma proof_of_coinChange_entail_wit_9_2_split_goal_1: "vc.coinChange_entail_wit_9_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for coins amount dp res
proof -
  have R: "ReachableAmount coins res" using H(1,3,4,5) unfolding DpReachableTable_def by auto
  have M: "MaxReachableAmount coins amount res"
    by (rule MaxReachableAmount_intro_no_above[OF R H(3,4,6)])
  show ?thesis using M unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
qed
  done

lemma proof_of_coinChange_entail_wit_9_2_split_goal_spatial: "vc.coinChange_entail_wit_9_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for coins amount dp res
  proof -
    have LO: "0\<le>amount+1" using H(3,4) by linarith
    note W = IntArray.full_to_undef_full[where x="cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''" and n="amount+1" and xs=dp]
    note V = IntArray.undef_seg_valid[where x="cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''" and lo="amount+1" and hi=100001]
    note F = IntArray.undef_full_to_undef_seg[where x="cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''" and n="amount+1"]
    show ?thesis
    proof (cases "amount+1\<le>100001")
      case True
      note G = IntArray.undef_seg_merge_to_undef_full[OF LO True, where x="cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''"]
      let ?p = "cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''"
      have U: "IntArray.full ?p (amount+1) dp \<subseteq> IntArray.undef_seg ?p 0 (amount+1)"
        using W F unfolding DerivedNamesSig.derivable1_def by (blast 6)
      have M: "DerivedNamesSig.sepcon FunAssertion.SL.join
        (IntArray.undef_seg ?p 0 (amount+1)) (IntArray.undef_seg ?p (amount+1) 100001)
        \<subseteq> IntArray.undef_full ?p 100001"
        using G unfolding DerivedNamesSig.derivable1_def subset_iff by simp
      show ?thesis using U M unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by (blast 6)
    next
      case False
      show ?thesis using V False unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def DerivedNamesSig.coq_prop_def by auto
    qed
  qed
  done

lemma selected_size_int:
  "sizeof_for_arch CArch.Arch32.ptr_size SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance FET_int = 4"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_coinChange_entail_wit_1 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_1"
  unfolding selected_size_int
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for xs coins size amount
  proof -
    let ?S = "DerivedNamesSig.sepcon FunAssertion.SL.join"
    have C: "\<forall>m. m \<in> (((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) # INT |-> 1) \<longrightarrow>
        m \<in> IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 1 [1]"
      using rules.IntArray.seg_single[of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" 0 1]
      unfolding DerivedNamesSig.derivable1_def StoreIntAsElement_Internal.cell_def by simp
    have B: "1 \<le> amount+1" "amount+1 \<le> 100001" using H(3,4) by linarith+
    have U: "\<forall>m. m \<in> IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 1 100001 \<longrightarrow>
        m \<in> ?S (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 1 (amount+1))
          (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001)"
      using rules.IntArray.undef_seg_split_to_undef_seg[OF B, of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')"]
      unfolding DerivedNamesSig.derivable1_def .
    have Z: "DpPrefixZeroed [1] 1"
    proof -
      have HEAD: "Znth 0 [1::int] 0=1" by (rule Positional.Znth0_cons)
      have EMPTY: "sublist 1 1 [1::int]=[]"
        by (rule Positional.Zsublist_nil) (rule order_refl)
      show ?thesis unfolding DpPrefixZeroed_def EMPTY
      proof (rule conjI)
        show "Znth 0 [1::int] 0=1" by (rule HEAD)
        show "list_all ((=) 0) ([]::int list)"
          by (rule iffD2[OF list_all_Nil_iff]) (rule TrueI)
      qed
    qed
    have lift: "\<forall>w. w \<in> ?S A B \<longrightarrow> w \<in> ?S A' B'"
      if L: "\<forall>x. x \<in> A \<longrightarrow> x \<in> A'"
      and R: "\<forall>y. y \<in> B \<longrightarrow> y \<in> B'" for A A' B B'
      apply (intro allI impI)
      subgoal premises G for w
      proof -
        obtain x y where J: "FunAssertion.SL.join x y w" and X: "x \<in> A" and Y: "y \<in> B"
          using G unfolding DerivedNamesSig.sepcon_def by auto
        have U: "x \<in> A'" by (rule L[rule_format, OF X])
        have V: "y \<in> B'" by (rule R[rule_format, OF Y])
        show ?thesis using J U V unfolding DerivedNamesSig.sepcon_def by auto
      qed
      done
    have idp: "\<forall>h. h \<in> A \<longrightarrow> h \<in> A" for A :: "_ set" by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises M for m
      proof -
        note M0 = M[unfolded mult_zero_left add_0_right]
        have R: "m \<in> ?S (?S (IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 1 [1])
            (?S (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 1 (amount+1))
              (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001)))
              (IntArray.full coins size xs)"
          by (rule lift[OF lift[OF C U] idp, rule_format, OF M0])
        have E: "?S (?S (IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 1 [1])
            (?S (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 1 (amount+1))
              (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001)))
              (IntArray.full coins size xs) =
          ?S (?S (?S (IntArray.full coins size xs) (IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 1 [1]))
            (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 1 (amount+1)))
            (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001)"
          by (simp only: sep_assoc__all sep_comm__all sep_left_comm__all)
        show ?thesis using R E H Z
          unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          by (intro CollectI exI[where x="[1]"]) auto
      qed
      done
  qed
  done

lemma proof_of_coinChange_entail_wit_2 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for xs coins size amount dp j
  proof -
    let ?S = "DerivedNamesSig.sepcon FunAssertion.SL.join"
    have L: "\<forall>m. m \<in> IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 (j+1) (dp@[0]) \<longrightarrow>
        Zlength (dp@[0])=j+1"
      using rules.IntArray.seg_Zlength[of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" 0 "j+1" "dp@[0]"]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
    have J: "0<j" using H(5) by linarith
    have P: "DpPrefixZeroed (dp@[0]) (j+1)" if "Zlength (dp@[0])=j+1"
      by (rule DpPrefixZeroed_snoc_zero[OF J H(8) that])
    have E: "?S (?S (?S (IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 (j+1) (dp@[0]))
        (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (j+1) (amount+1)))
        (IntArray.full coins size xs)) (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001) =
      ?S (?S (?S (IntArray.full coins size xs) (IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 (j+1) (dp@[0])))
        (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (j+1) (amount+1)))
        (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001)"
      by (simp only: sep_assoc__all sep_comm__all sep_left_comm__all)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises M for m
      proof -
        have LEN: "Zlength (dp@[0])=j+1"
          using M L unfolding DerivedNamesSig.sepcon_def by auto
        have Z: "DpPrefixZeroed (dp@[0]) (j+1)" by (rule P[OF LEN])
        have R: "m \<in> ?S (?S (?S (IntArray.full coins size xs) (IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 (j+1) (dp@[0])))
            (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (j+1) (amount+1)))
            (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001)" using M E by metis
        show ?thesis using R H(2,3,4,7) Z H(1,5)
          unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          by (intro CollectI exI[where x="dp@[0]"]) auto
      qed
      done
  qed
  done

lemma proof_of_coinChange_entail_wit_3 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for xs coins size amount dp j
  proof -
    let ?S = "DerivedNamesSig.sepcon FunAssertion.SL.join"
    let ?emp = "DerivedNamesSig.emp FunAssertion.SL.is_unit"
    have J: "j=amount+1" using H(1,6) by linarith
    have POS: "0<j" using H(5) by linarith
    have L: "\<forall>m. m \<in> IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 j dp \<longrightarrow> Zlength dp=j"
      using rules.IntArray.seg_Zlength[of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" 0 j dp]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
    have F: "\<forall>m. m \<in> IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 j dp \<longrightarrow>
        m \<in> IntArray.full ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) j dp"
      using rules.IntArray.seg_to_full[of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" 0 j dp]
      unfolding DerivedNamesSig.derivable1_def by simp
    have E: "IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) j (amount+1) = ?emp"
      using rules.IntArray.undef_seg_empty[of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" j]
      unfolding J DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def by (blast 6)
    have EMP: "?S P ?emp = P" for P
    proof (rule set_eqI)
      fix m
      show "m \<in> ?S P ?emp \<longleftrightarrow> m \<in> P"
        unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
        using FunAssertion.SL.unit_spec spec[OF FunAssertion.SL.unit_join, of m]
        by (blast 6)
    qed
    have lift: "\<forall>w. w \<in> ?S A B \<longrightarrow> w \<in> ?S A' B'"
      if L: "\<forall>x. x \<in> A \<longrightarrow> x \<in> A'"
      and R: "\<forall>y. y \<in> B \<longrightarrow> y \<in> B'" for A A' B B'
      apply (intro allI impI)
      subgoal premises G for w
      proof -
        obtain x y where J: "FunAssertion.SL.join x y w" and X: "x \<in> A" and Y: "y \<in> B"
          using G unfolding DerivedNamesSig.sepcon_def by auto
        have U: "x \<in> A'" by (rule L[rule_format, OF X])
        have V: "y \<in> B'" by (rule R[rule_format, OF Y])
        show ?thesis using J U V unfolding DerivedNamesSig.sepcon_def by auto
      qed
      done
    have idp: "\<forall>h. h \<in> A \<longrightarrow> h \<in> A" for A :: "_ set" by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises M for m
      proof -
        have LEN: "Zlength dp=j" using M L unfolding DerivedNamesSig.sepcon_def by auto
        have D: "DpReachableTable [] dp (amount+1)"
          using DpPrefixZeroed_to_DpReachableTable_nil[OF POS LEN H(8)] J by metis
        have M0: "m \<in> ?S (?S (IntArray.full coins size xs) (IntArray.seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) 0 j dp))
            (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001)"
          using M by (simp only: E EMP)
        have R0: "m \<in> ?S (?S (IntArray.full coins size xs) (IntArray.full ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) j dp))
            (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001)"
          by (rule lift[OF lift[OF idp F] idp, rule_format, OF M0])
        have R: "m \<in> ?S (?S (IntArray.full coins size xs) (IntArray.full ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) dp))
            (IntArray.undef_seg ((cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')) (amount+1) 100001)"
          using R0 J by metis
        show ?thesis using R D H(2,3,4,5,7) J
          unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            Positional.sublist_def
          by (intro CollectI exI[where x=dp]) auto
      qed
      done
  qed
  done

lemma proof_of_coinChange_entail_wit_4 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_4"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for coins coins_ptr coinsSize amount dp i
  proof -
    have LEN_RULE: "\<forall>h. h\<in>IntArray.full coins_ptr coinsSize coins \<longrightarrow> Zlength coins=coinsSize"
      using rules.IntArray.full_Zlength[of coins_ptr coinsSize coins]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises R for heap
      proof -
        have LEN: "Zlength coins=coinsSize"
          using R LEN_RULE unfolding DerivedNamesSig.sepcon_def by auto
        have IX: "nat i<length coins" using LEN H(2,6) by simp
        have POS: "1\<le>Znth i coins 0"
          using H(8) nth_mem[OF IX] IX unfolding list_all_iff Znth_def by simp
        have OLD: "list_all (\<lambda>f. f=0 \<or> f=1) dp"
          and TABLE: "\<forall>k. 0\<le>k \<and> k<amount+1 \<longrightarrow>
            (Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount (sublist 0 i coins) k)"
          using H(9) unfolding DpReachableTable_def by (blast 6)+
        have BEFORE: "Znth k dp 0\<noteq>0 \<longleftrightarrow>
          ReachableAmount (sublist 0 i coins@[Znth i coins 0]) k"
          if K: "0\<le>k \<and> k<Znth i coins 0" for k
        proof -
          have B: "0\<le>k \<and> k<amount+1" using K H(1) by linarith
        have C: "0<Znth i coins 0" using POS by linarith
        show ?thesis using TABLE[rule_format, OF B]
            ReachableAmount_app_single_below[OF C K, of "sublist 0 i coins"] by metis
        qed
        have AFTER: "Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount (sublist 0 i coins) k"
          if K: "Znth i coins 0\<le>k \<and> k<amount+1" for k
        proof -
          have B: "0\<le>k \<and> k<amount+1" using K POS by linarith
          show ?thesis by (rule TABLE[rule_format, OF B])
        qed
        have PROGRESS: "DpCoinInnerProgress (sublist 0 i coins) (Znth i coins 0) dp (Znth i coins 0) amount"
          using OLD BEFORE AFTER unfolding DpCoinInnerProgress_def by (blast 6)
        show ?thesis using R H POS PROGRESS
          unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          by (auto intro!: exI[where x=dp])
      qed
      done
  qed
  done

lemma proof_of_coinChange_entail_wit_5_1 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_5_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for coins coins_ptr coinsSize amount dp i coin j
  proof -
    have LEN_RULE: "\<forall>h. h\<in>IntArray.full (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'') (amount+1) (replace_Znth j 1 dp)
      \<longrightarrow> Zlength (replace_Znth j 1 dp)=amount+1"
      using rules.IntArray.full_Zlength[of "cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''" "amount+1" "replace_Znth j 1 dp"]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
    have SWAP: "DerivedNamesSig.sepcon FunAssertion.SL.join A B =
      DerivedNamesSig.sepcon FunAssertion.SL.join B A" for A B
      unfolding DerivedNamesSig.sepcon_def
      by (auto dest: FunAssertion.SL.join_comm)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises R for heap
      proof -
        have LEN: "Zlength dp=amount+1"
          using R LEN_RULE unfolding DerivedNamesSig.sepcon_def
            replace_Znth_def replace_nth_def by auto
        have POS: "0<coin" using H(9) by linarith
        have LENGTH: "amount+1\<le>Zlength dp" using LEN by linarith
        have PROGRESS: "DpCoinInnerProgress (sublist 0 i coins) coin (replace_Znth j 1 dp) (j+1) amount"
          by (rule DpCoinInnerProgress_replace_current[OF POS H(11) LENGTH H(1) H(2) H(13)])
        show ?thesis using R H PROGRESS
          unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          by (auto simp only: SWAP intro!: exI[where x="replace_Znth j 1 dp"])
      qed
      done
  qed
  done

lemma proof_of_coinChange_entail_wit_5_2 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_5_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for coins coinsSize amount dp i coin j
  proof -
    note S = proof_of_coinChange_entail_wit_5_2_split_goal_1
    note T = S[THEN spec, where x=coins, THEN spec, where x=coinsSize, THEN spec, where x=amount, THEN spec, where x=dp, THEN spec, where x=i,
      THEN spec, where x=coin, THEN spec, where x=j]
    have P: "DpCoinInnerProgress (sublist 0 i coins) coin dp (j+1) amount"
      by (rule T[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
        THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
        THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9),
        THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12),
        THEN mp, OF H(13)])
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_coinChange_entail_wit_6_1 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_6_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for coins coinsSize amount dp i coin j
  proof -
    note S = proof_of_coinChange_entail_wit_6_1_split_goal_1
      [THEN spec, where x=coins, THEN spec, where x=coinsSize,
       THEN spec, where x=amount, THEN spec, where x=dp,
       THEN spec, where x=i, THEN spec, where x=coin, THEN spec, where x=j]
    have P: "DpReachableTable (sublist 0 (i+1) coins) dp (amount+1)"
      by (rule S[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
        THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
        THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9),
        THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12)])
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_coinChange_entail_wit_6_2 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_6_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for coins coinsSize amount dp i
  proof -
    note S = proof_of_coinChange_entail_wit_6_2_split_goal_1
      [THEN spec, where x=coins, THEN spec, where x=coinsSize,
       THEN spec, where x=amount, THEN spec, where x=dp, THEN spec, where x=i]
    have P: "DpReachableTable (sublist 0 (i+1) coins) dp (amount+1)"
      by (rule S[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
        THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
        THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9)])
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_coinChange_entail_wit_7 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_7"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal for coins coins_addr size amount dp i
  proof -
    assume H: "size \<le> i" "size \<le> 100000" "0 \<le> amount" "amount \<le> 100000"
      "0 \<le> i" "i \<le> size" "list_all ((\<le>) 1) coins"
      "DpReachableTable (sublist 0 i coins) dp (amount+1)"
    have L: "IntArray.full coins_addr size coins \<subseteq> {m. Zlength coins=size}"
      using rules.IntArray.full_Zlength[of coins_addr size coins]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by auto
    have NA: "NoReachableAbove coins amount amount" unfolding NoReachableAbove_def by auto
    have T: "DpReachableTable coins dp (amount+1)" if "Zlength coins=size"
    proof -
      have E: "sublist 0 i coins=coins" using that H(1,6) unfolding sublist_def by simp
      show ?thesis using H(8) unfolding E .
    qed
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      using L T NA H(3) by fastforce
  qed
  done

lemma proof_of_coinChange_entail_wit_8 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_8"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for coins amount dp res
  proof -
    note S = proof_of_coinChange_entail_wit_8_split_goal_1
      [THEN spec, THEN spec, THEN spec, THEN spec]
    have N: "NoReachableAbove coins amount (res-1)" by (rule S[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6)])
    show ?thesis using N unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_coinChange_entail_wit_9_1 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_9_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for coins amount dp res
  proof -
    note P = proof_of_coinChange_entail_wit_9_1_split_goal_1[THEN spec, THEN spec, THEN spec, THEN spec]
    note S = proof_of_coinChange_entail_wit_9_1_split_goal_spatial[THEN spec, THEN spec, THEN spec, THEN spec]
    note PP = P[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5)]
    note SS = S[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5)]
    show ?thesis using PP SS unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by (blast 6)
  qed
  done

lemma proof_of_coinChange_entail_wit_9_2 [coin_change_goal_vc_proofs]: "vc.coinChange_entail_wit_9_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for coins amount dp res
  proof -
    note P = proof_of_coinChange_entail_wit_9_2_split_goal_1[THEN spec, THEN spec, THEN spec, THEN spec]
    note S = proof_of_coinChange_entail_wit_9_2_split_goal_spatial[THEN spec, THEN spec, THEN spec, THEN spec]
    note PP = P[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6)]
    note SS = S[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6)]
    show ?thesis using PP SS unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by (blast 6)
  qed
  done

end

end
