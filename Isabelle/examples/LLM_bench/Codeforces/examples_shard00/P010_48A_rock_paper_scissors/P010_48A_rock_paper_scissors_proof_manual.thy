theory P010_48A_rock_paper_scissors_proof_manual
  imports P010_48A_rock_paper_scissors_goal P010_48A_rock_paper_scissors_proof_auto "Strategy_string.string_strategy_proof" "Strategy_array2.array2_strategy_proof" "Strategy_array2_char.array2_char_strategy_proof" "Strategy_array2_ext.array2_ext_strategy_proof"

  P010_48A_rock_paper_scissors_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P010_48A_rock_paper_scissors_goal.P010_48A_rock_paper_scissors_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_beats_return_wit_1_split_goal_1: "vc.beats_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for players mem g ia ib d
  proof -
    note A = h(12)[THEN spec[where x=ia], THEN mp, OF conjI[OF h(4) h(5)]]
    note B = h(12)[THEN spec[where x=ib], THEN mp, OF conjI[OF h(6) h(7)]]
    have ra: "Zlength (Znth ia mem []) = 16"
      and ha: "Znth 0 (Znth ia mem []) None = Some (Znth 0 (Znth ia players []) 0)"
      and rb: "Zlength (Znth ib mem []) = 16"
      and hb: "Znth 0 (Znth ib mem []) None = Some (Znth 0 (Znth ib players []) 0)"
      using A B by (meson order_refl)+
    have va: "Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0 = Znth 0 (Znth ia players []) 0"
      and ua: "Array2_ExtLib.Array2.replace_mixed_row ia
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0)) (Znth ia mem d)) mem = mem"
      using row_read__beats[OF h(4) h(5) h(11) ra ha] by blast+
    have vb: "Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0 = Znth 0 (Znth ib players []) 0"
      and ub: "Array2_ExtLib.Array2.replace_mixed_row ib
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0)) (Znth ib mem d)) mem = mem"
      using row_read__beats[OF h(6) h(7) h(11) rb hb] by blast+
    have ga: "Gesture (Znth ia players [])"
      and gb: "Gesture (Znth ib players [])"
      using player_gesture__beats[OF h(4) h(5) h(10)]
        player_gesture__beats[OF h(6) h(7) h(10)] by blast+
    have win: "Beats (Znth ia players []) (Znth ib players [])"
      apply (rule head_wins__beats[OF ga gb])
      using h va vb ua by simp
    show ?thesis
      by (simp add: win DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_beats_return_wit_1_split_goal_spatial: "vc.beats_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for players mem g ia ib d
  proof -
    note A = h(12)[THEN spec[where x=ia], THEN mp, OF conjI[OF h(4) h(5)]]
    note B = h(12)[THEN spec[where x=ib], THEN mp, OF conjI[OF h(6) h(7)]]
    have ra: "Zlength (Znth ia mem []) = 16"
      and ha: "Znth 0 (Znth ia mem []) None = Some (Znth 0 (Znth ia players []) 0)"
      and rb: "Zlength (Znth ib mem []) = 16"
      and hb: "Znth 0 (Znth ib mem []) None = Some (Znth 0 (Znth ib players []) 0)"
      using A B by (meson order_refl)+
    have va: "Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0 = Znth 0 (Znth ia players []) 0"
      and ua: "Array2_ExtLib.Array2.replace_mixed_row ia
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0)) (Znth ia mem d)) mem = mem"
      using row_read__beats[OF h(4) h(5) h(11) ra ha] by blast+
    have vb: "Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0 = Znth 0 (Znth ib players []) 0"
      and ub: "Array2_ExtLib.Array2.replace_mixed_row ib
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0)) (Znth ib mem d)) mem = mem"
      using row_read__beats[OF h(6) h(7) h(11) rb hb] by blast+
    show ?thesis
      unfolding ua ub DerivedNamesSig.derivable1_def by blast
  qed
  done

lemma proof_of_beats_return_wit_2_split_goal_1: "vc.beats_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for players mem g ia ib d
  proof -
    note A = h(11)[THEN spec[where x=ia], THEN mp, OF conjI[OF h(3) h(4)]]
    note B = h(11)[THEN spec[where x=ib], THEN mp, OF conjI[OF h(5) h(6)]]
    have ra: "Zlength (Znth ia mem []) = 16"
      and ha: "Znth 0 (Znth ia mem []) None = Some (Znth 0 (Znth ia players []) 0)"
      and rb: "Zlength (Znth ib mem []) = 16"
      and hb: "Znth 0 (Znth ib mem []) None = Some (Znth 0 (Znth ib players []) 0)"
      using A B by (meson order_refl)+
    have va: "Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0 = Znth 0 (Znth ia players []) 0"
      and ua: "Array2_ExtLib.Array2.replace_mixed_row ia
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0)) (Znth ia mem d)) mem = mem"
      using row_read__beats[OF h(3) h(4) h(10) ra ha] by blast+
    have vb: "Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0 = Znth 0 (Znth ib players []) 0"
      and ub: "Array2_ExtLib.Array2.replace_mixed_row ib
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0)) (Znth ib mem d)) mem = mem"
      using row_read__beats[OF h(5) h(6) h(10) rb hb] by blast+
    have ga: "Gesture (Znth ia players [])"
      and gb: "Gesture (Znth ib players [])"
      using player_gesture__beats[OF h(3) h(4) h(9)]
        player_gesture__beats[OF h(5) h(6) h(9)] by blast+
    have win: "Beats (Znth ia players []) (Znth ib players [])"
      apply (rule head_wins__beats[OF ga gb])
      using h va vb ua by simp
    show ?thesis
      by (simp add: win DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_beats_return_wit_2_split_goal_spatial: "vc.beats_return_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for players mem g ia ib d
  proof -
    note A = h(11)[THEN spec[where x=ia], THEN mp, OF conjI[OF h(3) h(4)]]
    note B = h(11)[THEN spec[where x=ib], THEN mp, OF conjI[OF h(5) h(6)]]
    have ra: "Zlength (Znth ia mem []) = 16"
      and ha: "Znth 0 (Znth ia mem []) None = Some (Znth 0 (Znth ia players []) 0)"
      and rb: "Zlength (Znth ib mem []) = 16"
      and hb: "Znth 0 (Znth ib mem []) None = Some (Znth 0 (Znth ib players []) 0)"
      using A B by (meson order_refl)+
    have va: "Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0 = Znth 0 (Znth ia players []) 0"
      and ua: "Array2_ExtLib.Array2.replace_mixed_row ia
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0)) (Znth ia mem d)) mem = mem"
      using row_read__beats[OF h(3) h(4) h(10) ra ha] by blast+
    have vb: "Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0 = Znth 0 (Znth ib players []) 0"
      and ub: "Array2_ExtLib.Array2.replace_mixed_row ib
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0)) (Znth ib mem d)) mem = mem"
      using row_read__beats[OF h(5) h(6) h(10) rb hb] by blast+
    show ?thesis
      unfolding ua ub DerivedNamesSig.derivable1_def by blast
  qed
  done

lemma proof_of_beats_return_wit_3_split_goal_1: "vc.beats_return_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    have CA: "Znth 0 (Znth ia gm []) None = Some (Znth 0 (Znth ia ps []) 0)"
      using H(13)[THEN spec, of ia] H(5) H(6) by auto
    have CB: "Znth 0 (Znth ib gm []) None = Some (Znth 0 (Znth ib ps []) 0)"
      using H(13)[THEN spec, of ib] H(7) H(8) by auto
    note A = row_bridge__beats[OF H(5) H(6) H(12) CA, where d=d]
    note B = row_bridge__beats[OF H(7) H(8) H(12) CB, where d=d]
    have GA: "Gesture (Znth ia ps [])"
      by (rule indexed_gesture__beats[OF H(11) H(5) H(6)])
    have GB: "Gesture (Znth ib ps [])"
      by (rule indexed_gesture__beats[OF H(11) H(7) H(8)])
    note C = H(1-4)[unfolded A(2), unfolded A(1) B(1)]
    have N: "\<not> Beats (Znth ia ps []) (Znth ib ps [])"
      using C beats_heads__beats[OF GA GB] by auto
    show ?thesis
      using N A(2) B(2)
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_beats_return_wit_3_split_goal_spatial: "vc.beats_return_wit_3_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    have CA: "Znth 0 (Znth ia gm []) None = Some (Znth 0 (Znth ia ps []) 0)"
      using H(13)[THEN spec, of ia] H(5) H(6) by auto
    have CB: "Znth 0 (Znth ib gm []) None = Some (Znth 0 (Znth ib ps []) 0)"
      using H(13)[THEN spec, of ib] H(7) H(8) by auto
    note A = row_bridge__beats[OF H(5) H(6) H(12) CA, where d=d]
    note B = row_bridge__beats[OF H(7) H(8) H(12) CB, where d=d]
    show ?thesis
      using A(2) B(2)
      by (simp add: DerivedNamesSig.derivable1_def)
  qed
  done

lemma proof_of_beats_return_wit_4_split_goal_1: "vc.beats_return_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for players mem g ia ib d
  proof -
    note A = h(13)[THEN spec[where x=ia], THEN mp, OF conjI[OF h(5) h(6)]]
    note B = h(13)[THEN spec[where x=ib], THEN mp, OF conjI[OF h(7) h(8)]]
    have ra: "Zlength (Znth ia mem []) = 16"
      and ha: "Znth 0 (Znth ia mem []) None = Some (Znth 0 (Znth ia players []) 0)"
      and rb: "Zlength (Znth ib mem []) = 16"
      and hb: "Znth 0 (Znth ib mem []) None = Some (Znth 0 (Znth ib players []) 0)"
      using A B by (meson order_refl)+
    have va: "Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0 = Znth 0 (Znth ia players []) 0"
      and ua: "Array2_ExtLib.Array2.replace_mixed_row ia
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0)) (Znth ia mem d)) mem = mem"
      using row_read__beats[OF h(5) h(6) h(12) ra ha] by blast+
    have vb: "Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0 = Znth 0 (Znth ib players []) 0"
      and ub: "Array2_ExtLib.Array2.replace_mixed_row ib
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0)) (Znth ib mem d)) mem = mem"
      using row_read__beats[OF h(7) h(8) h(12) rb hb] by blast+
    have ga: "Gesture (Znth ia players [])"
      and gb: "Gesture (Znth ib players [])"
      using player_gesture__beats[OF h(5) h(6) h(11)]
        player_gesture__beats[OF h(7) h(8) h(11)] by blast+
    have win: "Beats (Znth ia players []) (Znth ib players [])"
      apply (rule head_wins__beats[OF ga gb])
      using h va vb ua by simp
    show ?thesis
      by (simp add: win DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_beats_return_wit_4_split_goal_spatial: "vc.beats_return_wit_4_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for players mem g ia ib d
  proof -
    note A = h(13)[THEN spec[where x=ia], THEN mp, OF conjI[OF h(5) h(6)]]
    note B = h(13)[THEN spec[where x=ib], THEN mp, OF conjI[OF h(7) h(8)]]
    have ra: "Zlength (Znth ia mem []) = 16"
      and ha: "Znth 0 (Znth ia mem []) None = Some (Znth 0 (Znth ia players []) 0)"
      and rb: "Zlength (Znth ib mem []) = 16"
      and hb: "Znth 0 (Znth ib mem []) None = Some (Znth 0 (Znth ib players []) 0)"
      using A B by (meson order_refl)+
    have va: "Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0 = Znth 0 (Znth ia players []) 0"
      and ua: "Array2_ExtLib.Array2.replace_mixed_row ia
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ia mem d) 0)) (Znth ia mem d)) mem = mem"
      using row_read__beats[OF h(5) h(6) h(12) ra ha] by blast+
    have vb: "Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0 = Znth 0 (Znth ib players []) 0"
      and ub: "Array2_ExtLib.Array2.replace_mixed_row ib
        (replace_Znth 0 (Some (Array2_ExtLib.Array2.mixed_val (Znth ib mem d) 0)) (Znth ib mem d)) mem = mem"
      using row_read__beats[OF h(7) h(8) h(12) rb hb] by blast+
    show ?thesis
      unfolding ua ub DerivedNamesSig.derivable1_def by blast
  qed
  done

lemma proof_of_beats_return_wit_5_split_goal_1: "vc.beats_return_wit_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    have CA: "Znth 0 (Znth ia gm []) None = Some (Znth 0 (Znth ia ps []) 0)"
      using H(12)[THEN spec, of ia] H(4) H(5) by auto
    have CB: "Znth 0 (Znth ib gm []) None = Some (Znth 0 (Znth ib ps []) 0)"
      using H(12)[THEN spec, of ib] H(6) H(7) by auto
    note A = row_bridge__beats[OF H(4) H(5) H(11) CA, where d=d]
    note B = row_bridge__beats[OF H(6) H(7) H(11) CB, where d=d]
    have GA: "Gesture (Znth ia ps [])"
      by (rule indexed_gesture__beats[OF H(10) H(4) H(5)])
    have GB: "Gesture (Znth ib ps [])"
      by (rule indexed_gesture__beats[OF H(10) H(6) H(7)])
    have N: "\<not> Beats (Znth ia ps []) (Znth ib ps [])"
      using H(1-3) gesture_heads__beats[OF GA] A(1) by auto
    show ?thesis
      using N A(2) B(2)
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_beats_return_wit_5_split_goal_spatial: "vc.beats_return_wit_5_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    have CA: "Znth 0 (Znth ia gm []) None = Some (Znth 0 (Znth ia ps []) 0)"
      using H(12)[THEN spec, of ia] H(4) H(5) by auto
    have CB: "Znth 0 (Znth ib gm []) None = Some (Znth 0 (Znth ib ps []) 0)"
      using H(12)[THEN spec, of ib] H(6) H(7) by auto
    note A = row_bridge__beats[OF H(4) H(5) H(11) CA, where d=d]
    note B = row_bridge__beats[OF H(6) H(7) H(11) CB, where d=d]
    show ?thesis
      using A(2) B(2)
      by (simp add: DerivedNamesSig.derivable1_def)
  qed
  done

lemma proof_of_beats_return_wit_6_split_goal_1: "vc.beats_return_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    have CA: "Znth 0 (Znth ia gm []) None = Some (Znth 0 (Znth ia ps []) 0)"
      using H(13)[THEN spec, of ia] H(5) H(6) by auto
    have CB: "Znth 0 (Znth ib gm []) None = Some (Znth 0 (Znth ib ps []) 0)"
      using H(13)[THEN spec, of ib] H(7) H(8) by auto
    note A = row_bridge__beats[OF H(5) H(6) H(12) CA, where d=d]
    note B = row_bridge__beats[OF H(7) H(8) H(12) CB, where d=d]
    have GA: "Gesture (Znth ia ps [])"
      by (rule indexed_gesture__beats[OF H(11) H(5) H(6)])
    have GB: "Gesture (Znth ib ps [])"
      by (rule indexed_gesture__beats[OF H(11) H(7) H(8)])
    note C = H(1-4)[unfolded A(2), unfolded A(1) B(1)]
    have N: "\<not> Beats (Znth ia ps []) (Znth ib ps [])"
      using C beats_heads__beats[OF GA GB] by auto
    show ?thesis
      using N A(2) B(2)
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_beats_return_wit_6_split_goal_spatial: "vc.beats_return_wit_6_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    have CA: "Znth 0 (Znth ia gm []) None = Some (Znth 0 (Znth ia ps []) 0)"
      using H(13)[THEN spec, of ia] H(5) H(6) by auto
    have CB: "Znth 0 (Znth ib gm []) None = Some (Znth 0 (Znth ib ps []) 0)"
      using H(13)[THEN spec, of ib] H(7) H(8) by auto
    note A = row_bridge__beats[OF H(5) H(6) H(12) CA, where d=d]
    note B = row_bridge__beats[OF H(7) H(8) H(12) CB, where d=d]
    show ?thesis
      using A(2) B(2)
      by (simp add: DerivedNamesSig.derivable1_def)
  qed
  done

lemma proof_of_beats_return_wit_7_split_goal_1: "vc.beats_return_wit_7_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    have CA: "Znth 0 (Znth ia gm []) None = Some (Znth 0 (Znth ia ps []) 0)"
      using H(13)[THEN spec, of ia] H(5) H(6) by auto
    have CB: "Znth 0 (Znth ib gm []) None = Some (Znth 0 (Znth ib ps []) 0)"
      using H(13)[THEN spec, of ib] H(7) H(8) by auto
    note A = row_bridge__beats[OF H(5) H(6) H(12) CA, where d=d]
    note B = row_bridge__beats[OF H(7) H(8) H(12) CB, where d=d]
    have GA: "Gesture (Znth ia ps [])"
      by (rule indexed_gesture__beats[OF H(11) H(5) H(6)])
    have GB: "Gesture (Znth ib ps [])"
      by (rule indexed_gesture__beats[OF H(11) H(7) H(8)])
    note C = H(1-4)[unfolded A(2), unfolded A(1) B(1)]
    have N: "\<not> Beats (Znth ia ps []) (Znth ib ps [])"
      using C beats_heads__beats[OF GA GB] by auto
    show ?thesis
      using N A(2) B(2)
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_beats_return_wit_7_split_goal_spatial: "vc.beats_return_wit_7_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    have CA: "Znth 0 (Znth ia gm []) None = Some (Znth 0 (Znth ia ps []) 0)"
      using H(13)[THEN spec, of ia] H(5) H(6) by auto
    have CB: "Znth 0 (Znth ib gm []) None = Some (Znth 0 (Znth ib ps []) 0)"
      using H(13)[THEN spec, of ib] H(7) H(8) by auto
    note A = row_bridge__beats[OF H(5) H(6) H(12) CA, where d=d]
    note B = row_bridge__beats[OF H(7) H(8) H(12) CB, where d=d]
    show ?thesis
      using A(2) B(2)
      by (simp add: DerivedNamesSig.derivable1_def)
  qed
  done

lemma proof_of_beats_partial_solve_wit_1_pure_split_goal_1: "vc.beats_partial_solve_wit_1_pure_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for players rows g ia ib d
  proof -
    have R: "((((0 < Zlength (Znth ia players [])) \<and> Zlength (Znth ia players []) < 16) \<and>
      Zlength (Znth ia rows []) = 16) \<and>
      (\<forall>col. 0 \<le> col \<and> col < Zlength (Znth ia players []) \<longrightarrow>
        Znth col (Znth ia rows []) None = Some (Znth col (Znth ia players []) 0))) \<and>
      Znth (Zlength (Znth ia players [])) (Znth ia rows []) None = Some 0"
      using h(13)[THEN spec, of ia] h(5,6) by blast
    have hi: "ia < Zlength rows" using h(6,12) by simp
    have D: "Array2_ExtLib.Array2.mixed_def (Znth ia rows d) 0"
      apply (rule first_defined__beats[where players=players, OF h(5) hi])
      using R by blast+
    show ?thesis
      using D by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_beats_partial_solve_wit_2_pure_split_goal_1: "vc.beats_partial_solve_wit_2_pure_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for players rows g ia ib d
  proof -
    have R: "((((0 < Zlength (Znth ib players [])) \<and> Zlength (Znth ib players []) < 16) \<and>
      Zlength (Znth ib rows []) = 16) \<and>
      (\<forall>col. 0 \<le> col \<and> col < Zlength (Znth ib players []) \<longrightarrow>
        Znth col (Znth ib rows []) None = Some (Znth col (Znth ib players []) 0))) \<and>
      Znth (Zlength (Znth ib players [])) (Znth ib rows []) None = Some 0"
      using h(13)[THEN spec, of ib] h(7,8) by blast
    have hi: "ib < Zlength rows" using h(8,12) by simp
    have hai: "ia < Zlength rows" using h(6,12) by simp
    have D: "Array2_ExtLib.Array2.mixed_def (Znth ib rows d) 0"
      apply (rule first_defined__beats[where players=players, OF h(7) hi])
      using R by blast+
    have unchanged: "\<And>v. Znth ib (Array2_ExtLib.Array2.replace_mixed_row ia v rows) d = Znth ib rows d"
      unfolding Array2_ExtLib.Array2.replace_mixed_row_def
      by (rule Znth_replace_Znth_Diff[OF h(5) hai h(7) hi h(9)])
    show ?thesis using D
      by (simp add: unchanged DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_1: "vc.solver_partial_solve_wit_1_pure_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises h for players game g i
    using cyclic_bounds__solver[of i] h by auto
  done

lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_2: "vc.solver_partial_solve_wit_1_pure_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises h for players game g i
    using cyclic_bounds__solver[of i] h by auto
  done

lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_3: "vc.solver_partial_solve_wit_1_pure_split_goal_3"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises h for players game g i
    using cyclic_bounds__solver[of i] h by auto
  done

lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_4: "vc.solver_partial_solve_wit_1_pure_split_goal_4"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises h for players game g i m
  proof -
    have P: "\<forall>row::int. 0 \<le> row \<and> row < 3 \<longrightarrow> 0 < Zlength (Znth row players [])"
      using h(7) by (meson pre_positive__solver)
    show ?thesis using P h by auto
  qed
  done

lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_1: "vc.solver_partial_solve_wit_2_pure_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises h for players game g i retval mem
    using cyclic_bounds__solver[of i] h by auto
  done

lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_2: "vc.solver_partial_solve_wit_2_pure_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises h for players game g i retval mem
    using cyclic_bounds__solver[of i] h by auto
  done

lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_3: "vc.solver_partial_solve_wit_2_pure_split_goal_3"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises h for players game g i retval mem
    using cyclic_bounds__solver[of i] h by auto
  done

lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_4: "vc.solver_partial_solve_wit_2_pure_split_goal_4"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises h for players game g i retval m
  proof -
    have P: "\<forall>row::int. 0 \<le> row \<and> row < 3 \<longrightarrow> 0 < Zlength (Znth row players [])"
      using h(12) by (meson pre_positive__solver)
    show ?thesis using P h by auto
  qed
  done

lemma proof_of_beats_return_wit_1 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for players mem g ia ib d
  proof -
    note p = proof_of_beats_return_wit_1_split_goal_1[THEN spec[where x=players], THEN spec[where x=mem], THEN spec[where x=g], THEN spec[where x=ia], THEN spec[where x=ib], THEN spec[where x=d]]
    note s = proof_of_beats_return_wit_1_split_goal_spatial[THEN spec[where x=players], THEN spec[where x=mem], THEN spec[where x=g], THEN spec[where x=ia], THEN spec[where x=ib], THEN spec[where x=d]]
    show ?thesis using p s h
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by blast
  qed
  done

lemma proof_of_beats_return_wit_2 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for players mem g ia ib d
  proof -
    note p = proof_of_beats_return_wit_2_split_goal_1[THEN spec[where x=players], THEN spec[where x=mem], THEN spec[where x=g], THEN spec[where x=ia], THEN spec[where x=ib], THEN spec[where x=d]]
    note s = proof_of_beats_return_wit_2_split_goal_spatial[THEN spec[where x=players], THEN spec[where x=mem], THEN spec[where x=g], THEN spec[where x=ia], THEN spec[where x=ib], THEN spec[where x=d]]
    show ?thesis using p s h
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by blast
  qed
  done

lemma proof_of_beats_return_wit_3 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    note P = proof_of_beats_return_wit_3_split_goal_1[rule_format (no_asm), OF H]
    note S = proof_of_beats_return_wit_3_split_goal_spatial[rule_format (no_asm), OF H]
    show ?thesis using P S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by auto
  qed
  done

lemma proof_of_beats_return_wit_4 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for players mem g ia ib d
  proof -
    note p = proof_of_beats_return_wit_4_split_goal_1[THEN spec[where x=players], THEN spec[where x=mem], THEN spec[where x=g], THEN spec[where x=ia], THEN spec[where x=ib], THEN spec[where x=d]]
    note s = proof_of_beats_return_wit_4_split_goal_spatial[THEN spec[where x=players], THEN spec[where x=mem], THEN spec[where x=g], THEN spec[where x=ia], THEN spec[where x=ib], THEN spec[where x=d]]
    show ?thesis using p s h
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by blast
  qed
  done

lemma proof_of_beats_return_wit_5 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_return_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    note P = proof_of_beats_return_wit_5_split_goal_1[rule_format (no_asm), OF H]
    note S = proof_of_beats_return_wit_5_split_goal_spatial[rule_format (no_asm), OF H]
    show ?thesis using P S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by auto
  qed
  done

lemma proof_of_beats_return_wit_6 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_return_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    note P = proof_of_beats_return_wit_6_split_goal_1[rule_format (no_asm), OF H]
    note S = proof_of_beats_return_wit_6_split_goal_spatial[rule_format (no_asm), OF H]
    show ?thesis using P S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by auto
  qed
  done

lemma proof_of_beats_return_wit_7 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_return_wit_7"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ps gm g ia ib d
  proof -
    note P = proof_of_beats_return_wit_7_split_goal_1[rule_format (no_asm), OF H]
    note S = proof_of_beats_return_wit_7_split_goal_spatial[rule_format (no_asm), OF H]
    show ?thesis using P S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by auto
  qed
  done

lemma proof_of_beats_partial_solve_wit_1_pure [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_partial_solve_wit_1_pure"
  apply (rule disjI2)
  apply (rule proof_of_beats_partial_solve_wit_1_pure_split_goal_1)
  done

lemma proof_of_beats_partial_solve_wit_2_pure [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_partial_solve_wit_2_pure"
  apply (rule disjI2)
  apply (rule proof_of_beats_partial_solve_wit_2_pure_split_goal_1)
  done

lemma proof_of_solver_entail_wit_1 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  using proof_of_solver_entail_wit_1_split_goal_1
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by simp

lemma proof_of_solver_return_wit_1 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for players mem g i
  proof -
    have ieq: "i = 3" using h(1,3) by linarith
    note n0 = h(8)[rule_format, of 0]
    note n1 = h(8)[rule_format, of 1]
    note n2 = h(8)[rule_format, of 2]
    have S: "Spec (Znth 0 players []) (Znth 1 players []) (Znth 2 players []) [63]"
      using n0 n1 n2 ieq unfolding Spec_def zrem_def smod_int_alt_def by auto
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (rule CollectI)
      apply (rule exI[where x="[63]"])
      using S by (simp add: Znth_def)
  qed
  done

lemma proof_of_solver_return_wit_2 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for players mem g i r r2
  proof -
    have B2: "Beats (Znth 0 players []) (Znth 2 players [])"
      using h(5) h(2) h(1) by (simp add: zrem_def smod_int_alt_def)
    have B1: "Beats (Znth 0 players []) (Znth 1 players [])"
      using h(10) h(7) h(1) by (simp add: zrem_def smod_int_alt_def)
    have S: "Spec (Znth 0 players []) (Znth 1 players []) (Znth 2 players []) [70]"
      using B1 B2 unfolding Spec_def by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (rule CollectI)
      apply (rule exI[where x="[70]"])
      using S by (simp add: Znth_def)
  qed
  done

lemma proof_of_solver_return_wit_3 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for players mem g i r r2
  proof -
    have B0: "Beats (Znth 1 players []) (Znth 0 players [])"
      using h(6) h(3) h(1) by (simp add: zrem_def smod_int_alt_def)
    have B2: "Beats (Znth 1 players []) (Znth 2 players [])"
      using h(11) h(8) h(1) by (simp add: zrem_def smod_int_alt_def)
    have S: "Spec (Znth 0 players []) (Znth 1 players []) (Znth 2 players []) [77]"
      using B0 B2 unfolding Spec_def by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (rule CollectI)
      apply (rule exI[where x="[77]"])
      using S by (simp add: Znth_def)
  qed
  done

lemma proof_of_solver_return_wit_4 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_return_wit_4"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for players mem g i r r2
  proof -
    have ieq: "i = 2" using h(1,2,13,14) by linarith
    have B1: "Beats (Znth 2 players []) (Znth 1 players [])"
      using h(6) h(3) ieq by (simp add: zrem_def smod_int_alt_def)
    have B0: "Beats (Znth 2 players []) (Znth 0 players [])"
      using h(11) h(8) ieq by (simp add: zrem_def smod_int_alt_def)
    have S: "Spec (Znth 0 players []) (Znth 1 players []) (Znth 2 players []) [83]"
      using B0 B1 unfolding Spec_def by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (rule CollectI)
      apply (rule exI[where x="[83]"])
      using S by (simp add: Znth_def)
  qed
  done

lemma proof_of_solver_partial_solve_wit_1_pure [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_partial_solve_wit_1_pure"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for players game g i
  proof -
    note A = proof_of_solver_partial_solve_wit_1_pure_split_goal_1[rule_format (no_asm), OF h(1-10)]
    note B = proof_of_solver_partial_solve_wit_1_pure_split_goal_2[rule_format (no_asm), OF h(1-10)]
    note C = proof_of_solver_partial_solve_wit_1_pure_split_goal_3[rule_format (no_asm), OF h(1-10)]
    note D = proof_of_solver_partial_solve_wit_1_pure_split_goal_4[rule_format (no_asm), OF h(1-10)]
    show ?thesis using A B C D
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_partial_solve_wit_2_pure [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_partial_solve_wit_2_pure"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for players game g i retval
  proof -
    note A = proof_of_solver_partial_solve_wit_2_pure_split_goal_1[rule_format (no_asm), OF h(1-15)]
    note B = proof_of_solver_partial_solve_wit_2_pure_split_goal_2[rule_format (no_asm), OF h(1-15)]
    note C = proof_of_solver_partial_solve_wit_2_pure_split_goal_3[rule_format (no_asm), OF h(1-15)]
    note D = proof_of_solver_partial_solve_wit_2_pure_split_goal_4[rule_format (no_asm), OF h(1-15)]
    show ?thesis using A B C D
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

end

end

