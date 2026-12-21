theory container_with_most_water_linear_proof_manual
  imports container_with_most_water_linear_goal container_with_most_water_linear_proof_auto

  container_with_most_water_linear_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: container_with_most_water_linear_goal.container_with_most_water_linear_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_maxAreaLinear_safety_wit_10_split_goal_1: "vc.maxAreaLinear_safety_wit_10_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for l p n left right best
  proof -
    have idx: "0 \<le> left" "left < Zlength l" using h by linarith+
    have hb: "0 \<le> Znth left l 0 \<and> Znth left l 0 \<le> 10000"
      by (rule height_bounds__water[OF h(12,13) idx])
    have wb: "0 \<le> right-left" "right-left \<le> 99999" using h by linarith+
    have pb: "0 \<le> (right-left)*Znth left l 0 \<and>
        (right-left)*Znth left l 0 \<le> 999990000"
      by (rule product_bounds__water[OF wb]) (use hb in auto)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using pb by auto
  qed
  done

lemma proof_of_maxAreaLinear_safety_wit_10_split_goal_2: "vc.maxAreaLinear_safety_wit_10_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for l p n left right best
  proof -
    have idx: "0 \<le> left" "left < Zlength l" using h by linarith+
    have hb: "0 \<le> Znth left l 0 \<and> Znth left l 0 \<le> 10000"
      by (rule height_bounds__water[OF h(12,13) idx])
    have wb: "0 \<le> right-left" "right-left \<le> 99999" using h by linarith+
    have pb: "0 \<le> (right-left)*Znth left l 0 \<and>
        (right-left)*Znth left l 0 \<le> 999990000"
      by (rule product_bounds__water[OF wb]) (use hb in auto)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using pb by auto
  qed
  done

lemma proof_of_maxAreaLinear_safety_wit_11_split_goal_1: "vc.maxAreaLinear_safety_wit_11_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for l p n left right best
  proof -
    have idx: "0 \<le> right" "right < Zlength l" using h by linarith+
    have hb: "0 \<le> Znth right l 0 \<and> Znth right l 0 \<le> 10000"
      by (rule height_bounds__water[OF h(12,13) idx])
    have wb: "0 \<le> right-left" "right-left \<le> 99999" using h by linarith+
    have pb: "0 \<le> (right-left)*Znth right l 0 \<and>
        (right-left)*Znth right l 0 \<le> 999990000"
      by (rule product_bounds__water[OF wb]) (use hb in auto)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using pb by auto
  qed
  done

lemma proof_of_maxAreaLinear_safety_wit_11_split_goal_2: "vc.maxAreaLinear_safety_wit_11_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for l p n left right best
  proof -
    have idx: "0 \<le> right" "right < Zlength l" using h by linarith+
    have hb: "0 \<le> Znth right l 0 \<and> Znth right l 0 \<le> 10000"
      by (rule height_bounds__water[OF h(12,13) idx])
    have wb: "0 \<le> right-left" "right-left \<le> 99999" using h by linarith+
    have pb: "0 \<le> (right-left)*Znth right l 0 \<and>
        (right-left)*Znth right l 0 \<le> 999990000"
      by (rule product_bounds__water[OF wb]) (use hb in auto)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using pb by auto
  qed
  done

lemma proof_of_maxAreaLinear_entail_wit_1_split_goal_1: "vc.maxAreaLinear_entail_wit_1_split_goal_1"
  unfolding LinearContainerTwoPointerInvariant_def LinearContainerBest_def
  LinearContainerRemaining_def LinearContainerPair_def
  by (intro allI impI conjI; auto; presburger)

lemma proof_of_maxAreaLinear_entail_wit_2_1_split_goal_1: "vc.maxAreaLinear_entail_wit_2_1_split_goal_1"
  proof (intro allI impI)
  fix l n left right best
  assume h: "(right-left)*Znth left l 0 > best"
    "Znth left l 0 < Znth right l 0"
    "left < right" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> right" "right < n"
    "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left right best"
    "list_all ((\<le>) 0) l" "list_all ((\<ge>) 10000) l"
  have pair: "LinearContainerPair l left right"
    using h(3,6,7,9) unfolding LinearContainerPair_def by auto
  have eq: "LinearContainerArea l left right = (right-left)*Znth left l 0"
    using h(2) unfolding LinearContainerArea_def LinearContainerHeight_def by simp
  have larger: "best < LinearContainerArea l left right" using h(1) eq by simp
  show "LinearContainerTwoPointerInvariant l left right ((right-left)*Znth left l 0)"
    using linear_container_invariant_update_best__best_update[OF h(12) pair larger] eq by simp
qed

lemma proof_of_maxAreaLinear_entail_wit_2_1_split_goal_2: "vc.maxAreaLinear_entail_wit_2_1_split_goal_2"
  proof (intro allI impI)
  fix l n left right best
  assume h: "(right-left)*Znth left l 0 > best"
    "Znth left l 0 < Znth right l 0"
    "left < right" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> right" "right < n"
    "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left right best"
    "list_all ((\<le>) 0) l" "list_all ((\<ge>) 10000) l"
  have lo: "0 \<le> left" using h by linarith
  have hi: "left < Zlength l" using h(3,6,9) by linarith
  have hb: "0 \<le> Znth left l 0 \<and> Znth left l 0 \<le> 10000"
    by (rule height_bounds_best_update__water[OF h(13,14) lo hi])
  show "(right-left)*Znth left l 0 \<le> 999990000"
    by (rule product_upper__water[OF h(5,7,9,3) hb[THEN conjunct1] hb[THEN conjunct2]])
qed

lemma proof_of_maxAreaLinear_entail_wit_2_1_split_goal_3: "vc.maxAreaLinear_entail_wit_2_1_split_goal_3"
  unfolding LinearContainerArea_def LinearContainerHeight_def
  by (intro allI impI) simp

lemma proof_of_maxAreaLinear_entail_wit_2_1_split_goal_4: "vc.maxAreaLinear_entail_wit_2_1_split_goal_4"
  proof (intro allI impI)
  fix l n left right best
  assume h: "(right-left)*Znth left l 0 > best"
    "Znth left l 0 < Znth right l 0"
    "left < right" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> right" "right < n"
    "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left right best"
    "list_all ((\<le>) 0) l" "list_all ((\<ge>) 10000) l"
  have lo: "0 \<le> left" using h by linarith
  have hi: "left < Zlength l" using h(3,6,9) by linarith
  have hb: "0 \<le> Znth left l 0 \<and> Znth left l 0 \<le> 10000"
    by (rule height_bounds_best_update__water[OF h(13,14) lo hi])
  show "Znth left l 0 \<le> 10000"
    using hb by blast
qed

lemma proof_of_maxAreaLinear_entail_wit_2_1_split_goal_5: "vc.maxAreaLinear_entail_wit_2_1_split_goal_5"
  proof (intro allI impI)
  fix l n left right best
  assume h: "(right-left)*Znth left l 0 > best"
    "Znth left l 0 < Znth right l 0"
    "left < right" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> right" "right < n"
    "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left right best"
    "list_all ((\<le>) 0) l" "list_all ((\<ge>) 10000) l"
  have lo: "0 \<le> left" using h by linarith
  have hi: "left < Zlength l" using h(3,6,9) by linarith
  have hb: "0 \<le> Znth left l 0 \<and> Znth left l 0 \<le> 10000"
    by (rule height_bounds_best_update__water[OF h(13,14) lo hi])
  show "0 \<le> Znth left l 0"
    using hb by blast
qed

lemma proof_of_maxAreaLinear_entail_wit_2_1_split_goal_6: "vc.maxAreaLinear_entail_wit_2_1_split_goal_6"
  unfolding LinearContainerArea_def LinearContainerHeight_def
  by (intro allI impI) simp

lemma proof_of_maxAreaLinear_entail_wit_2_2_split_goal_1: "vc.maxAreaLinear_entail_wit_2_2_split_goal_1"
  proof (intro allI impI)
  fix l n left right best
  assume h: "(right-left)*Znth right l 0 > best"
    "Znth left l 0 >= Znth right l 0"
    "left < right" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> right" "right < n"
    "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left right best"
    "list_all ((\<le>) 0) l" "list_all ((\<ge>) 10000) l"
  have pair: "LinearContainerPair l left right"
    using h(3,6,7,9) unfolding LinearContainerPair_def by auto
  have eq: "LinearContainerArea l left right = (right-left)*Znth right l 0"
    using h(2) unfolding LinearContainerArea_def LinearContainerHeight_def by simp
  have larger: "best < LinearContainerArea l left right" using h(1) eq by simp
  show "LinearContainerTwoPointerInvariant l left right ((right-left)*Znth right l 0)"
    using linear_container_invariant_update_best__best_update[OF h(12) pair larger] eq by simp
qed

lemma proof_of_maxAreaLinear_entail_wit_2_2_split_goal_2: "vc.maxAreaLinear_entail_wit_2_2_split_goal_2"
  proof (intro allI impI)
  fix l n left right best
  assume h: "(right-left)*Znth right l 0 > best"
    "Znth left l 0 >= Znth right l 0"
    "left < right" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> right" "right < n"
    "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left right best"
    "list_all ((\<le>) 0) l" "list_all ((\<ge>) 10000) l"
  have lo: "0 \<le> right" using h by linarith
  have hi: "right < Zlength l" using h(3,6,9) by linarith
  have hb: "0 \<le> Znth right l 0 \<and> Znth right l 0 \<le> 10000"
    by (rule height_bounds_best_update__water[OF h(13,14) lo hi])
  show "(right-left)*Znth right l 0 \<le> 999990000"
    by (rule product_upper__water[OF h(5,7,9,3) hb[THEN conjunct1] hb[THEN conjunct2]])
qed

lemma proof_of_maxAreaLinear_entail_wit_2_2_split_goal_3: "vc.maxAreaLinear_entail_wit_2_2_split_goal_3"
  unfolding LinearContainerArea_def LinearContainerHeight_def
  by (intro allI impI) simp

lemma proof_of_maxAreaLinear_entail_wit_2_2_split_goal_4: "vc.maxAreaLinear_entail_wit_2_2_split_goal_4"
  proof (intro allI impI)
  fix l n left right best
  assume h: "(right-left)*Znth right l 0 > best"
    "Znth left l 0 >= Znth right l 0"
    "left < right" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> right" "right < n"
    "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left right best"
    "list_all ((\<le>) 0) l" "list_all ((\<ge>) 10000) l"
  have lo: "0 \<le> right" using h by linarith
  have hi: "right < Zlength l" using h(3,6,9) by linarith
  have hb: "0 \<le> Znth right l 0 \<and> Znth right l 0 \<le> 10000"
    by (rule height_bounds_best_update__water[OF h(13,14) lo hi])
  show "Znth right l 0 \<le> 10000"
    using hb by blast
qed

lemma proof_of_maxAreaLinear_entail_wit_2_2_split_goal_5: "vc.maxAreaLinear_entail_wit_2_2_split_goal_5"
  proof (intro allI impI)
  fix l n left right best
  assume h: "(right-left)*Znth right l 0 > best"
    "Znth left l 0 >= Znth right l 0"
    "left < right" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> right" "right < n"
    "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left right best"
    "list_all ((\<le>) 0) l" "list_all ((\<ge>) 10000) l"
  have lo: "0 \<le> right" using h by linarith
  have hi: "right < Zlength l" using h(3,6,9) by linarith
  have hb: "0 \<le> Znth right l 0 \<and> Znth right l 0 \<le> 10000"
    by (rule height_bounds_best_update__water[OF h(13,14) lo hi])
  show "0 \<le> Znth right l 0"
    using hb by blast
qed

lemma proof_of_maxAreaLinear_entail_wit_2_2_split_goal_6: "vc.maxAreaLinear_entail_wit_2_2_split_goal_6"
  unfolding LinearContainerArea_def LinearContainerHeight_def
  by (intro allI impI) simp

lemma proof_of_maxAreaLinear_entail_wit_2_3_split_goal_1: "vc.maxAreaLinear_entail_wit_2_3_split_goal_1"
  proof (intro allI impI)
  fix l n left r best
  assume prems: "(r - left) * Znth left l 0 \<le> best" "Znth left l 0 < Znth r l 0"
    "left < r" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> r" "r < n" "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left r best"
    "list_all ((\<le>) (0::int)) l" "list_all ((\<ge>) (10000::int)) l"
  have bounds: "0 \<le> Znth left l 0 \<and> Znth left l 0 \<le> 10000"
    using height_bounds_unchanged__water[OF prems(13,14)] .
  have width: "0 \<le> r - left" using prems(3) by linarith
  show "0 \<le> (r - left) * Znth left l 0"
    by (rule mult_nonneg_nonneg[OF width bounds[THEN conjunct1]])
qed

lemma proof_of_maxAreaLinear_entail_wit_2_3_split_goal_2: "vc.maxAreaLinear_entail_wit_2_3_split_goal_2"
  unfolding LinearContainerArea_def LinearContainerHeight_def
  by (intro allI impI) (auto simp: min_def)

lemma proof_of_maxAreaLinear_entail_wit_2_3_split_goal_3: "vc.maxAreaLinear_entail_wit_2_3_split_goal_3"
  proof (intro allI impI)
  fix l n left r best
  assume prems: "(r - left) * Znth left l 0 \<le> best" "Znth left l 0 < Znth r l 0"
    "left < r" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> r" "r < n" "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left r best"
    "list_all ((\<le>) (0::int)) l" "list_all ((\<ge>) (10000::int)) l"
  have bounds: "0 \<le> Znth left l 0 \<and> Znth left l 0 \<le> 10000"
    using height_bounds_unchanged__water[OF prems(13,14)] .
  show "Znth left l 0 \<le> 10000" using bounds by simp
qed

lemma proof_of_maxAreaLinear_entail_wit_2_3_split_goal_4: "vc.maxAreaLinear_entail_wit_2_3_split_goal_4"
  proof (intro allI impI)
  fix l n left r best
  assume prems: "(r - left) * Znth left l 0 \<le> best" "Znth left l 0 < Znth r l 0"
    "left < r" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> r" "r < n" "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left r best"
    "list_all ((\<le>) (0::int)) l" "list_all ((\<ge>) (10000::int)) l"
  have bounds: "0 \<le> Znth left l 0 \<and> Znth left l 0 \<le> 10000"
    using height_bounds_unchanged__water[OF prems(13,14)] .
  show "0 \<le> Znth left l 0" using bounds by simp
qed

lemma proof_of_maxAreaLinear_entail_wit_2_3_split_goal_5: "vc.maxAreaLinear_entail_wit_2_3_split_goal_5"
  unfolding LinearContainerArea_def LinearContainerHeight_def
  by (intro allI impI) (auto simp: min_def)

lemma proof_of_maxAreaLinear_entail_wit_2_4_split_goal_1: "vc.maxAreaLinear_entail_wit_2_4_split_goal_1"
  proof (intro allI impI)
  fix l n left r best
  assume prems: "(r - left) * Znth r l 0 \<le> best" "Znth r l 0 \<le> Znth left l 0"
    "left < r" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> r" "r < n" "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left r best"
    "list_all ((\<le>) (0::int)) l" "list_all ((\<ge>) (10000::int)) l"
  have bounds: "0 \<le> Znth r l 0 \<and> Znth r l 0 \<le> 10000"
    using height_bounds_unchanged__water[OF prems(13,14)] .
  have width: "0 \<le> r - left" using prems(3) by linarith
  show "0 \<le> (r - left) * Znth r l 0"
    by (rule mult_nonneg_nonneg[OF width bounds[THEN conjunct1]])
qed

lemma proof_of_maxAreaLinear_entail_wit_2_4_split_goal_2: "vc.maxAreaLinear_entail_wit_2_4_split_goal_2"
  unfolding LinearContainerArea_def LinearContainerHeight_def
  by (intro allI impI) (auto simp: min_def)

lemma proof_of_maxAreaLinear_entail_wit_2_4_split_goal_3: "vc.maxAreaLinear_entail_wit_2_4_split_goal_3"
  proof (intro allI impI)
  fix l n left r best
  assume prems: "(r - left) * Znth r l 0 \<le> best" "Znth r l 0 \<le> Znth left l 0"
    "left < r" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> r" "r < n" "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left r best"
    "list_all ((\<le>) (0::int)) l" "list_all ((\<ge>) (10000::int)) l"
  have bounds: "0 \<le> Znth r l 0 \<and> Znth r l 0 \<le> 10000"
    using height_bounds_unchanged__water[OF prems(13,14)] .
  show "Znth r l 0 \<le> 10000" using bounds by simp
qed

lemma proof_of_maxAreaLinear_entail_wit_2_4_split_goal_4: "vc.maxAreaLinear_entail_wit_2_4_split_goal_4"
  proof (intro allI impI)
  fix l n left r best
  assume prems: "(r - left) * Znth r l 0 \<le> best" "Znth r l 0 \<le> Znth left l 0"
    "left < r" "2 \<le> n" "n \<le> 100000" "Zlength l = n"
    "0 \<le> left" "left \<le> r" "r < n" "0 \<le> best" "best \<le> 999990000"
    "LinearContainerTwoPointerInvariant l left r best"
    "list_all ((\<le>) (0::int)) l" "list_all ((\<ge>) (10000::int)) l"
  have bounds: "0 \<le> Znth r l 0 \<and> Znth r l 0 \<le> 10000"
    using height_bounds_unchanged__water[OF prems(13,14)] .
  show "0 \<le> Znth r l 0" using bounds by simp
qed

lemma proof_of_maxAreaLinear_entail_wit_2_4_split_goal_5: "vc.maxAreaLinear_entail_wit_2_4_split_goal_5"
  unfolding LinearContainerArea_def LinearContainerHeight_def
  by (intro allI impI) (auto simp: min_def)

lemma proof_of_maxAreaLinear_entail_wit_3_1_split_goal_1: "vc.maxAreaLinear_entail_wit_3_1_split_goal_1"
  proof (intro allI impI)
  fix l :: "int list"
    and heightSize_pre left right width shorterHeight area maximumArea :: int
  assume heights: "Znth left l 0 < Znth right l 0"
    and size: "2 \<le> heightSize_pre" "heightSize_pre \<le> 100000"
    and len: "Zlength l = heightSize_pre"
    and range: "0 \<le> left" "left < right" "right < heightSize_pre"
    and width: "width = right - left" "1 \<le> width" "width \<le> 99999"
    and shorter: "shorterHeight = LinearContainerHeight l left right"
      "0 \<le> shorterHeight" "shorterHeight \<le> 10000"
    and area: "area = LinearContainerArea l left right" "0 \<le> area"
      "area \<le> maximumArea"
    and best: "0 \<le> maximumArea" "maximumArea \<le> 999990000"
    and inv: "LinearContainerTwoPointerInvariant l left right maximumArea"
    and nn: "list_all ((\<le>) (0::int)) l"
    and ub: "list_all ((\<ge>) (10000::int)) l"
  have pair: "LinearContainerPair l left right"
    using range len unfolding LinearContainerPair_def by simp
  have bound: "LinearContainerArea l left right \<le> maximumArea" using area by simp
  show "LinearContainerTwoPointerInvariant l (left + 1) right maximumArea"
    by (rule linear_container_invariant_advance_left__pointer_transitions
      [OF list_nonnegative__water[OF nn] pair heights bound inv])
qed

lemma proof_of_maxAreaLinear_entail_wit_3_2_split_goal_1: "vc.maxAreaLinear_entail_wit_3_2_split_goal_1"
  proof (intro allI impI)
  fix l :: "int list"
    and heightSize_pre left right width shorterHeight area maximumArea :: int
  assume heights: "Znth right l 0 \<le> Znth left l 0"
    and size: "2 \<le> heightSize_pre" "heightSize_pre \<le> 100000"
    and len: "Zlength l = heightSize_pre"
    and range: "0 \<le> left" "left < right" "right < heightSize_pre"
    and width: "width = right - left" "1 \<le> width" "width \<le> 99999"
    and shorter: "shorterHeight = LinearContainerHeight l left right"
      "0 \<le> shorterHeight" "shorterHeight \<le> 10000"
    and area: "area = LinearContainerArea l left right" "0 \<le> area"
      "area \<le> maximumArea"
    and best: "0 \<le> maximumArea" "maximumArea \<le> 999990000"
    and inv: "LinearContainerTwoPointerInvariant l left right maximumArea"
    and nn: "list_all ((\<le>) (0::int)) l"
    and ub: "list_all ((\<ge>) (10000::int)) l"
  have pair: "LinearContainerPair l left right"
    using range len unfolding LinearContainerPair_def by simp
  have bound: "LinearContainerArea l left right \<le> maximumArea" using area by simp
  show "LinearContainerTwoPointerInvariant l left (right - 1) maximumArea"
    by (rule linear_container_invariant_retreat_right__pointer_transitions
      [OF list_nonnegative__water[OF nn] pair heights bound inv])
qed

lemma proof_of_maxAreaLinear_return_wit_1_split_goal_1: "vc.maxAreaLinear_return_wit_1_split_goal_1"
  proof (intro allI impI)
  fix l :: "int list" and heightSize_pre :: int and left :: int and right :: int and maximumArea :: int
  assume exit: "left \<ge> right"
    and size: "2 \<le> heightSize_pre"
    and size_max: "heightSize_pre \<le> 100000"
    and length: "Zlength l = heightSize_pre"
    and left_nonneg: "0 \<le> left"
    and ordered: "left \<le> right"
    and right_bound: "right < heightSize_pre"
    and best_nonneg: "0 \<le> maximumArea"
    and best_bound: "maximumArea \<le> 999990000"
    and inv: "LinearContainerTwoPointerInvariant l left right maximumArea"
    and nn: "list_all ((\<le>) (0::int)) l"
    and heights: "list_all ((\<ge>) (10000::int)) l"
  have closed: "left = right" using exit ordered by linarith
  have len: "2 \<le> Zlength l" using length size by linarith
  have nonneg: "\<forall>k. 0 \<le> k \<and> k < Zlength l \<longrightarrow> 0 \<le> Znth k l 0"
    by (rule list_nonnegative_final__water[OF nn])
  show "MaximumContainerArea l maximumArea"
    by (rule linear_container_closed_invariant_maximum__final_result[OF closed len nonneg inv])
qed

lemma proof_of_maxAreaLinear_safety_wit_10 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_10"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_safety_wit_10_split_goal_1[rule_format (no_asm), OF H]
    note S2 = proof_of_maxAreaLinear_safety_wit_10_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxAreaLinear_safety_wit_11 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_11"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_safety_wit_11_split_goal_1[rule_format (no_asm), OF H]
    note S2 = proof_of_maxAreaLinear_safety_wit_11_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxAreaLinear_entail_wit_1 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxAreaLinear_entail_wit_2_1 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_entail_wit_2_1_split_goal_1[rule_format (no_asm), OF H]
    note S2 = proof_of_maxAreaLinear_entail_wit_2_1_split_goal_2[rule_format (no_asm), OF H]
    note S3 = proof_of_maxAreaLinear_entail_wit_2_1_split_goal_3[rule_format (no_asm), OF H]
    note S4 = proof_of_maxAreaLinear_entail_wit_2_1_split_goal_4[rule_format (no_asm), OF H]
    note S5 = proof_of_maxAreaLinear_entail_wit_2_1_split_goal_5[rule_format (no_asm), OF H]
    note S6 = proof_of_maxAreaLinear_entail_wit_2_1_split_goal_6[rule_format (no_asm), OF H]
    show ?thesis using S1 S2 S3 S4 S5 S6
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxAreaLinear_entail_wit_2_2 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_entail_wit_2_2_split_goal_1[rule_format (no_asm), OF H]
    note S2 = proof_of_maxAreaLinear_entail_wit_2_2_split_goal_2[rule_format (no_asm), OF H]
    note S3 = proof_of_maxAreaLinear_entail_wit_2_2_split_goal_3[rule_format (no_asm), OF H]
    note S4 = proof_of_maxAreaLinear_entail_wit_2_2_split_goal_4[rule_format (no_asm), OF H]
    note S5 = proof_of_maxAreaLinear_entail_wit_2_2_split_goal_5[rule_format (no_asm), OF H]
    note S6 = proof_of_maxAreaLinear_entail_wit_2_2_split_goal_6[rule_format (no_asm), OF H]
    show ?thesis using S1 S2 S3 S4 S5 S6
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxAreaLinear_entail_wit_2_3 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_entail_wit_2_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_entail_wit_2_3_split_goal_1[rule_format (no_asm), OF H]
    note S2 = proof_of_maxAreaLinear_entail_wit_2_3_split_goal_2[rule_format (no_asm), OF H]
    note S3 = proof_of_maxAreaLinear_entail_wit_2_3_split_goal_3[rule_format (no_asm), OF H]
    note S4 = proof_of_maxAreaLinear_entail_wit_2_3_split_goal_4[rule_format (no_asm), OF H]
    note S5 = proof_of_maxAreaLinear_entail_wit_2_3_split_goal_5[rule_format (no_asm), OF H]
    show ?thesis using S1 S2 S3 S4 S5
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxAreaLinear_entail_wit_2_4 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_entail_wit_2_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_entail_wit_2_4_split_goal_1[rule_format (no_asm), OF H]
    note S2 = proof_of_maxAreaLinear_entail_wit_2_4_split_goal_2[rule_format (no_asm), OF H]
    note S3 = proof_of_maxAreaLinear_entail_wit_2_4_split_goal_3[rule_format (no_asm), OF H]
    note S4 = proof_of_maxAreaLinear_entail_wit_2_4_split_goal_4[rule_format (no_asm), OF H]
    note S5 = proof_of_maxAreaLinear_entail_wit_2_4_split_goal_5[rule_format (no_asm), OF H]
    show ?thesis using S1 S2 S3 S4 S5
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxAreaLinear_entail_wit_3_1 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_entail_wit_3_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxAreaLinear_entail_wit_3_2 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_entail_wit_3_2_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_maxAreaLinear_return_wit_1 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_maxAreaLinear_return_wit_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

end

end

