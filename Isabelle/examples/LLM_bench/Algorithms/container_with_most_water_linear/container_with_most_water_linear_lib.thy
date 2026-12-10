theory container_with_most_water_linear_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "MaxMinLib.MaxMin"
begin

definition LinearContainerHeight :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
 "LinearContainerHeight l i j = min (Znth i l 0) (Znth j l 0)"

definition LinearContainerArea :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
 "LinearContainerArea l i j = (j-i) * LinearContainerHeight l i j"

definition LinearContainerPair :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "LinearContainerPair l i j \<longleftrightarrow> 0 \<le> i \<and> i < j \<and> j < Zlength l"

definition MaximumContainerArea :: "int list \<Rightarrow> int \<Rightarrow> bool" where
 "MaximumContainerArea l answer \<longleftrightarrow> MaxMin.max_value_of_subset (\<le>)
   (\<lambda>ij. LinearContainerPair l (fst ij) (snd ij))
   (\<lambda>ij. LinearContainerArea l (fst ij) (snd ij)) answer"

lemma MaximumContainerArea_unfold:
 "MaximumContainerArea l answer \<longleftrightarrow>
  (\<exists>i j. LinearContainerPair l i j \<and> answer = LinearContainerArea l i j) \<and>
  (\<forall>i j. LinearContainerPair l i j \<longrightarrow> LinearContainerArea l i j \<le> answer)"
 unfolding MaximumContainerArea_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
 by auto

definition LinearContainerBest :: "int list \<Rightarrow> int \<Rightarrow> bool" where
 "LinearContainerBest l best \<longleftrightarrow> best = 0 \<or>
  (\<exists>i j. LinearContainerPair l i j \<and> best = LinearContainerArea l i j)"

definition LinearContainerRemaining :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "LinearContainerRemaining l lo hi i j \<longleftrightarrow> LinearContainerPair l i j \<and> lo \<le> i \<and> j \<le> hi"

definition LinearContainerTwoPointerInvariant :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "LinearContainerTwoPointerInvariant l lo hi best \<longleftrightarrow>
  LinearContainerBest l best \<and> (\<forall>i j. LinearContainerPair l i j \<longrightarrow>
   LinearContainerArea l i j \<le> best \<or> (\<exists>p q.
    LinearContainerRemaining l lo hi p q \<and> LinearContainerArea l i j \<le> LinearContainerArea l p q))"

lemma linear_container_invariant_update_best__best_update:
 assumes inv: "LinearContainerTwoPointerInvariant l lo hi old_best"
 and pair: "LinearContainerPair l lo hi"
 and larger: "old_best < LinearContainerArea l lo hi"
 shows "LinearContainerTwoPointerInvariant l lo hi (LinearContainerArea l lo hi)"
proof -
 have best: "LinearContainerBest l (LinearContainerArea l lo hi)"
  unfolding LinearContainerBest_def using pair by blast
 have frontier: "\<forall>i j. LinearContainerPair l i j \<longrightarrow> LinearContainerArea l i j \<le> old_best \<or>
   (\<exists>p q. LinearContainerRemaining l lo hi p q \<and> LinearContainerArea l i j \<le> LinearContainerArea l p q)"
  using inv unfolding LinearContainerTwoPointerInvariant_def by blast
 show ?thesis unfolding LinearContainerTwoPointerInvariant_def
 proof (intro conjI allI impI)
  show "LinearContainerBest l (LinearContainerArea l lo hi)" by fact
 next
  fix i j assume ij: "LinearContainerPair l i j"
  have cases: "LinearContainerArea l i j \<le> old_best \<or>
   (\<exists>p q. LinearContainerRemaining l lo hi p q \<and> LinearContainerArea l i j \<le> LinearContainerArea l p q)"
   using frontier ij by blast
  show "LinearContainerArea l i j \<le> LinearContainerArea l lo hi \<or>
   (\<exists>p q. LinearContainerRemaining l lo hi p q \<and> LinearContainerArea l i j \<le> LinearContainerArea l p q)"
   using cases larger by (elim disjE) (auto intro: order.trans less_imp_le)
 qed
qed

lemma linear_container_invariant_advance_left__pointer_transitions:
 assumes nn: "\<forall>k. 0 \<le> k \<and> k < Zlength l \<longrightarrow> 0 \<le> Znth k l 0"
 and current: "LinearContainerPair l lo hi"
 and heights: "Znth lo l 0 < Znth hi l 0"
 and bound: "LinearContainerArea l lo hi \<le> best"
 and inv: "LinearContainerTwoPointerInvariant l lo hi best"
 shows "LinearContainerTwoPointerInvariant l (lo+1) hi best"
proof -
 have ranges: "0 \<le> lo" "lo < hi" "hi < Zlength l"
  using current unfolding LinearContainerPair_def by auto
 have nnlo: "0 \<le> Znth lo l 0" using nn ranges by auto
 have best: "LinearContainerBest l best" and frontier:
  "\<forall>i j. LinearContainerPair l i j \<longrightarrow> LinearContainerArea l i j \<le> best \<or>
    (\<exists>p q. LinearContainerRemaining l lo hi p q \<and> LinearContainerArea l i j \<le> LinearContainerArea l p q)"
  using inv unfolding LinearContainerTwoPointerInvariant_def by auto
 show ?thesis unfolding LinearContainerTwoPointerInvariant_def
 proof (intro conjI allI impI)
  show "LinearContainerBest l best" by fact
 next
  fix i j assume ij: "LinearContainerPair l i j"
  show "LinearContainerArea l i j \<le> best \<or> (\<exists>p q. LinearContainerRemaining l (lo+1) hi p q \<and>
   LinearContainerArea l i j \<le> LinearContainerArea l p q)"
  proof (cases "LinearContainerArea l i j \<le> best")
   case True then show ?thesis by simp
  next
   case False
   obtain p q where remain: "LinearContainerRemaining l lo hi p q"
    and dom: "LinearContainerArea l i j \<le> LinearContainerArea l p q" using frontier ij False by blast
   have pr: "0 \<le> p" "p < q" "q < Zlength l" "lo \<le> p" "q \<le> hi"
    using remain unfolding LinearContainerRemaining_def LinearContainerPair_def by auto
   show ?thesis
   proof (cases "lo+1 \<le> p")
    case True then show ?thesis using remain dom unfolding LinearContainerRemaining_def by blast
   next
    case False
    have peq: "p = lo" using pr False by linarith
    have a: "(q-lo) * min (Znth lo l 0) (Znth q l 0) \<le> (q-lo) * Znth lo l 0"
     using pr peq by (intro mult_left_mono min.cobounded1) auto
    have b: "(q-lo) * Znth lo l 0 \<le> (hi-lo) * Znth lo l 0"
     using pr nnlo by (intro mult_right_mono) auto
    have "LinearContainerArea l p q \<le> LinearContainerArea l lo hi"
     unfolding peq LinearContainerArea_def LinearContainerHeight_def
     using order.trans[OF a b] heights by simp
    then show ?thesis using dom bound by linarith
   qed
  qed
 qed
qed

lemma linear_container_invariant_retreat_right__pointer_transitions:
 assumes nn: "\<forall>k. 0 \<le> k \<and> k < Zlength l \<longrightarrow> 0 \<le> Znth k l 0"
 and current: "LinearContainerPair l lo hi"
 and heights: "Znth hi l 0 \<le> Znth lo l 0"
 and bound: "LinearContainerArea l lo hi \<le> best"
 and inv: "LinearContainerTwoPointerInvariant l lo hi best"
 shows "LinearContainerTwoPointerInvariant l lo (hi-1) best"
proof -
 have ranges: "0 \<le> lo" "lo < hi" "hi < Zlength l"
  using current unfolding LinearContainerPair_def by auto
 have nnhi: "0 \<le> Znth hi l 0" using nn ranges by auto
 have best: "LinearContainerBest l best" and frontier:
  "\<forall>i j. LinearContainerPair l i j \<longrightarrow> LinearContainerArea l i j \<le> best \<or>
    (\<exists>p q. LinearContainerRemaining l lo hi p q \<and> LinearContainerArea l i j \<le> LinearContainerArea l p q)"
  using inv unfolding LinearContainerTwoPointerInvariant_def by auto
 show ?thesis unfolding LinearContainerTwoPointerInvariant_def
 proof (intro conjI allI impI)
  show "LinearContainerBest l best" by fact
 next
  fix i j assume ij: "LinearContainerPair l i j"
  show "LinearContainerArea l i j \<le> best \<or> (\<exists>p q. LinearContainerRemaining l lo (hi-1) p q \<and>
   LinearContainerArea l i j \<le> LinearContainerArea l p q)"
  proof (cases "LinearContainerArea l i j \<le> best")
   case True then show ?thesis by simp
  next
   case False
   obtain p q where remain: "LinearContainerRemaining l lo hi p q"
    and dom: "LinearContainerArea l i j \<le> LinearContainerArea l p q" using frontier ij False by blast
   have pr: "0 \<le> p" "p < q" "q < Zlength l" "lo \<le> p" "q \<le> hi"
    using remain unfolding LinearContainerRemaining_def LinearContainerPair_def by auto
   show ?thesis
   proof (cases "q \<le> hi-1")
    case True then show ?thesis using remain dom unfolding LinearContainerRemaining_def by blast
   next
    case False
    have qeq: "q = hi" using pr False by linarith
    have a: "(hi-p) * min (Znth p l 0) (Znth hi l 0) \<le> (hi-p) * Znth hi l 0"
     using pr qeq by (intro mult_left_mono min.cobounded2) auto
    have b: "(hi-p) * Znth hi l 0 \<le> (hi-lo) * Znth hi l 0"
     using pr nnhi by (intro mult_right_mono) auto
    have "LinearContainerArea l p q \<le> LinearContainerArea l lo hi"
     unfolding qeq LinearContainerArea_def LinearContainerHeight_def
     using order.trans[OF a b] heights by simp
    then show ?thesis using dom bound by linarith
   qed
  qed
 qed
qed

lemma linear_container_closed_invariant_maximum__final_result:
 assumes closed: "lo = hi" and len: "2 \<le> Zlength l"
 and nn: "\<forall>k. 0 \<le> k \<and> k < Zlength l \<longrightarrow> 0 \<le> Znth k l 0"
 and inv: "LinearContainerTwoPointerInvariant l lo hi best"
 shows "MaximumContainerArea l best"
proof -
 have no_remaining: "\<not> LinearContainerRemaining l lo hi p q" for p q
  using closed unfolding LinearContainerRemaining_def LinearContainerPair_def by linarith
 have dom: "\<forall>i j. LinearContainerPair l i j \<longrightarrow> LinearContainerArea l i j \<le> best"
  using inv no_remaining unfolding LinearContainerTwoPointerInvariant_def by blast
 have attained: "\<exists>i j. LinearContainerPair l i j \<and> best = LinearContainerArea l i j"
 proof (cases "best = 0")
  case True
  have pair: "LinearContainerPair l 0 1" using len unfolding LinearContainerPair_def by auto
  have index0: "0 \<le> (0::int) \<and> 0 < Zlength l" using len by linarith
  have index1: "0 \<le> (1::int) \<and> 1 < Zlength l" using len by linarith
  have nn0: "0 \<le> Znth 0 l 0" using nn[rule_format, OF index0] .
  have nn1: "0 \<le> Znth 1 l 0" using nn[rule_format, OF index1] .
  have nonneg: "0 \<le> LinearContainerArea l 0 1"
   using nn0 nn1 unfolding LinearContainerArea_def LinearContainerHeight_def by simp
  have upper: "LinearContainerArea l 0 1 \<le> best" using dom[rule_format, OF pair] .
  have "best = LinearContainerArea l 0 1" using upper nonneg True by linarith
  then show ?thesis using pair by blast
 next
  case False then show ?thesis using inv unfolding LinearContainerTwoPointerInvariant_def LinearContainerBest_def by blast
 qed
 show ?thesis using dom attained MaximumContainerArea_unfold by blast
qed

end
