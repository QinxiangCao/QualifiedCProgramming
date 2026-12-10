theory P012_1139B_chocolates_proof_lib imports P012_1139B_chocolates_goal begin

lemma feasible_head_bound__chocolates:
  fixes cur :: int and s x y :: "int list"
  assumes hd: "DominantPurchase s x" and hs: "0 < Zlength s"
    and hy: "FeasiblePurchase (cur # s) y"
  shows "Znth 0 y 0 = 0 \<or> Znth 0 y 0 < Znth 0 x 0"
proof -
  obtain q ys where yy: "y = q # ys"
    using hy unfolding FeasiblePurchase_def by (cases y; auto)
  have ht: "FeasiblePurchase s ys"
    using feasible_purchase_tail__backward_transitions[rule_format (no_asm), OF hy]
    by (simp add: yy)
  have dom: "Znth 0 ys 0 \<le> Znth 0 x 0"
    using hd ht hs unfolding DominantPurchase_def by auto
  have orders: "\<forall>j i. (0 \<le> j \<and> j < i) \<and> i < Zlength (cur # s) \<longrightarrow> Znth j y 0 = 0 \<or> Znth j y 0 < Znth i y 0"
    using hy unfolding FeasiblePurchase_def by simp
  have rr: "(0 \<le> (0::int) \<and> (0::int) < 1) \<and> 1 < Zlength (cur # s)" using hs by simp
  have ord: "Znth 0 y 0 = 0 \<or> Znth 0 y 0 < Znth 1 y 0"
    by (rule orders[rule_format (no_asm), OF rr])
  have kp: "(0::int) < 1" by simp
  have oo: "q=0 \<or> q < Znth 0 ys 0" using ord by (simp add: yy Znth0_cons Znth_cons[OF kp])
  have "q=0 \<or> q < Znth 0 x 0" using oo dom by linarith
  then show ?thesis by (simp add: yy Znth0_cons)
qed

lemma suffix_step__chocolates:
  fixes a :: "int list" and i total prev p :: int
  assumes hi: "0 \<le> i" "i+1 < Zlength a"
    and hs: "SuffixDominantState a (i+1) total prev"
    and hp: "0 \<le> p" "p \<le> Znth i a 0"
    and ho: "p=0 \<or> (0 < prev \<and> p < prev)"
    and hm: "p = Znth i a 0 \<or> prev \<le> p+1"
  shows "SuffixDominantState a i (total+p) p"
proof -
  let ?s = "sublist (i+1) (Zlength a) a"
  obtain x where hd: "DominantPurchase ?s x" and ht: "total = foldr (+) x 0"
    and hh: "prev = Znth 0 x 0"
    using hs hi unfolding SuffixDominantState_def by auto
  have ri: "0 \<le> i+1 \<and> i+1 < Zlength a" using hi by linarith
  have sl: "0 < Zlength ?s"
    using sublist_step__backward_transitions[rule_format (no_asm), OF ri] by simp
  have hx: "FeasiblePurchase ?s x" using hd unfolding DominantPurchase_def by simp
  have len: "Zlength x = Zlength ?s" using hx unfolding FeasiblePurchase_def by simp
  have ordered: "\<forall>k. 0 \<le> k \<and> k < Zlength x \<longrightarrow> p=0 \<or> p < Znth k x 0"
  proof (intro allI impI)
    fix k :: int assume hk: "0 \<le> k \<and> k < Zlength x"
    show "p=0 \<or> p < Znth k x 0"
    proof (cases "p=0")
      case True then show ?thesis by simp
    next
      case False
      have pp: "0 < prev" "p < prev" using ho False by auto
      show ?thesis
      proof (cases "k=0")
        case True then show ?thesis using hh pp by simp
      next
        case False
        have rr: "(0 \<le> (0::int) \<and> 0 < k) \<and> k < Zlength ?s" using hk False len by auto
        have step: "Znth 0 x 0 = 0 \<or> Znth 0 x 0 < Znth k x 0"
          using hx rr unfolding FeasiblePurchase_def by blast
        show ?thesis using step hh pp by linarith
      qed
    qed
  qed
  have heads: "\<forall>y. FeasiblePurchase (Znth i a 0 # ?s) y \<longrightarrow> Znth 0 y 0 \<le> p"
  proof (intro allI impI)
    fix y :: "int list" assume hy: "FeasiblePurchase (Znth i a 0 # ?s) y"
    have hb: "Znth 0 y 0 \<le> Znth i a 0"
      using hy unfolding FeasiblePurchase_def by (auto simp: Znth0_cons)
    have hprev: "Znth 0 y 0 = 0 \<or> Znth 0 y 0 < prev"
      using feasible_head_bound__chocolates[OF hd sl hy] hh by simp
    show "Znth 0 y 0 \<le> p" using hb hprev hp hm by linarith
  qed
  have bounds: "0 \<le> p \<and> p \<le> Znth i a 0" using hp by simp
  have dc: "DominantPurchase (Znth i a 0 # ?s) (p#x)"
    by (rule dominant_purchase_cons__backward_transitions[rule_format (no_asm), OF hd bounds ordered heads])
  have rr: "0 \<le> i \<and> i < Zlength a" using hi by linarith
  have eq: "sublist i (Zlength a) a = Znth i a 0 # ?s"
    by (rule sublist_step__backward_transitions[rule_format (no_asm), OF rr])
  show ?thesis unfolding SuffixDominantState_def
    apply (rule exI[where x="p#x"])
    using dc hi ht eq by (simp add: Znth0_cons add.commute)
qed

lemma suffix_empty__chocolates:
  "SuffixDominantState xs (Zlength xs) 0 0"
  unfolding SuffixDominantState_def
  apply (rule exI[where x="[]"])
  using dominant_purchase_empty__initialization[rule_format, of xs] by simp

lemma dominant_singleton__chocolates:
  fixes c :: int
  assumes hc: "0 \<le> c"
  shows "DominantPurchase [c] [c]"
proof -
  have empty: "DominantPurchase [] []"
    using dominant_purchase_empty__initialization[rule_format, of "[]"] by (simp add: Zsublist_nil)
  have cap: "0 \<le> c \<and> c \<le> c" using hc by simp
  have tail: "\<forall>k. 0 \<le> k \<and> k < Zlength ([]::int list) \<longrightarrow> c=0 \<or> c < Znth k [] 0" by simp
  have head: "\<forall>y. FeasiblePurchase (c#[]) y \<longrightarrow> Znth 0 y 0 \<le> c"
  proof (intro allI impI)
    fix y :: "int list"
    assume h: "FeasiblePurchase [c] y"
    have b: "\<forall>i. 0 \<le> i \<and> i < Zlength [c] \<longrightarrow> 0 \<le> Znth i y 0 \<and> Znth i y 0 \<le> Znth i [c] 0"
      using h unfolding FeasiblePurchase_def by simp
    show "Znth 0 y 0 \<le> c" using b[rule_format, of 0] by (simp add: Znth0_cons)
  qed
  show ?thesis
    using dominant_purchase_cons__backward_transitions[rule_format (no_asm), OF empty cap tail head] .
qed

lemma suffix_last__chocolates:
  fixes xs :: "int list" and n :: int
  assumes hn: "1 \<le> n" "n = Zlength xs" and hc: "0 \<le> Znth (n-1) xs 0"
  shows "SuffixDominantState xs (n-1) (Znth (n-1) xs 0) (Znth (n-1) xs 0)"
proof -
  have hi: "0 \<le> n-1 \<and> n-1 < Zlength xs" using hn by linarith
  have eq: "sublist (n-1) (Zlength xs) xs = [Znth (n-1) xs 0]"
    using sublist_step__backward_transitions[rule_format, OF hi] hn by (simp add: Zsublist_nil)
  have hd: "DominantPurchase (sublist (n-1) (Zlength xs) xs) [Znth (n-1) xs 0]"
    using dominant_singleton__chocolates[OF hc] eq by simp
  show ?thesis unfolding SuffixDominantState_def
    apply (rule exI[where x="[Znth (n-1) xs 0]"])
    using hd hn by (simp add: Znth0_cons)
qed
end
