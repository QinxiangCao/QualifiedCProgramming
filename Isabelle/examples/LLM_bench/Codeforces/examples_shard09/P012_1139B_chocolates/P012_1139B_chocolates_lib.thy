theory P012_1139B_chocolates_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition FeasiblePurchase :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "FeasiblePurchase a x \<longleftrightarrow>
    Zlength x = Zlength a \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength a \<longrightarrow> 0 \<le> Znth i x 0 \<and> Znth i x 0 \<le> Znth i a 0) \<and>
    (\<forall>j i. (0 \<le> j \<and> j < i) \<and> i < Zlength a \<longrightarrow> Znth j x 0 = 0 \<or> Znth j x 0 < Znth i x 0)"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre a \<longleftrightarrow> (1 \<le> Zlength a \<and> Zlength a \<le> 200000) \<and>
    list_all (\<lambda>x. 1 \<le> x \<and> x \<le> 1000000000) a"

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec a out \<longleftrightarrow> max_value_of_subset (\<le>)
    (\<lambda>v. \<exists>x. FeasiblePurchase a x \<and> v = foldr (+) x 0) (\<lambda>x. x) out"

definition DominantPurchase :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "DominantPurchase a x \<longleftrightarrow> FeasiblePurchase a x \<and>
    (\<forall>y. FeasiblePurchase a y \<longrightarrow> (\<forall>k. 0 \<le> k \<and> k < Zlength a \<longrightarrow> Znth k y 0 \<le> Znth k x 0))"

definition SuffixDominantState :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "SuffixDominantState a lo total prev \<longleftrightarrow> (\<exists>x.
    DominantPurchase (sublist lo (Zlength a) a) x \<and>
    total = foldr (+) x 0 \<and>
    (lo = Zlength a \<longrightarrow> prev = 0) \<and>
    (lo < Zlength a \<longrightarrow> prev = Znth 0 x 0))" for a lo total prev

lemma dominant_purchase_empty__initialization:
  "\<forall>a :: int list. DominantPurchase (sublist (Zlength a) (Zlength a) a) []"
  by (simp add: DominantPurchase_def FeasiblePurchase_def Zsublist_nil)

lemma sublist_step__backward_transitions:
  "\<forall>(a :: int list) i. 0 \<le> i \<and> i < Zlength a \<longrightarrow>
    sublist i (Zlength a) a = Znth i a 0 # sublist (i + 1) (Zlength a) a"
proof (intro allI impI)
  fix a :: "int list" and i :: int
  assume h: "0 \<le> i \<and> i < Zlength a"
  have eq: "sublist i (Zlength a) a = sublist i (i+1) a @ sublist (i+1) (Zlength a) a"
    by (rule sublist_split; use h in linarith)
  show "sublist i (Zlength a) a = Znth i a 0 # sublist (i+1) (Zlength a) a"
    using eq sublist_single[of i a 0] h by simp
qed

lemma feasible_purchase_cons__backward_transitions:
  "\<forall>(cur :: int) p s x. FeasiblePurchase s x \<longrightarrow>
    (0 \<le> p \<and> p \<le> cur) \<longrightarrow>
    (\<forall>k. 0 \<le> k \<and> k < Zlength x \<longrightarrow> p = 0 \<or> p < Znth k x 0) \<longrightarrow>
    FeasiblePurchase (cur # s) (p # x)"
proof (intro allI impI)
  fix cur p :: int and s x :: "int list"
  assume hf: "FeasiblePurchase s x" and hp: "0 \<le> p \<and> p \<le> cur"
    and ht: "\<forall>k. 0 \<le> k \<and> k < Zlength x \<longrightarrow> p = 0 \<or> p < Znth k x 0"
  have len: "Zlength x = Zlength s" and hb: "\<forall>i. 0 \<le> i \<and> i < Zlength s \<longrightarrow> 0 \<le> Znth i x 0 \<and> Znth i x 0 \<le> Znth i s 0"
    and ho: "\<forall>j i. (0 \<le> j \<and> j < i) \<and> i < Zlength s \<longrightarrow> Znth j x 0 = 0 \<or> Znth j x 0 < Znth i x 0"
    using hf unfolding FeasiblePurchase_def by auto
  have bounds: "\<forall>k. 0 \<le> k \<and> k < Zlength (cur # s) \<longrightarrow> 0 \<le> Znth k (p # x) 0 \<and> Znth k (p # x) 0 \<le> Znth k (cur # s) 0"
  proof (intro allI impI)
    fix k :: int assume hk: "0 \<le> k \<and> k < Zlength (cur # s)"
    show "0 \<le> Znth k (p # x) 0 \<and> Znth k (p # x) 0 \<le> Znth k (cur # s) 0"
    proof (cases "k = 0")
      case True then show ?thesis using hp by (simp add: Znth0_cons)
    next
      case False
      have kp: "0 < k" and kr: "0 \<le> k-1 \<and> k-1 < Zlength s" using hk False by auto
      show ?thesis using hb[rule_format, OF kr] by (simp only: Znth_cons[OF kp])
    qed
  qed
  have ordered: "\<forall>j k. (0 \<le> j \<and> j < k) \<and> k < Zlength (cur # s) \<longrightarrow> Znth j (p # x) 0 = 0 \<or> Znth j (p # x) 0 < Znth k (p # x) 0"
  proof (intro allI impI)
    fix j k :: int assume hjk: "(0 \<le> j \<and> j < k) \<and> k < Zlength (cur # s)"
    have kp: "0 < k" and kr: "0 \<le> k-1 \<and> k-1 < Zlength x" using hjk len by auto
    show "Znth j (p # x) 0 = 0 \<or> Znth j (p # x) 0 < Znth k (p # x) 0"
    proof (cases "j = 0")
      case True then show ?thesis using ht[rule_format, OF kr] by (simp only: Znth0_cons Znth_cons[OF kp])
    next
      case False
      have jp: "0 < j" and rr: "(0 \<le> j-1 \<and> j-1 < k-1) \<and> k-1 < Zlength s" using hjk False by auto
      show ?thesis using ho[rule_format, OF rr] by (simp only: Znth_cons[OF jp] Znth_cons[OF kp])
    qed
  qed
  show "FeasiblePurchase (cur # s) (p # x)" unfolding FeasiblePurchase_def using len bounds ordered by simp
qed

lemma feasible_purchase_tail__backward_transitions:
  "\<forall>(cur :: int) s y. FeasiblePurchase (cur # s) y \<longrightarrow> FeasiblePurchase s (tl y)"
proof (intro allI impI)
  fix cur :: int and s y :: "int list"
  assume hf: "FeasiblePurchase (cur # s) y"
  obtain q ys where yy: "y = q # ys" using hf unfolding FeasiblePurchase_def by (cases y; auto)
  have len: "Zlength ys = Zlength s" using hf unfolding yy FeasiblePurchase_def by simp
  have bounds: "\<forall>k. 0 \<le> k \<and> k < Zlength s \<longrightarrow> 0 \<le> Znth k ys 0 \<and> Znth k ys 0 \<le> Znth k s 0"
  proof (intro allI impI)
    fix k :: int assume hk: "0 \<le> k \<and> k < Zlength s"
    have kp: "0 < k+1" and kr: "0 \<le> k+1 \<and> k+1 < Zlength (cur # s)" using hk by auto
    have "0 \<le> Znth (k+1) y 0 \<and> Znth (k+1) y 0 \<le> Znth (k+1) (cur # s) 0" using hf kr unfolding FeasiblePurchase_def by blast
    then show "0 \<le> Znth k ys 0 \<and> Znth k ys 0 \<le> Znth k s 0" by (simp add: yy Znth_cons[OF kp])
  qed
  have ordered: "\<forall>j k. (0 \<le> j \<and> j < k) \<and> k < Zlength s \<longrightarrow> Znth j ys 0 = 0 \<or> Znth j ys 0 < Znth k ys 0"
  proof (intro allI impI)
    fix j k :: int assume hjk: "(0 \<le> j \<and> j < k) \<and> k < Zlength s"
    have jp: "0 < j+1" and kp: "0 < k+1" and rr: "(0 \<le> j+1 \<and> j+1 < k+1) \<and> k+1 < Zlength (cur # s)" using hjk by auto
    have "Znth (j+1) y 0 = 0 \<or> Znth (j+1) y 0 < Znth (k+1) y 0" using hf rr unfolding FeasiblePurchase_def by blast
    then show "Znth j ys 0 = 0 \<or> Znth j ys 0 < Znth k ys 0" by (simp add: yy Znth_cons[OF jp] Znth_cons[OF kp])
  qed
  show "FeasiblePurchase s (tl y)" unfolding yy FeasiblePurchase_def using len bounds ordered by simp
qed

lemma dominant_purchase_cons__backward_transitions:
  "\<forall>(cur :: int) p s x. DominantPurchase s x \<longrightarrow> (0 \<le> p \<and> p \<le> cur) \<longrightarrow>
    (\<forall>k. 0 \<le> k \<and> k < Zlength x \<longrightarrow> p = 0 \<or> p < Znth k x 0) \<longrightarrow>
    (\<forall>y. FeasiblePurchase (cur # s) y \<longrightarrow> Znth 0 y 0 \<le> p) \<longrightarrow>
    DominantPurchase (cur # s) (p # x)"
proof (intro allI impI)
  fix cur p :: int and s x :: "int list"
  assume hd: "DominantPurchase s x" and hp: "0 \<le> p \<and> p \<le> cur"
    and ht: "\<forall>k. 0 \<le> k \<and> k < Zlength x \<longrightarrow> p = 0 \<or> p < Znth k x 0"
    and hh: "\<forall>y. FeasiblePurchase (cur # s) y \<longrightarrow> Znth 0 y 0 \<le> p"
  have feasible: "FeasiblePurchase (cur # s) (p # x)"
    using feasible_purchase_cons__backward_transitions hd hp ht unfolding DominantPurchase_def by blast
  have dominates: "\<forall>y. FeasiblePurchase (cur # s) y \<longrightarrow> (\<forall>k. 0 \<le> k \<and> k < Zlength (cur # s) \<longrightarrow> Znth k y 0 \<le> Znth k (p # x) 0)"
  proof (intro allI impI)
    fix y :: "int list" and k :: int
    assume hy: "FeasiblePurchase (cur # s) y" and hk: "0 \<le> k \<and> k < Zlength (cur # s)"
    show "Znth k y 0 \<le> Znth k (p # x) 0"
    proof (cases "k=0")
      case True then show ?thesis using hh hy by (simp add: Znth0_cons)
    next
      case False
      obtain q ys where yy: "y=q#ys" using hy unfolding FeasiblePurchase_def by (cases y; auto)
      have tail: "FeasiblePurchase s ys" using feasible_purchase_tail__backward_transitions hy yy by fastforce
      have kp: "0 < k" and kr: "0 \<le> k-1 \<and> k-1 < Zlength s" using hk False by auto
      have "Znth (k-1) ys 0 \<le> Znth (k-1) x 0" using hd tail kr unfolding DominantPurchase_def by blast
      then show ?thesis by (simp only: yy Znth_cons[OF kp])
    qed
  qed
  show "DominantPurchase (cur # s) (p # x)" unfolding DominantPurchase_def using feasible dominates by blast
qed

lemma suffix_dominant_prepend__backward_transitions:
  "\<forall>(values :: int list) i total prev p.
    (0 \<le> i \<and> i < Zlength values) \<longrightarrow>
    SuffixDominantState values (i+1) total prev \<longrightarrow>
    (0 \<le> p \<and> p \<le> Znth i values 0) \<longrightarrow>
    (\<forall>x. DominantPurchase (sublist (i+1) (Zlength values) values) x \<longrightarrow>
      (\<forall>k. 0 \<le> k \<and> k < Zlength x \<longrightarrow> p=0 \<or> p < Znth k x 0)) \<longrightarrow>
    (\<forall>x. DominantPurchase (sublist (i+1) (Zlength values) values) x \<longrightarrow>
      (\<forall>y. FeasiblePurchase (Znth i values 0 # sublist (i+1) (Zlength values) values) y \<longrightarrow> Znth 0 y 0 \<le> p)) \<longrightarrow>
    SuffixDominantState values i (total+p) p"
proof (intro allI impI)
  fix "values" :: "int list" and i total prev p :: int
  assume hi: "0 \<le> i \<and> i < Zlength values"
    and hs: "SuffixDominantState values (i+1) total prev"
    and hp: "0 \<le> p \<and> p \<le> Znth i values 0"
    and ht: "\<forall>x. DominantPurchase (sublist (i+1) (Zlength values) values) x \<longrightarrow> (\<forall>k. 0 \<le> k \<and> k < Zlength x \<longrightarrow> p=0 \<or> p < Znth k x 0)"
    and hh: "\<forall>x. DominantPurchase (sublist (i+1) (Zlength values) values) x \<longrightarrow> (\<forall>y. FeasiblePurchase (Znth i values 0 # sublist (i+1) (Zlength values) values) y \<longrightarrow> Znth 0 y 0 \<le> p)"
  obtain x where hd: "DominantPurchase (sublist (i+1) (Zlength values) values) x" and total: "total = foldr (+) x 0"
    using hs unfolding SuffixDominantState_def by blast
  have dc: "DominantPurchase (Znth i values 0 # sublist (i+1) (Zlength values) values) (p#x)"
    using dominant_purchase_cons__backward_transitions hd hp ht hh by blast
  have eq: "sublist i (Zlength values) values = Znth i values 0 # sublist (i+1) (Zlength values) values"
    using sublist_step__backward_transitions hi by blast
  show "SuffixDominantState values i (total+p) p"
    unfolding SuffixDominantState_def
    apply (rule exI[where x="p#x"])
    using dc hi total eq by (simp add: Znth0_cons)
qed

lemma fold_right_Z_add_le__final_result:
  "\<forall>xs ys :: int list. Zlength xs = Zlength ys \<longrightarrow>
    (\<forall>k. 0 \<le> k \<and> k < Zlength xs \<longrightarrow> Znth k xs 0 \<le> Znth k ys 0) \<longrightarrow>
    foldr (+) xs 0 \<le> foldr (+) ys 0"
proof (intro allI impI)
  fix xs ys :: "int list"
  assume hl: "Zlength xs = Zlength ys"
    and hp: "\<forall>k. 0 \<le> k \<and> k < Zlength xs \<longrightarrow> Znth k xs 0 \<le> Znth k ys 0"
  show "foldr (+) xs 0 \<le> foldr (+) ys 0" using hl hp
  proof (induction xs arbitrary: ys)
    case Nil then show ?case by (cases ys; simp)
  next
    case (Cons x xs)
    obtain y zs where yy: "ys=y#zs" using Cons.prems(1) by (cases ys; auto)
    have len: "Zlength xs = Zlength zs" using Cons.prems(1) yy by simp
    have head: "x \<le> y" using Cons.prems(2)[rule_format, of 0] by (simp add: yy Znth0_cons)
    have point: "\<forall>k. 0 \<le> k \<and> k < Zlength xs \<longrightarrow> Znth k xs 0 \<le> Znth k zs 0"
    proof (intro allI impI)
      fix k :: int assume hk: "0 \<le> k \<and> k < Zlength xs"
      have kr: "0 \<le> k+1 \<and> k+1 < Zlength (x#xs)" and kp: "0 < k+1" using hk by auto
      show "Znth k xs 0 \<le> Znth k zs 0" using Cons.prems(2)[rule_format, OF kr] by (simp add: yy Znth_cons[OF kp])
    qed
    show ?case using Cons.IH[OF len point] head by (simp add: yy)
  qed
qed

lemma suffix_dominant_state_to_spec__final_result:
  "\<forall>a total prev. SuffixDominantState a 0 total prev \<longrightarrow> Spec a total"
proof (intro allI impI)
  fix a :: "int list" and total prev :: int
  assume hs: "SuffixDominantState a 0 total prev"
  obtain x where hd: "DominantPurchase a x" and total: "total=foldr (+) x 0"
    using hs unfolding SuffixDominantState_def by (auto simp: sublist_self)
  have hx: "FeasiblePurchase a x" using hd unfolding DominantPurchase_def by blast
  have upper: "\<forall>v. (\<exists>y. FeasiblePurchase a y \<and> v=foldr (+) y 0) \<longrightarrow> v \<le> foldr (+) x 0"
  proof (intro allI impI)
    fix v :: int assume hv: "\<exists>y. FeasiblePurchase a y \<and> v=foldr (+) y 0"
    obtain y where hy: "FeasiblePurchase a y" and vv: "v=foldr (+) y 0" using hv by blast
    have len: "Zlength y = Zlength x" using hx hy unfolding FeasiblePurchase_def by auto
    have ya: "Zlength y = Zlength a" using hy unfolding FeasiblePurchase_def by auto
    have dominates: "\<forall>y. FeasiblePurchase a y \<longrightarrow> (\<forall>k. 0 \<le> k \<and> k < Zlength a \<longrightarrow> Znth k y 0 \<le> Znth k x 0)"
      using hd unfolding DominantPurchase_def by blast
    have point: "\<forall>k. 0 \<le> k \<and> k < Zlength y \<longrightarrow> Znth k y 0 \<le> Znth k x 0"
    proof (intro allI impI)
      fix k :: int assume hk: "0 \<le> k \<and> k < Zlength y"
      have ka: "0 \<le> k \<and> k < Zlength a" using hk ya by simp
      show "Znth k y 0 \<le> Znth k x 0" using dominates hy ka by blast
    qed
    have sums: "foldr (+) y 0 \<le> foldr (+) x 0"
      using fold_right_Z_add_le__final_result[rule_format (no_asm), OF len point] .
    show "v \<le> foldr (+) x 0" using sums vv by simp
  qed
  show "Spec a total" unfolding Spec_def max_value_of_subset_def max_object_of_subset_def
    using hx upper total by blast
qed

end
