theory MaxMin
  imports "SetsClass.SetsClass" "Proper_Support.Proper_Relations"
begin

locale TotalOrder =
  fixes le :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes le_refl: "le x x"
    and le_trans: "le x y \<Longrightarrow> le y z \<Longrightarrow> le x z"
    and le_antisym: "le x y \<Longrightarrow> le y x \<Longrightarrow> x = y"
    and le_total: "le x y \<or> le y x"

context TotalOrder
begin

sublocale standard: linorder le "\<lambda>x y. le x y \<and> x \<noteq> y"
  by unfold_locales
    (auto intro: le_refl le_trans le_antisym dest: le_antisym simp: le_total)

end

bundle maxmin_source_order
begin
  no_notation Orderings.less_eq (infix "\<le>" 50)
end

abbreviation (input) maxmin_singleton :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "maxmin_singleton a \<equiv> (\<lambda>x. a = x)"

bundle maxmin_predicate_syntax
begin
  notation maxmin_singleton ("[_]\<^sub>p")
  no_notation Set.member
    (\<open>(\<open>notation=\<open>infix \<in>\<close>\<close>_/ \<in> _)\<close> [51,51] 50)
  no_notation Set.union (infixl "\<union>" 65)
  syntax
    "_maxmin_pred_member" :: "logic \<Rightarrow> logic \<Rightarrow> logic"
      ("(_ \<in> /_)" [51,51] 50)
    "_maxmin_pred_union" :: "logic \<Rightarrow> logic \<Rightarrow> logic"
      ("(_ \<union> /_)" [65,66] 65)
    "_maxmin_pred_empty" :: "logic" ("\<emptyset>")
    "_maxmin_pred_equiv" :: "logic \<Rightarrow> logic \<Rightarrow> logic"
      ("(_ \<approx> /_)" [51,51] 50)
  translations
    "x \<in> P" => "P x"
    "P \<union> Q" => "CONST Sets.lift_union (\<or>) P Q"
    "\<emptyset>" => "\<lambda>_. CONST HOL.False"
    "P \<approx> Q" => "CONST Sets.lift_equiv (=) P Q"
end

context
  includes maxmin_source_order and proper_relation_syntax and maxmin_predicate_syntax
  fixes le :: "'t \<Rightarrow> 't \<Rightarrow> bool" (infix "\<le>" 50)
begin

abbreviation (input) maxmin_ge (infix "\<ge>" 50) where
  "maxmin_ge x y \<equiv> le y x"

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma le_total_cases: "le x y \<or> le y x"
  using TO.le_total[of x y] by (auto split: if_splits)

end

definition le_max :: "'t \<Rightarrow> 't \<Rightarrow> 't" where
  "le_max x y = ord.max le x y"

definition le_min :: "'t \<Rightarrow> 't \<Rightarrow> 't" where
  "le_min x y = ord.min le x y"

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma max_r: "le x y \<Longrightarrow> le_max x y = y"
  unfolding le_max_def by (rule TO.standard.max.absorb2)

lemma max_l: "le y x \<Longrightarrow> le_max x y = x"
  unfolding le_max_def by (rule TO.standard.max.absorb1)

lemma max_comm: "le_max x y = le_max y x"
  unfolding le_max_def by (rule TO.standard.max.commute)

lemma max_assoc: "le_max x (le_max y z) = le_max (le_max x y) z"
  unfolding le_max_def by (rule TO.standard.max.assoc[symmetric])

lemma min_r: "le x y \<Longrightarrow> le_min x y = x"
  unfolding le_min_def by (rule TO.standard.min.absorb1)

lemma min_l: "le y x \<Longrightarrow> le_min x y = y"
  unfolding le_min_def by (rule TO.standard.min.absorb2)

end

definition max_object_of_subset :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> bool" where
  "max_object_of_subset X f a \<longleftrightarrow> a \<in> X \<and> (\<forall>b. b \<in> X \<longrightarrow> ((f b) \<le> (f a)))"

definition max_value_of_subset :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 't \<Rightarrow> bool" where
  "max_value_of_subset X f n \<longleftrightarrow> (\<exists>a. max_object_of_subset X f a \<and> f a = n)"

definition max_value_of_subset_with_default ::
  "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 't \<Rightarrow> 't \<Rightarrow> bool" where
  "max_value_of_subset_with_default X f d n \<longleftrightarrow>
    (max_value_of_subset X f n \<and> (d \<le> n)) \<or>
    ((\<forall>a. X a \<longrightarrow> ((f a) \<le> d)) \<and> d = n)"

lemma max_object_sound:
  "max_object_of_subset P f a \<Longrightarrow> b \<in> P \<Longrightarrow> ((f b) \<le> (f a))"
  unfolding max_object_of_subset_def by blast

lemma max_object_legal: "max_object_of_subset P f a \<Longrightarrow> a \<in> P"
  unfolding max_object_of_subset_def by blast

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma max_default_ge_default:
  "max_value_of_subset_with_default P f d n \<Longrightarrow> (d \<le> n)"
  unfolding max_value_of_subset_with_default_def using TO.le_refl by blast

end

lemma max_object_of_subset_congr:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=))
    (max_object_of_subset :: ('a \<Rightarrow> bool) \<Rightarrow> _)"
  unfolding Proper_def respectful_def Sets.lift_equiv_def max_object_of_subset_def
  by auto

lemma max_value_of_subset_congr:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=))
    (max_value_of_subset :: ('a \<Rightarrow> bool) \<Rightarrow> _)"
  unfolding Proper_def respectful_def Sets.lift_equiv_def
    max_value_of_subset_def max_object_of_subset_def by auto

lemma max_value_of_subset_with_default_congr:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=))
    (max_value_of_subset_with_default :: ('a \<Rightarrow> bool) \<Rightarrow> _)"
  unfolding Proper_def respectful_def Sets.lift_equiv_def
    max_value_of_subset_with_default_def max_value_of_subset_def
    max_object_of_subset_def by auto

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma max_unique:
  "max_value_of_subset P f n \<Longrightarrow> max_value_of_subset P f m \<Longrightarrow> n = m"
  unfolding max_value_of_subset_def max_object_of_subset_def
  by (blast intro: TO.le_antisym)

lemma max_default_unique:
  "max_value_of_subset_with_default P f d n \<Longrightarrow>
   max_value_of_subset_with_default P f d m \<Longrightarrow> n = m"
  unfolding max_value_of_subset_with_default_def max_value_of_subset_def
    max_object_of_subset_def by (blast intro: TO.le_antisym)

lemma max_le:
  "max_value_of_subset P1 f1 n1 \<Longrightarrow> max_value_of_subset P2 f2 n2 \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow> (n1 \<le> n2)"
  unfolding max_value_of_subset_def max_object_of_subset_def
  by (blast intro: TO.le_trans)

lemma max_default_le:
  "max_value_of_subset_with_default P1 f1 d n1 \<Longrightarrow>
   max_value_of_subset_with_default P2 f2 d n2 \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow> (n1 \<le> n2)"
  unfolding max_value_of_subset_with_default_def max_value_of_subset_def
    max_object_of_subset_def by (blast intro: TO.le_trans TO.le_refl)

lemma max_eq:
  "max_value_of_subset P1 f1 n1 \<Longrightarrow> max_value_of_subset P2 f2 n2 \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow> n1 = n2"
  by (blast intro: TO.le_antisym max_le)

lemma max_default_eq:
  "max_value_of_subset_with_default P1 f1 d n1 \<Longrightarrow>
   max_value_of_subset_with_default P2 f2 d n2 \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow> n1 = n2"
  by (blast intro: TO.le_antisym max_default_le)

lemma max_eq_forward':
  "max_value_of_subset P1 f1 n \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   max_value_of_subset P2 f2 n"
  unfolding max_value_of_subset_def max_object_of_subset_def
  by (meson TO.le_trans TO.le_antisym)

lemma max_eq_forward:
  "max_value_of_subset P1 f1 n \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   max_value_of_subset P2 f2 n"
  by (rule max_eq_forward')

lemma max_default_eq_forward':
  "max_value_of_subset_with_default P1 f1 d n \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   max_value_of_subset_with_default P2 f2 d n"
  unfolding max_value_of_subset_with_default_def
  by (blast intro: max_eq_forward' TO.le_trans)

lemma max_default_eq_forward:
  "max_value_of_subset_with_default P1 f1 d n \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   max_value_of_subset_with_default P2 f2 d n"
  by (rule max_default_eq_forward')

end

lemma max_mono_incr_bind':
  "max_value_of_subset P f n \<Longrightarrow> (\<forall>n1 n2. (n1 \<le> n2) \<longrightarrow> ((g n1) \<le> (g n2))) \<Longrightarrow>
   max_value_of_subset P (\<lambda>a. g (f a)) (g n)"
  unfolding max_value_of_subset_def max_object_of_subset_def by blast

lemma max_mono_incr_bind:
  "max_value_of_subset P f n \<Longrightarrow> (\<forall>a. g a = h (f a)) \<Longrightarrow>
   (\<forall>n1 n2. (n1 \<le> n2) \<longrightarrow> ((h n1) \<le> (h n2))) \<Longrightarrow> m = h n \<Longrightarrow>
   max_value_of_subset P g m"
  unfolding max_value_of_subset_def max_object_of_subset_def by metis

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma max_object_union_left:
  "max_object_of_subset P f a \<Longrightarrow> (\<forall>b. Q b \<longrightarrow> ((f b) \<le> n)) \<Longrightarrow> (n \<le> (f a)) \<Longrightarrow>
   max_object_of_subset (P \<union> Q) f a"
  unfolding max_object_of_subset_def Sets.lift_union_def by (blast intro: TO.le_trans)

lemma max_object_union1:
  "max_object_of_subset P f a \<Longrightarrow> max_object_of_subset Q f b \<Longrightarrow> ((f b) \<le> (f a)) \<Longrightarrow>
   max_object_of_subset (P \<union> Q) f a"
  unfolding max_object_of_subset_def Sets.lift_union_def by (blast intro: TO.le_trans)

lemma max_object_union_right:
  "(\<forall>b. P b \<longrightarrow> ((f b) \<le> n)) \<Longrightarrow> max_object_of_subset Q f a \<Longrightarrow> (n \<le> (f a)) \<Longrightarrow>
   max_object_of_subset (P \<union> Q) f a"
  unfolding max_object_of_subset_def Sets.lift_union_def by (blast intro: TO.le_trans)

lemma max_object_union2:
  "max_object_of_subset P f a \<Longrightarrow> max_object_of_subset Q f b \<Longrightarrow> ((f a) \<le> (f b)) \<Longrightarrow>
   max_object_of_subset (P \<union> Q) f b"
  unfolding max_object_of_subset_def Sets.lift_union_def by (blast intro: TO.le_trans)

lemma max_object_union:
  "max_object_of_subset P f a \<Longrightarrow> max_object_of_subset Q f b \<Longrightarrow>
   max_object_of_subset (P \<union> Q) f a \<or>
   max_object_of_subset (P \<union> Q) f b"
  using le_total_cases[OF TO, of "f a" "f b"] by (blast intro: max_object_union1 max_object_union2)

lemma max_union':
  assumes N: "max_value_of_subset P f n" and M: "max_value_of_subset Q f m"
  shows "max_value_of_subset (P \<union> Q) f (le_max n m)"
proof -
  obtain a where a: "max_object_of_subset P f a" "f a = n"
    using N unfolding max_value_of_subset_def by blast
  obtain b where b: "max_object_of_subset Q f b" "f b = m"
    using M unfolding max_value_of_subset_def by blast
  show ?thesis
  proof (cases "le n m")
    case True
    have nm: "(n \<le> m)" using TO.le_total[of n m] True by simp
    have obj: "max_object_of_subset (P \<union> Q) f b"
      using max_object_union2[OF a(1) b(1)] nm a(2) b(2) by simp
    show ?thesis using obj b(2) unfolding max_value_of_subset_def le_max_def ord.max_def
      by (simp add: True; blast)
  next
    case False
    have mn: "(m \<le> n)" using TO.le_total[of n m] False by simp
    have obj: "max_object_of_subset (P \<union> Q) f a"
      using max_object_union1[OF a(1) b(1)] mn a(2) b(2) by simp
    show ?thesis using obj a(2) unfolding max_value_of_subset_def le_max_def ord.max_def
      by (simp add: False; blast)
  qed
qed

lemma max_union:
  "max_value_of_subset P f n \<Longrightarrow> max_value_of_subset Q f m \<Longrightarrow>
   (\<forall>a. (P a \<or> Q a) \<longleftrightarrow> R a) \<Longrightarrow> max_value_of_subset R f (le_max n m)"
  using max_union'[of P f n Q m]
  unfolding max_value_of_subset_def max_object_of_subset_def Sets.lift_union_def by blast

lemma max_default_union':
  assumes N: "max_value_of_subset_with_default P f d n"
    and M: "max_value_of_subset_with_default Q f d m"
  shows "max_value_of_subset_with_default (P \<union> Q) f d (le_max n m)"
proof -
  consider (AA) "max_value_of_subset P f n" "(d \<le> n)"
      "max_value_of_subset Q f m" "(d \<le> m)"
    | (AB) "max_value_of_subset P f n" "(d \<le> n)" "\<forall>a. Q a \<longrightarrow> ((f a) \<le> d)" "m = d"
    | (BA) "\<forall>a. P a \<longrightarrow> ((f a) \<le> d)" "n = d" "max_value_of_subset Q f m" "(d \<le> m)"
    | (BB) "\<forall>a. P a \<longrightarrow> ((f a) \<le> d)" "n = d" "\<forall>a. Q a \<longrightarrow> ((f a) \<le> d)" "m = d"
    using N M unfolding max_value_of_subset_with_default_def by blast
  then show ?thesis
  proof cases
    case AA
    have V: "max_value_of_subset (P \<union> Q) f (le_max n m)"
      by (rule max_union'[OF AA(1,3)])
    have B: "(d \<le> (le_max n m))" using AA(2,4) unfolding le_max_def ord.max_def by auto
    show ?thesis unfolding max_value_of_subset_with_default_def using V B by blast
  next
    case AB
    have V: "max_value_of_subset (P \<union> Q) f n"
      using AB(1,2,3) unfolding max_value_of_subset_def max_object_of_subset_def
        Sets.lift_union_def by (blast intro: TO.le_trans)
    have E: "le_max n m = n" using AB(2,4) by (simp add: max_l[OF TO])
    show ?thesis unfolding max_value_of_subset_with_default_def
      using V AB(2) E by auto
  next
    case BA
    have V: "max_value_of_subset (P \<union> Q) f m"
      using BA(1,3,4) unfolding max_value_of_subset_def max_object_of_subset_def
        Sets.lift_union_def by (blast intro: TO.le_trans)
    have E: "le_max n m = m" using BA(2,4) by (simp add: max_r[OF TO])
    show ?thesis unfolding max_value_of_subset_with_default_def
      using V BA(4) E by auto
  next
    case BB
    have E: "le_max n m = d" using BB(2,4) by (simp add: max_r[OF TO] TO.le_refl)
    show ?thesis unfolding max_value_of_subset_with_default_def Sets.lift_union_def
      using BB(1,3) E by blast
  qed
qed

lemma max_default_union:
  "max_value_of_subset_with_default P f d n \<Longrightarrow>
   max_value_of_subset_with_default Q f d m \<Longrightarrow>
   (\<forall>a. (P a \<or> Q a) \<longleftrightarrow> R a) \<Longrightarrow>
   max_value_of_subset_with_default R f d (le_max n m)"
proof -
  assume N: "max_value_of_subset_with_default P f d n"
    and M: "max_value_of_subset_with_default Q f d m"
    and EQ: "\<forall>a. (P a \<or> Q a) \<longleftrightarrow> R a"
  have predicates: "R = P \<union> Q"
    by (rule ext) (use EQ in \<open>simp add: Sets.lift_union_def\<close>)
  show "max_value_of_subset_with_default R f d (le_max n m)"
    unfolding predicates by (rule max_default_union'[OF N M])
qed

lemma max_object_1: "max_object_of_subset [a]\<^sub>p f a"
  unfolding max_object_of_subset_def using TO.le_refl by auto

end

lemma max_empty:
  "max_value_of_subset \<emptyset> f \<approx> \<emptyset>"
  unfolding Sets.lift_equiv_def max_value_of_subset_def max_object_of_subset_def by simp

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma max_1': "max_value_of_subset [a]\<^sub>p f (f a)"
  unfolding max_value_of_subset_def using max_object_1[OF TO, of a f] by blast

lemma max_1:
  "(\<forall>a0. P a0 \<longleftrightarrow> a = a0) \<Longrightarrow> max_value_of_subset P f (f a)"
  unfolding max_value_of_subset_def max_object_of_subset_def using TO.le_refl by auto

lemma max_singleton:
  "max_value_of_subset [a]\<^sub>p f \<approx> [f a]\<^sub>p"
  unfolding Sets.lift_equiv_def max_value_of_subset_def max_object_of_subset_def
  using TO.le_refl by auto

lemma max_default_1:
  "max_value_of_subset_with_default [a]\<^sub>p f d (le_max (f a) d)"
  using TO.le_total[of "f a" d] TO.le_refl
  unfolding max_value_of_subset_with_default_def max_value_of_subset_def
    max_object_of_subset_def le_max_def ord.max_def by (auto split: if_splits)

lemma max_union_1_right':
  "max_value_of_subset P f n \<Longrightarrow>
   max_value_of_subset (P \<union> [a]\<^sub>p) f (le_max n (f a))"
  by (rule max_union'[OF TO], assumption, rule max_1')

lemma max_union_1_right:
  "max_value_of_subset P f n \<Longrightarrow> m = f a \<Longrightarrow>
   (\<forall>b. Q b \<longleftrightarrow> P b \<or> a = b) \<Longrightarrow> max_value_of_subset Q f (le_max n (f a))"
  using max_union_1_right'[of P f n a]
  unfolding max_value_of_subset_def max_object_of_subset_def Sets.lift_union_def by blast

lemma max_default_union_1_right':
  "max_value_of_subset_with_default P f d n \<Longrightarrow>
   max_value_of_subset_with_default (P \<union> [a]\<^sub>p) f d (le_max n (f a))"
proof -
  assume H: "max_value_of_subset_with_default P f d n"
  have dn: "(d \<le> n)" by (rule max_default_ge_default[OF TO H])
  have eq: "le_max n (le_max (f a) d) = le_max n (f a)"
    using max_assoc[OF TO, of n "f a" d] max_comm[OF TO, of "f a" d]
      max_assoc[OF TO, of n d "f a"] max_l[OF TO dn] by metis
  show ?thesis using max_default_union'[OF TO H max_default_1[of a f d]]
    by (simp only: eq)
qed

lemma max_default_union_1_right:
  "max_value_of_subset_with_default P f d n \<Longrightarrow> m = f a \<Longrightarrow>
   (\<forall>b. Q b \<longleftrightarrow> P b \<or> a = b) \<Longrightarrow> max_value_of_subset_with_default Q f d (le_max n m)"
  using max_default_union_1_right'[of P f d n a]
  unfolding max_value_of_subset_with_default_def max_value_of_subset_def
    max_object_of_subset_def Sets.lift_union_def by blast

end

lemma max_default_default_inv:
  "max_value_of_subset_with_default P f d n \<Longrightarrow>
   (P \<approx> \<emptyset>) \<Longrightarrow> n = d"
  unfolding max_value_of_subset_with_default_def max_value_of_subset_def
    max_object_of_subset_def Sets.lift_equiv_def by blast

lemma max_default_default':
  "(P \<approx> \<emptyset>) \<Longrightarrow> max_value_of_subset_with_default P f d d"
  unfolding max_value_of_subset_with_default_def Sets.lift_equiv_def by blast

lemma max_default_default:
  "(\<forall>a. \<not> P a) \<Longrightarrow> max_value_of_subset_with_default P f d d"
  unfolding max_value_of_subset_with_default_def by blast

definition min_object_of_subset :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> bool" where
  "min_object_of_subset X f a \<longleftrightarrow> a \<in> X \<and> (\<forall>b. b \<in> X \<longrightarrow> ((f a) \<le> (f b)))"

definition min_value_of_subset :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 't \<Rightarrow> bool" where
  "min_value_of_subset X f n \<longleftrightarrow> (\<exists>a. min_object_of_subset X f a \<and> f a = n)"

definition min_value_of_subset_with_default ::
  "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 't \<Rightarrow> 't \<Rightarrow> bool" where
  "min_value_of_subset_with_default X f d n \<longleftrightarrow>
    (min_value_of_subset X f n \<and> (n \<le> d)) \<or>
    ((\<forall>a. X a \<longrightarrow> (d \<le> (f a))) \<and> n = d)"

lemma min_object_sound:
  "min_object_of_subset P f a \<Longrightarrow> b \<in> P \<Longrightarrow> ((f a) \<le> (f b))"
  unfolding min_object_of_subset_def by blast

lemma min_object_legal: "min_object_of_subset P f a \<Longrightarrow> a \<in> P"
  unfolding min_object_of_subset_def by blast

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma min_default_le_default:
  "min_value_of_subset_with_default P f d n \<Longrightarrow> (n \<le> d)"
  unfolding min_value_of_subset_with_default_def using TO.le_refl by blast

end

lemma min_object_of_subset_congr:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=))
    (min_object_of_subset :: ('a \<Rightarrow> bool) \<Rightarrow> _)"
  unfolding Proper_def respectful_def Sets.lift_equiv_def min_object_of_subset_def
  by auto

lemma min_value_of_subset_congr:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=))
    (min_value_of_subset :: ('a \<Rightarrow> bool) \<Rightarrow> _)"
  unfolding Proper_def respectful_def Sets.lift_equiv_def
    min_value_of_subset_def min_object_of_subset_def by auto

lemma min_value_of_subset_with_default_congr:
  "Proper (Sets.lift_equiv (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=))
    (min_value_of_subset_with_default :: ('a \<Rightarrow> bool) \<Rightarrow> _)"
  unfolding Proper_def respectful_def Sets.lift_equiv_def
    min_value_of_subset_with_default_def min_value_of_subset_def
    min_object_of_subset_def by auto

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma min_unique:
  "min_value_of_subset P f n \<Longrightarrow> min_value_of_subset P f m \<Longrightarrow> n = m"
  unfolding min_value_of_subset_def min_object_of_subset_def
  by (blast intro: TO.le_antisym)

lemma min_default_unique:
  "min_value_of_subset_with_default P f d n \<Longrightarrow>
   min_value_of_subset_with_default P f d m \<Longrightarrow> n = m"
  unfolding min_value_of_subset_with_default_def min_value_of_subset_def
    min_object_of_subset_def by (blast intro: TO.le_antisym)

lemma min_le:
  "min_value_of_subset P1 f1 n1 \<Longrightarrow> min_value_of_subset P2 f2 n2 \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow> (n2 \<le> n1)"
  unfolding min_value_of_subset_def min_object_of_subset_def
  by (blast intro: TO.le_trans)

lemma min_default_le:
  "min_value_of_subset_with_default P1 f1 d n1 \<Longrightarrow>
   min_value_of_subset_with_default P2 f2 d n2 \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow> (n2 \<le> n1)"
  unfolding min_value_of_subset_with_default_def min_value_of_subset_def
    min_object_of_subset_def by (blast intro: TO.le_trans TO.le_refl)

lemma min_eq:
  "min_value_of_subset P1 f1 n1 \<Longrightarrow> min_value_of_subset P2 f2 n2 \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow> n1 = n2"
  by (blast intro: TO.le_antisym min_le)

lemma min_default_eq:
  "min_value_of_subset_with_default P1 f1 d n1 \<Longrightarrow>
   min_value_of_subset_with_default P2 f2 d n2 \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow> n1 = n2"
  by (blast intro: TO.le_antisym min_default_le)

lemma min_eq_forward':
  "min_value_of_subset P1 f1 n \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   min_value_of_subset P2 f2 n"
  unfolding min_value_of_subset_def min_object_of_subset_def
  by (meson TO.le_trans TO.le_antisym)

lemma min_eq_forward:
  "min_value_of_subset P1 f1 n \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   min_value_of_subset P2 f2 n"
  by (rule min_eq_forward')

lemma min_default_eq_forward':
  "min_value_of_subset_with_default P1 f1 d n \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   min_value_of_subset_with_default P2 f2 d n"
proof -
  assume source: "min_value_of_subset_with_default P1 f1 d n"
    and forward: "\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f2 a2) \<le> (f1 a1)))"
    and backward: "\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f1 a1) \<le> (f2 a2)))"
  have ordinary: "min_value_of_subset P1 f1 n \<Longrightarrow> min_value_of_subset P2 f2 n"
    by (rule min_eq_forward'[OF _ forward backward])
  have bounds: "(\<forall>a. P1 a \<longrightarrow> (d \<le> (f1 a))) \<Longrightarrow>
      (\<forall>b. P2 b \<longrightarrow> (d \<le> (f2 b)))"
  proof (intro allI impI)
    fix b
    assume lower: "\<forall>a. P1 a \<longrightarrow> (d \<le> (f1 a))" and pb: "P2 b"
    obtain a where pa: "P1 a" and ab: "((f1 a) \<le> (f2 b))"
      using backward pb by blast
    have "(d \<le> (f1 a))" using lower pa by blast
    then show "(d \<le> (f2 b))" by (rule TO.le_trans[OF _ ab])
  qed
  show ?thesis using source ordinary bounds
    unfolding min_value_of_subset_with_default_def by blast
qed

lemma min_default_eq_forward:
  "min_value_of_subset_with_default P1 f1 d n \<Longrightarrow>
   (\<forall>a1. P1 a1 \<longrightarrow> (\<exists>a2. P2 a2 \<and> ((f2 a2) \<le> (f1 a1)))) \<Longrightarrow>
   (\<forall>a2. P2 a2 \<longrightarrow> (\<exists>a1. P1 a1 \<and> ((f1 a1) \<le> (f2 a2)))) \<Longrightarrow>
   min_value_of_subset_with_default P2 f2 d n"
  by (rule min_default_eq_forward')

end

lemma min_mono_incr_bind':
  "min_value_of_subset P f n \<Longrightarrow> (\<forall>n1 n2. (n1 \<le> n2) \<longrightarrow> ((g n1) \<le> (g n2))) \<Longrightarrow>
   min_value_of_subset P (\<lambda>a. g (f a)) (g n)"
  unfolding min_value_of_subset_def min_object_of_subset_def by blast

lemma min_mono_incr_bind:
  "min_value_of_subset P f n \<Longrightarrow> (\<forall>a. g a = h (f a)) \<Longrightarrow>
   (\<forall>n1 n2. (n1 \<le> n2) \<longrightarrow> ((h n1) \<le> (h n2))) \<Longrightarrow> m = h n \<Longrightarrow>
   min_value_of_subset P g m"
  unfolding min_value_of_subset_def min_object_of_subset_def by metis

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma min_object_union_left:
  "min_object_of_subset P f a \<Longrightarrow> (\<forall>b. Q b \<longrightarrow> (n \<le> (f b))) \<Longrightarrow> ((f a) \<le> n) \<Longrightarrow>
   min_object_of_subset (P \<union> Q) f a"
  unfolding min_object_of_subset_def Sets.lift_union_def by (blast intro: TO.le_trans)

lemma min_object_union1:
  "min_object_of_subset P f a \<Longrightarrow> min_object_of_subset Q f b \<Longrightarrow> ((f a) \<le> (f b)) \<Longrightarrow>
   min_object_of_subset (P \<union> Q) f a"
  unfolding min_object_of_subset_def Sets.lift_union_def by (blast intro: TO.le_trans)

lemma min_object_union_right:
  "(\<forall>b. P b \<longrightarrow> (n \<le> (f b))) \<Longrightarrow> min_object_of_subset Q f a \<Longrightarrow> ((f a) \<le> n) \<Longrightarrow>
   min_object_of_subset (P \<union> Q) f a"
  unfolding min_object_of_subset_def Sets.lift_union_def by (blast intro: TO.le_trans)

lemma min_object_union2:
  "min_object_of_subset P f a \<Longrightarrow> min_object_of_subset Q f b \<Longrightarrow> ((f b) \<le> (f a)) \<Longrightarrow>
   min_object_of_subset (P \<union> Q) f b"
  unfolding min_object_of_subset_def Sets.lift_union_def by (blast intro: TO.le_trans)

lemma min_object_union:
  "min_object_of_subset P f a \<Longrightarrow> min_object_of_subset Q f b \<Longrightarrow>
   min_object_of_subset (P \<union> Q) f a \<or>
   min_object_of_subset (P \<union> Q) f b"
  using le_total_cases[OF TO, of "f a" "f b"] by (blast intro: min_object_union1 min_object_union2)

lemma min_union':
  assumes N: "min_value_of_subset P f n" and M: "min_value_of_subset Q f m"
  shows "min_value_of_subset (P \<union> Q) f (le_min n m)"
proof -
  obtain a where a: "min_object_of_subset P f a" "f a = n"
    using N unfolding min_value_of_subset_def by blast
  obtain b where b: "min_object_of_subset Q f b" "f b = m"
    using M unfolding min_value_of_subset_def by blast
  show ?thesis
  proof (cases "le n m")
    case True
    have nm: "(n \<le> m)" using TO.le_total[of n m] True by simp
    have obj: "min_object_of_subset (P \<union> Q) f a"
      using min_object_union1[OF a(1) b(1)] nm a(2) b(2) by simp
    show ?thesis using obj a(2) unfolding min_value_of_subset_def le_min_def ord.min_def
      by (simp add: True; blast)
  next
    case False
    have mn: "(m \<le> n)" using TO.le_total[of n m] False by simp
    have obj: "min_object_of_subset (P \<union> Q) f b"
      using min_object_union2[OF a(1) b(1)] mn a(2) b(2) by simp
    show ?thesis using obj b(2) unfolding min_value_of_subset_def le_min_def ord.min_def
      by (simp add: False; blast)
  qed
qed

lemma min_union:
  "min_value_of_subset P f n \<Longrightarrow> min_value_of_subset Q f m \<Longrightarrow>
   (\<forall>a. (P a \<or> Q a) \<longleftrightarrow> R a) \<Longrightarrow> min_value_of_subset R f (le_min n m)"
  using min_union'[of P f n Q m]
  unfolding min_value_of_subset_def min_object_of_subset_def Sets.lift_union_def by blast

lemma min_default_union':
  assumes N: "min_value_of_subset_with_default P f d n"
    and M: "min_value_of_subset_with_default Q f d m"
  shows "min_value_of_subset_with_default (P \<union> Q) f d (le_min n m)"
proof -
  consider (AA) "min_value_of_subset P f n" "(n \<le> d)"
      "min_value_of_subset Q f m" "(m \<le> d)"
    | (AB) "min_value_of_subset P f n" "(n \<le> d)" "\<forall>a. Q a \<longrightarrow> (d \<le> (f a))" "m = d"
    | (BA) "\<forall>a. P a \<longrightarrow> (d \<le> (f a))" "n = d" "min_value_of_subset Q f m" "(m \<le> d)"
    | (BB) "\<forall>a. P a \<longrightarrow> (d \<le> (f a))" "n = d" "\<forall>a. Q a \<longrightarrow> (d \<le> (f a))" "m = d"
    using N M unfolding min_value_of_subset_with_default_def by blast
  then show ?thesis
  proof cases
    case AA
    have V: "min_value_of_subset (P \<union> Q) f (le_min n m)"
      by (rule min_union'[OF AA(1,3)])
    have B: "((le_min n m) \<le> d)" using AA(2,4) unfolding le_min_def ord.min_def by auto
    show ?thesis unfolding min_value_of_subset_with_default_def using V B by blast
  next
    case AB
    have V: "min_value_of_subset (P \<union> Q) f n"
      using AB(1,2,3) unfolding min_value_of_subset_def min_object_of_subset_def
        Sets.lift_union_def by (blast intro: TO.le_trans)
    have E: "le_min n m = n" using AB(2,4) by (simp add: min_r[OF TO])
    show ?thesis unfolding min_value_of_subset_with_default_def
      using V AB(2) E by auto
  next
    case BA
    have V: "min_value_of_subset (P \<union> Q) f m"
      using BA(1,3,4) unfolding min_value_of_subset_def min_object_of_subset_def
        Sets.lift_union_def by (blast intro: TO.le_trans)
    have E: "le_min n m = m" using BA(2,4) by (simp add: min_l[OF TO])
    show ?thesis unfolding min_value_of_subset_with_default_def
      using V BA(4) E by auto
  next
    case BB
    have E: "le_min n m = d" using BB(2,4) by (simp add: min_l[OF TO] TO.le_refl)
    show ?thesis unfolding min_value_of_subset_with_default_def Sets.lift_union_def
      using BB(1,3) E by blast
  qed
qed

lemma min_default_union:
  "min_value_of_subset_with_default P f d n \<Longrightarrow>
   min_value_of_subset_with_default Q f d m \<Longrightarrow>
   (\<forall>a. (P a \<or> Q a) \<longleftrightarrow> R a) \<Longrightarrow>
   min_value_of_subset_with_default R f d (le_min n m)"
proof -
  assume N: "min_value_of_subset_with_default P f d n"
    and M: "min_value_of_subset_with_default Q f d m"
    and EQ: "\<forall>a. (P a \<or> Q a) \<longleftrightarrow> R a"
  have predicates: "R = P \<union> Q"
    by (rule ext) (use EQ in \<open>simp add: Sets.lift_union_def\<close>)
  show "min_value_of_subset_with_default R f d (le_min n m)"
    unfolding predicates by (rule min_default_union'[OF N M])
qed

lemma min_object_1: "min_object_of_subset [a]\<^sub>p f a"
  unfolding min_object_of_subset_def using TO.le_refl by auto

end

lemma min_empty:
  "min_value_of_subset \<emptyset> f \<approx> \<emptyset>"
  unfolding Sets.lift_equiv_def min_value_of_subset_def min_object_of_subset_def by simp

context
  assumes TO: "TotalOrder le"
begin

interpretation TO: TotalOrder le by fact

lemma min_1': "min_value_of_subset [a]\<^sub>p f (f a)"
  unfolding min_value_of_subset_def using min_object_1[OF TO, of a f] by blast

lemma min_1:
  "(\<forall>a0. P a0 \<longleftrightarrow> a = a0) \<Longrightarrow> min_value_of_subset P f (f a)"
  unfolding min_value_of_subset_def min_object_of_subset_def using TO.le_refl by auto

lemma min_singleton:
  "min_value_of_subset [a]\<^sub>p f \<approx> [f a]\<^sub>p"
  unfolding Sets.lift_equiv_def min_value_of_subset_def min_object_of_subset_def
  using TO.le_refl by auto

lemma min_default_1:
  "min_value_of_subset_with_default [a]\<^sub>p f d (le_min (f a) d)"
  using TO.le_total[of "f a" d] TO.le_refl
  unfolding min_value_of_subset_with_default_def min_value_of_subset_def
    min_object_of_subset_def le_min_def ord.min_def by (auto split: if_splits)

lemma min_union_1_right':
  "min_value_of_subset P f n \<Longrightarrow>
   min_value_of_subset (P \<union> [a]\<^sub>p) f (le_min n (f a))"
  by (rule min_union'[OF TO], assumption, rule min_1')

lemma min_union_1_right:
  "min_value_of_subset P f n \<Longrightarrow> m = f a \<Longrightarrow>
   (\<forall>b. Q b \<longleftrightarrow> P b \<or> a = b) \<Longrightarrow> min_value_of_subset Q f (le_min n (f a))"
  using min_union_1_right'[of P f n a]
  unfolding min_value_of_subset_def min_object_of_subset_def Sets.lift_union_def by blast

lemma min_default_union_1_right':
  assumes H: "min_value_of_subset_with_default P f d n"
  shows "min_value_of_subset_with_default (P \<union> [a]\<^sub>p) f d (le_min n (f a))"
proof -
  have nd: "(n \<le> d)" by (rule min_default_le_default[OF TO H])
  have E: "le_min n (le_min (f a) d) = le_min n (f a)"
  proof (cases "((f a) \<le> d)")
    case True
    then show ?thesis by (simp only: min_r[OF TO])
  next
    case False
    have da: "(d \<le> (f a))" using le_total_cases[OF TO, of "f a" d] False by blast
    have na: "(n \<le> (f a))" by (rule TO.le_trans[OF nd da])
    show ?thesis by (simp only: min_l[OF TO da] min_r[OF TO nd] min_r[OF TO na])
  qed
  show ?thesis using min_default_union'[OF TO H min_default_1[of a f d]]
    by (simp only: E)
qed

lemma min_default_union_1_right:
  "min_value_of_subset_with_default P f d n \<Longrightarrow> m = f a \<Longrightarrow>
   (\<forall>b. Q b \<longleftrightarrow> P b \<or> a = b) \<Longrightarrow> min_value_of_subset_with_default Q f d (le_min n m)"
  using min_default_union_1_right'[of P f d n a]
  unfolding min_value_of_subset_with_default_def min_value_of_subset_def
    min_object_of_subset_def Sets.lift_union_def by blast

end

lemma min_default_default_inv:
  "min_value_of_subset_with_default P f d n \<Longrightarrow>
   (P \<approx> \<emptyset>) \<Longrightarrow> n = d"
  unfolding min_value_of_subset_with_default_def min_value_of_subset_def
    min_object_of_subset_def Sets.lift_equiv_def by blast

lemma min_default_default':
  "(P \<approx> \<emptyset>) \<Longrightarrow> min_value_of_subset_with_default P f d d"
  unfolding min_value_of_subset_with_default_def Sets.lift_equiv_def by blast

lemma min_default_default:
  "(\<forall>a. \<not> P a) \<Longrightarrow> min_value_of_subset_with_default P f d d"
  unfolding min_value_of_subset_with_default_def by blast

lemma max_mono_decr_bind':
  "max_value_of_subset P f n \<Longrightarrow> (\<forall>n1 n2. (n1 \<le> n2) \<longrightarrow> ((g n2) \<le> (g n1))) \<Longrightarrow>
   min_value_of_subset P (\<lambda>a. g (f a)) (g n)"
  unfolding max_value_of_subset_def min_value_of_subset_def
    max_object_of_subset_def min_object_of_subset_def by blast

lemma max_mono_decr_bind:
  "max_value_of_subset P f n \<Longrightarrow> (\<forall>a. g a = h (f a)) \<Longrightarrow>
   (\<forall>n1 n2. (n1 \<le> n2) \<longrightarrow> ((h n2) \<le> (h n1))) \<Longrightarrow> m = h n \<Longrightarrow>
   min_value_of_subset P g m"
  unfolding max_value_of_subset_def min_value_of_subset_def
    max_object_of_subset_def min_object_of_subset_def by metis

lemma min_mono_decr_bind':
  "min_value_of_subset P f n \<Longrightarrow> (\<forall>n1 n2. (n1 \<le> n2) \<longrightarrow> ((g n2) \<le> (g n1))) \<Longrightarrow>
   max_value_of_subset P (\<lambda>a. g (f a)) (g n)"
  unfolding max_value_of_subset_def min_value_of_subset_def
    max_object_of_subset_def min_object_of_subset_def by blast

lemma min_mono_decr_bind:
  "min_value_of_subset P f n \<Longrightarrow> (\<forall>a. g a = h (f a)) \<Longrightarrow>
   (\<forall>n1 n2. (n1 \<le> n2) \<longrightarrow> ((h n2) \<le> (h n1))) \<Longrightarrow> m = h n \<Longrightarrow>
   max_value_of_subset P g m"
  unfolding max_value_of_subset_def min_value_of_subset_def
    max_object_of_subset_def min_object_of_subset_def by metis

lemma min_exists_union_l:
  "(\<exists>a. P a \<and> f a = n) \<Longrightarrow>
   min_value_of_subset (P \<union> Q) f m \<Longrightarrow> (n \<ge> m)"
  unfolding min_value_of_subset_def min_object_of_subset_def Sets.lift_union_def by blast

lemma min_exists_union_r:
  "(\<exists>a. Q a \<and> f a = n) \<Longrightarrow>
   min_value_of_subset (P \<union> Q) f m \<Longrightarrow> (n \<ge> m)"
  unfolding min_value_of_subset_def min_object_of_subset_def Sets.lift_union_def by blast

end

named_theorems maxmin_proper "MaxMinLib source Proper contracts"

declare MaxMin.max_object_of_subset_congr [maxmin_proper]
  MaxMin.max_value_of_subset_congr [maxmin_proper]
  MaxMin.max_value_of_subset_with_default_congr [maxmin_proper]
  MaxMin.min_object_of_subset_congr [maxmin_proper]
  MaxMin.min_value_of_subset_congr [maxmin_proper]
  MaxMin.min_value_of_subset_with_default_congr [maxmin_proper]

bundle maxmin_syntax
begin

syntax
  "_maxmin_le" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("(_ \<le>[_] /_)" [51,0,51] 50)
  "_maxmin_ge" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("(_ \<ge>[_] /_)" [51,0,51] 50)
  "_maxmin_max" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic"
    ("(_ is-the-max-of[_] _ /in-which _ /satisfies _)" [0,0,0,0,0] 10)
  "_maxmin_max_default" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic"
    ("(_ is-the-max-of[_] _ /in-which _ /satisfies _ /with-default _)" [0,0,0,0,0,0] 10)
  "_maxmin_min" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic"
    ("(_ is-the-min-of[_] _ /in-which _ /satisfies _)" [0,0,0,0,0] 10)
  "_maxmin_min_default" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic"
    ("(_ is-the-min-of[_] _ /in-which _ /satisfies _ /with-default _)" [0,0,0,0,0,0] 10)
  "_maxmin_max_predicate" :: "logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic"
    ("(the-max-of[_] _ /in-which _ /satisfies _)" [0,0,0,0] 10)
  "_maxmin_min_predicate" :: "logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic"
    ("(the-min-of[_] _ /in-which _ /satisfies _)" [0,0,0,0] 10)
  "_maxmin_max_pattern" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic"
    ("(_ is-the-max-of[_] _ /in-which '' _ /satisfies _)" [0,0,0,0,0] 10)
  "_maxmin_max_default_pattern" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic"
    ("(_ is-the-max-of[_] _ /in-which '' _ /satisfies _ /with-default _)" [0,0,0,0,0,0] 10)
  "_maxmin_min_pattern" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic"
    ("(_ is-the-min-of[_] _ /in-which '' _ /satisfies _)" [0,0,0,0,0] 10)
  "_maxmin_min_default_pattern" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic"
    ("(_ is-the-min-of[_] _ /in-which '' _ /satisfies _ /with-default _)" [0,0,0,0,0,0] 10)
  "_maxmin_max_predicate_pattern" :: "logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic"
    ("(the-max-of[_] _ /in-which '' _ /satisfies _)" [0,0,0,0] 10)
  "_maxmin_min_predicate_pattern" :: "logic \<Rightarrow> logic \<Rightarrow> pttrn \<Rightarrow> logic \<Rightarrow> logic"
    ("(the-min-of[_] _ /in-which '' _ /satisfies _)" [0,0,0,0] 10)

translations
  "x \<le>[R] y" => "R x y"
  "x \<ge>[R] y" => "R y x"
  "n is-the-max-of[R] e in-which x satisfies P" =>
    "CONST MaxMin.max_value_of_subset R (\<lambda>x. P) (\<lambda>x. e) n"
  "n is-the-max-of[R] e in-which x satisfies P with-default d" =>
    "CONST MaxMin.max_value_of_subset_with_default R (\<lambda>x. P) (\<lambda>x. e) d n"
  "n is-the-min-of[R] e in-which x satisfies P" =>
    "CONST MaxMin.min_value_of_subset R (\<lambda>x. P) (\<lambda>x. e) n"
  "n is-the-min-of[R] e in-which x satisfies P with-default d" =>
    "CONST MaxMin.min_value_of_subset_with_default R (\<lambda>x. P) (\<lambda>x. e) d n"
  "the-max-of[R] e in-which x satisfies P" =>
    "CONST MaxMin.max_value_of_subset R (\<lambda>x. P) (\<lambda>x. e)"
  "the-min-of[R] e in-which x satisfies P" =>
    "CONST MaxMin.min_value_of_subset R (\<lambda>x. P) (\<lambda>x. e)"
  "n is-the-max-of[R] e in-which ' x satisfies P" =>
    "CONST MaxMin.max_value_of_subset R (\<lambda>x. P) (\<lambda>x. e) n"
  "n is-the-max-of[R] e in-which ' x satisfies P with-default d" =>
    "CONST MaxMin.max_value_of_subset_with_default R (\<lambda>x. P) (\<lambda>x. e) d n"
  "n is-the-min-of[R] e in-which ' x satisfies P" =>
    "CONST MaxMin.min_value_of_subset R (\<lambda>x. P) (\<lambda>x. e) n"
  "n is-the-min-of[R] e in-which ' x satisfies P with-default d" =>
    "CONST MaxMin.min_value_of_subset_with_default R (\<lambda>x. P) (\<lambda>x. e) d n"
  "the-max-of[R] e in-which ' x satisfies P" =>
    "CONST MaxMin.max_value_of_subset R (\<lambda>x. P) (\<lambda>x. e)"
  "the-min-of[R] e in-which ' x satisfies P" =>
    "CONST MaxMin.min_value_of_subset R (\<lambda>x. P) (\<lambda>x. e)"

end

end
