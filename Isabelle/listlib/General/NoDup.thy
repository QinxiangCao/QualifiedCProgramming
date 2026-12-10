theory NoDup
  imports "HOL-Library.Multiset"
begin

lemma Nodup_exists_repetition:
  "\<not> distinct xs \<Longrightarrow> \<exists>x p q r. xs = p @ x # q @ x # r"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  then consider "a \<in> set xs" | "\<not> distinct xs" by auto
  then show ?case
  proof cases
    case 1
    then obtain p q where E: "xs = p @ a # q" by (meson split_list)
    show ?thesis
      by (rule exI[where x=a], rule exI[where x="[]"], rule exI[where x=p], rule exI[where x=q])
        (simp add: E)
  next
    case 2
    then obtain x p q r where E: "xs = p @ x # q @ x # r" using Cons.IH by blast
    show ?thesis
      by (rule exI[where x=x], rule exI[where x="a # p"], rule exI[where x=q], rule exI[where x=r])
        (simp add: E)
  qed
qed

lemma Nodup_split_constructors:
  "distinct (p @ e # q) \<Longrightarrow> e \<notin> set p \<and> e \<notin> set q"
  by auto

lemma Nodup_app_comm:
  "distinct (xs @ ys) \<Longrightarrow> distinct (ys @ xs)"
  by (auto simp: distinct_append)

lemma Nodup_all_sublists:
  assumes "distinct xs"
  shows "\<exists>xss. (\<forall>x \<in> set xss. distinct x \<and> set x \<subseteq> set xs) \<and>
    (\<forall>y. distinct y \<longrightarrow> set y \<subseteq> set xs \<longrightarrow>
      (\<exists>x \<in> set xss. mset x = mset y))"
proof (rule exI[where x="subseqs xs"], rule conjI)
  show "\<forall>x \<in> set (subseqs xs). distinct x \<and> set x \<subseteq> set xs"
  proof (intro ballI)
    fix x assume X: "x \<in> set (subseqs xs)"
    have "distinct x" by (rule subseqs_distinctD[OF X assms])
    moreover have "set x \<subseteq> set xs" using X subseqs_powset[of xs] by blast
    ultimately show "distinct x \<and> set x \<subseteq> set xs" by blast
  qed
  show "\<forall>y. distinct y \<longrightarrow> set y \<subseteq> set xs \<longrightarrow>
    (\<exists>x \<in> set (subseqs xs). mset x = mset y)"
  proof (intro allI impI)
    fix y assume d: "distinct y" and sub: "set y \<subseteq> set xs"
    obtain x where x: "x \<in> set (subseqs xs)" "set x = set y"
      using subset_subseqs[OF sub] by blast
    have "mset x = mset y"
      using subseqs_distinctD[OF x(1) assms] d x(2)
      by (simp add: set_eq_iff_mset_eq_distinct)
    then show "\<exists>x \<in> set (subseqs xs). mset x = mset y" using x by blast
  qed
qed

end
