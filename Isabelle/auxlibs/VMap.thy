theory VMap
  imports "Proper_Support.Proper_Relations" "./Idents" "./Feq" "HOL-Eisbach.Eisbach"
begin

unbundle proper_relation_syntax


definition vmap_update :: "(var \<Rightarrow> 'a) \<Rightarrow> var \<Rightarrow> 'a \<Rightarrow> var \<Rightarrow> 'a" where
  "vmap_update f x v = f(x := v)"

fun vmap_update_list ::
  "(var \<Rightarrow> 'a) \<Rightarrow> var list \<Rightarrow> 'a list \<Rightarrow> var \<Rightarrow> 'a" where
  "vmap_update_list f (x # xs) (v # vs) =
     vmap_update (vmap_update_list f xs vs) x v"
| "vmap_update_list f [] vs = f"
| "vmap_update_list f xs [] = f"

method inv uses H = (insert H; simp_all)

lemma vmap_update_congr0:
  "Proper (f_eq \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r f_eq))) vmap_update"
  by (auto simp: Proper_def respectful_def f_eq_def f_eq_dep_def vmap_update_def)

lemma vmap_update_list_congr0:
  "Proper (f_eq \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r f_eq))) vmap_update_list"
proof -
  have pointwise: "f_eq (vmap_update_list f xs vs) (vmap_update_list g xs vs)"
    if same: "f_eq f g" for f g xs vs
  using same
proof (induction xs arbitrary: vs)
  case Nil
  then show ?case by (cases vs; simp add: f_eq_def f_eq_dep_def)
next
  case (Cons x xs)
  then show ?case
    by (cases vs; auto simp: f_eq_def f_eq_dep_def vmap_update_def)
qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma vmap_update_eq [simp]: "vmap_update J x n x = n"
  by (simp add: vmap_update_def)

lemma vmap_update_neq:
  "x \<noteq> y \<Longrightarrow> vmap_update J x n y = J y"
  by (simp add: vmap_update_def)

lemma vmap_update_same:
  "f_eq (vmap_update (vmap_update J x n1) x n2) (vmap_update J x n2)"
  by (auto simp: f_eq_def f_eq_dep_def vmap_update_def)

lemma vmap_update_perm:
  assumes "x \<noteq> y"
  shows "f_eq (vmap_update (vmap_update J x n1) y n2)
    (vmap_update (vmap_update J y n2) x n1)"
  using assms by (auto simp: f_eq_def f_eq_dep_def vmap_update_def)

lemma vmap_update_perm_list:
  assumes "x \<notin> set ys"
  shows "f_eq (vmap_update_list (vmap_update J x n) ys ns)
    (vmap_update (vmap_update_list J ys ns) x n)"
  using assms
proof (induction ys arbitrary: ns)
  case Nil
  then show ?case by (simp add: f_eq_def f_eq_dep_def)
next
  case (Cons y ys)
  then show ?case
    by (cases ns; auto simp: f_eq_def f_eq_dep_def vmap_update_def)
qed

lemma vmap_update_congr:
  assumes "\<And>y. P y \<Longrightarrow> J y = J' y" "P y"
  shows "vmap_update J x n y = vmap_update J' x n y"
  using assms by (auto simp: vmap_update_def)

lemma vmap_update_list_congr:
  assumes "\<And>y. P y \<Longrightarrow> J y = J' y" "P y"
  shows "vmap_update_list J xs ns y = vmap_update_list J' xs ns y"
  using assms
proof (induction xs arbitrary: ns y)
  case Nil
  then show ?case by (cases ns; simp)
next
  case (Cons x xs)
  then show ?case by (cases ns; auto simp: vmap_update_def)
qed

lemma vmap_update_list_notin:
  assumes "x \<notin> set xs"
  shows "vmap_update_list J xs ns x = J x"
  using assms
proof (induction xs arbitrary: ns)
  case Nil
  then show ?case by (cases ns; simp)
next
  case (Cons y ys)
  then show ?case by (cases ns; auto simp: vmap_update_def)
qed

lemma vmap_update_list_same:
  "vmap_update_list J xs (map J xs) x = J x"
  by (induction xs; auto simp: vmap_update_def)

lemma vmap_update_list_app:
  assumes "length xs = length ns1"
  shows "vmap_update_list J (xs @ ys) (ns1 @ ns2) x =
    vmap_update_list (vmap_update_list J ys ns2) xs ns1 x"
  using assms
proof (induction xs arbitrary: ns1)
  case Nil
  then show ?case by (cases ns1; simp)
next
  case (Cons y ys')
  then show ?case
  proof (cases ns1)
    case Nil
    with Cons.prems show ?thesis by simp
  next
    case (Cons a list)
    from Cons.prems Cons have len: "length ys' = length list" by simp
    show ?thesis
      unfolding Cons
      by (simp add: vmap_update_def Cons.IH[OF len])
  qed
qed

lemma vmap_update_list_app_skip1:
  assumes "length xs = length ns1" "x \<notin> set xs"
  shows "vmap_update_list J (xs @ ys) (ns1 @ ns2) x =
    vmap_update_list J ys ns2 x"
  using assms vmap_update_list_app vmap_update_list_notin by metis

lemma vmap_update_list_in_aux:
  assumes "x \<in> set xs" "length xs = length ns"
  shows "vmap_update_list J1 xs ns x = vmap_update_list J2 xs ns x"
  using assms
proof (induction xs arbitrary: ns)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  then show ?case by (cases ns; auto simp: vmap_update_def)
qed

lemma vmap_update_list_app_skip2:
  assumes "length xs = length ns1" "x \<notin> set ys"
  shows "vmap_update_list J (xs @ ys) (ns1 @ ns2) x =
    vmap_update_list J xs ns1 x"
proof (cases "x \<in> set xs")
  case True
  with assms show ?thesis
    using vmap_update_list_app vmap_update_list_in_aux by metis
next
  case False
  with assms show ?thesis
    using vmap_update_list_app vmap_update_list_notin by metis
qed

lemma vmap_update_list_in:
  assumes "x \<in> set xs" "length xs = length ns"
  shows "vmap_update_list J1 xs ns x = vmap_update_list J2 xs ns x"
  by (rule vmap_update_list_in_aux[OF assms])

lemma vmap_update_update_list_in:
  assumes "x \<in> set xs" "length xs = length ns"
  shows "f_eq (vmap_update_list (vmap_update J x n) xs ns)
    (vmap_update_list J xs ns)"
  unfolding f_eq_def f_eq_dep_def
proof
  fix y
  show "vmap_update_list (vmap_update J x n) xs ns y =
    vmap_update_list J xs ns y"
  proof (cases "y \<in> set xs")
    case True
    from True assms(2) show ?thesis
      by (rule vmap_update_list_in)
  next
    case False
    have "x \<noteq> y" using assms(1) False by blast
    then show ?thesis
      using False by (simp add: vmap_update_list_notin vmap_update_neq)
  qed
qed

lemma vmap_repair_eq:
  assumes "\<And>y. y \<noteq> x \<Longrightarrow> l1 y = l2 y"
  shows "f_eq l1 (vmap_update l2 x (l1 x))"
  using assms by (auto simp: f_eq_def f_eq_dep_def vmap_update_def)

lemma vmap_repair_eq':
  assumes "\<And>y. y \<noteq> x \<Longrightarrow> l1 y = l2 y"
  shows "vmap_update l2 x (l1 x) = l1"
proof (rule ext)
  fix y
  show "vmap_update l2 x (l1 x) y = l1 y"
  proof (cases "y = x")
    case True
    then show ?thesis by (simp add: vmap_update_def)
  next
    case False
    then show ?thesis using assms[of y]
      by (simp add: vmap_update_def)
  qed
qed

unbundle no proper_relation_syntax

end
