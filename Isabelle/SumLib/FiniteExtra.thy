theory FiniteExtra
  imports ZRange
begin

context Finite_Operations
begin

definition Finite_subset :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a list" where
  "Finite_subset P Q = filter (\<lambda>x. if prop_dec (Q x) then True else False) enum"

end

lemma Finite_subset_valid:
  fixes enum :: "'a list"
  shows "Finite P enum \<Longrightarrow>
    Finite (\<lambda>x. P x \<and> Q x) (Finite_Operations.Finite_subset enum P Q)"
  unfolding Finite_Operations.Finite_subset_def
  by (unfold_locales; auto simp: prop_dec_def Finite.enum_ok Finite.enum_nodup)

lemma NoDup_list_prod:
  "distinct xs \<Longrightarrow> distinct ys \<Longrightarrow> distinct (List.product xs ys)"
  by (rule distinct_product)

context
  fixes enumA :: "'a list" and enumB :: "'b list"
begin

definition Finite_prod :: "('a \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> ('a \<times> 'b) list" where
  "Finite_prod PA PB = List.product enumA enumB"

end

lemma Finite_prod_valid:
  fixes enumA :: "'a list" and enumB :: "'b list"
  shows "Finite PA enumA \<Longrightarrow> Finite PB enumB \<Longrightarrow>
    Finite (\<lambda>p. PA (fst p) \<and> PB (snd p)) (Finite_prod enumA enumB PA PB)"
  unfolding Finite_prod_def
  by (unfold_locales; auto simp: Finite.enum_ok intro: NoDup_list_prod Finite.enum_nodup)

fun all_lists :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list list" where
  "all_lists 0 xs = [[]]"
| "all_lists (Suc n) xs = concat (map (\<lambda>x. map (Cons x) (all_lists n xs)) xs)"

lemma in_all_lists:
  "ys \<in> set (all_lists n xs) \<longleftrightarrow> length ys = n \<and> list_all (\<lambda>x. x \<in> set xs) ys"
proof (induction n arbitrary: ys)
  case 0 then show ?case by auto
next
  case (Suc n)
  then show ?case by (cases ys) (auto simp: list_all_iff)
qed

lemma NoDup_flat_map_cons:
  assumes B: "distinct base" and L: "distinct xs"
  shows "distinct (concat (map (\<lambda>x. map (Cons x) base) xs))"
  using L
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  have H: "distinct (map (Cons a) base)" using B by (simp add: distinct_map inj_on_def)
  have X: "set (map (Cons a) base) \<inter> set (concat (map (\<lambda>x. map (Cons x) base) xs)) = {}"
    using Cons.prems by auto
  show ?case using Cons H X by (simp add: distinct_append)
qed

lemma NoDup_all_lists:
  "distinct xs \<Longrightarrow> distinct (all_lists n xs)"
  by (induction n) (auto intro: NoDup_flat_map_cons)

context Finite_Operations
begin

definition Finite_bounded_lists :: "int \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a list list" where
  "Finite_bounded_lists n Alpha = (if n < 0 then [] else all_lists (nat n) enum)"

end

lemma Finite_bounded_lists_valid:
  fixes enum :: "'a list"
  assumes F: "Finite Alpha enum"
  shows "Finite (\<lambda>xs. Zlength xs = n \<and> list_all Alpha xs)
    (Finite_Operations.Finite_bounded_lists enum n Alpha)"
proof -
  interpret F: Finite Alpha enum by fact
  show ?thesis unfolding Finite_Operations.Finite_bounded_lists_def
    by unfold_locales
      (auto simp: in_all_lists F.enum_ok F.enum_nodup NoDup_all_lists list_all_iff
        split: if_splits)
qed

definition finite_Z_0_5 :: "int list" where
  "finite_Z_0_5 = Zrange 0 6"

lemma finite_Z_0_5_valid: "Finite (\<lambda>x. 0 \<le> x \<and> x \<le> 5) finite_Z_0_5"
  unfolding finite_Z_0_5_def by unfold_locales
    (auto simp: In_Zrange[symmetric] NoDup_Zrange)

definition finite_P088_shape :: "int \<Rightarrow> int list list" where
  "finite_P088_shape n =
    Finite_Operations.Finite_bounded_lists finite_Z_0_5 n (\<lambda>x. 0 \<le> x \<and> x \<le> 5)"

lemma finite_P088_shape_valid:
  "Finite (\<lambda>xs. Zlength xs = n \<and> list_all (\<lambda>x. 0 \<le> x \<and> x \<le> 5) xs) (finite_P088_shape n)"
  unfolding finite_P088_shape_def by (rule Finite_bounded_lists_valid[OF finite_Z_0_5_valid])

fun sublists :: "'a list \<Rightarrow> 'a list list" where
  "sublists [] = [[]]"
| "sublists (x # xs) = (let s = sublists xs in s @ map (Cons x) s)"

lemma sublists_subseqs: "sublists xs = rev (subseqs xs)"
  by (induction xs) (simp_all add: Let_def rev_map)

lemma sublists_incl:
  "ys \<in> set (sublists xs) \<Longrightarrow> x \<in> set ys \<Longrightarrow> x \<in> set xs"
  unfolding sublists_subseqs using subseqs_powset[of xs] by auto

lemma filter_in_sublists: "filter sel xs \<in> set (sublists xs)"
  by (induction xs) (auto simp: Let_def)

lemma sublists_NoDup_elts:
  "distinct xs \<Longrightarrow> ys \<in> set (sublists xs) \<Longrightarrow> distinct ys"
  unfolding sublists_subseqs using subseqs_distinctD by auto

lemma NoDup_sublists:
  "distinct xs \<Longrightarrow> distinct (sublists xs)"
  using distinct_set_subseqs[of xs]
  by (simp add: sublists_subseqs distinct_map)

lemma sublists_eq_of_same_members:
  assumes nd: "distinct xs" and A: "a \<in> set (sublists xs)" and B: "b \<in> set (sublists xs)"
    and E: "\<And>x. x \<in> set a \<longleftrightarrow> x \<in> set b"
  shows "a = b"
proof -
  have "distinct (map set (sublists xs))"
    using distinct_set_subseqs[OF nd] by (simp add: sublists_subseqs rev_map[symmetric])
  then have I: "inj_on set (set (sublists xs))" by (simp add: distinct_map)
  have "set a = set b" using E by auto
  then show ?thesis by (rule inj_onD[OF I _ A B])
qed

lemma Injective_map_NoDup_in:
  "(\<And>x y. x \<in> set xs \<Longrightarrow> y \<in> set xs \<Longrightarrow> f x = f y \<Longrightarrow> x = y) \<Longrightarrow>
    distinct xs \<Longrightarrow> distinct (map f xs)"
  by (auto simp: distinct_map inj_on_def)

context Finite_Operations
begin

definition Finite_powerset :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) list" where
  "Finite_powerset U = map (\<lambda>xs. \<lambda>x. x \<in> set xs) (sublists enum)"

end

lemma Finite_powerset_valid:
  fixes enum :: "'a list"
  assumes F: "Finite U enum"
  shows "Finite (\<lambda>S. \<forall>x. S x \<longrightarrow> U x) (Finite_Operations.Finite_powerset enum U)"
proof -
  interpret F: Finite U enum by fact
  show ?thesis
  proof
    fix S show "(\<forall>x. S x \<longrightarrow> U x) \<longleftrightarrow> S \<in> set (Finite_Operations.Finite_powerset enum U)"
    proof
      assume H: "\<forall>x. S x \<longrightarrow> U x"
      have E: "S = (\<lambda>x. x \<in> set (filter S enum))" using H F.enum_ok by auto
      show "S \<in> set (Finite_Operations.Finite_powerset enum U)"
        unfolding Finite_Operations.Finite_powerset_def set_map
        by (rule image_eqI[where x="filter S enum"]) (rule E, rule filter_in_sublists)
    next
      assume "S \<in> set (Finite_Operations.Finite_powerset enum U)"
      then show "\<forall>x. S x \<longrightarrow> U x"
        unfolding Finite_Operations.Finite_powerset_def using sublists_incl F.enum_ok by auto
    qed
  next
    show "distinct (Finite_Operations.Finite_powerset enum U)"
      unfolding Finite_Operations.Finite_powerset_def
    proof (rule Injective_map_NoDup_in)
      fix a b assume A: "a \<in> set (sublists enum)" and B: "b \<in> set (sublists enum)"
        and E: "(\<lambda>x. x \<in> set a) = (\<lambda>x. x \<in> set b)"
      show "a = b"
      proof (rule sublists_eq_of_same_members[OF F.enum_nodup A B])
        fix x show "x \<in> set a \<longleftrightarrow> x \<in> set b"
          using fun_cong[OF E, where x=x] by simp
      qed
    next
      show "distinct (sublists enum)" by (rule NoDup_sublists[OF F.enum_nodup])
    qed
  qed
qed

end
