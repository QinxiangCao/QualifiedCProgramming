theory ZRect
  imports ZRange
begin

lemma NoDup_app_intro:
  "distinct xs \<Longrightarrow> distinct ys \<Longrightarrow>
    (\<And>x. x \<in> set xs \<Longrightarrow> x \<in> set ys \<Longrightarrow> False) \<Longrightarrow> distinct (xs @ ys)"
  by (auto simp: distinct_append)

lemma NoDup_map_pair_r:
  "distinct (ys::int list) \<Longrightarrow> distinct (map (\<lambda>y. (x::int,y)) ys)"
  by (simp add: distinct_map inj_on_def)

lemma NoDup_flat_map_rect:
  "distinct (xs::int list) \<Longrightarrow> distinct (ys::int list) \<Longrightarrow>
    distinct (concat (map (\<lambda>x. map (\<lambda>y. (x,y)) ys) xs))"
  using distinct_product[of xs ys] by (simp add: product_concat_map)

definition Zrect :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int \<times> int) list" where
  "Zrect xl xh yl yh =
    concat (map (\<lambda>x. map (\<lambda>y. (x,y)) (Zrange yl yh)) (Zrange xl xh))"

definition finite_Z_rect :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int \<times> int) list" where
  "finite_Z_rect xl xh yl yh = Zrect xl xh yl yh"

lemma finite_Z_rect_valid:
  "Finite (\<lambda>p. (xl \<le> fst p \<and> fst p < xh) \<and> (yl \<le> snd p \<and> snd p < yh))
    (finite_Z_rect xl xh yl yh)"
proof -
  have R: "Zrect xl xh yl yh = List.product (Zrange xl xh) (Zrange yl yh)"
    by (simp only: Zrect_def product_concat_map)
  show ?thesis unfolding finite_Z_rect_def R
    by unfold_locales (auto simp: In_Zrange[symmetric] distinct_product NoDup_Zrange)
qed

definition finite_Z_rect' ::
  "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int \<times> int \<Rightarrow> bool) \<Rightarrow> (int \<times> int) list" where
  "finite_Z_rect' xl xh yl yh P =
    filter (\<lambda>p. if prop_dec (P p) then True else False) (Zrect xl xh yl yh)"

lemma finite_Z_rect'_valid:
  "Finite (\<lambda>p. (xl \<le> fst p \<and> fst p < xh) \<and> (yl \<le> snd p \<and> snd p < yh) \<and> P p)
    (finite_Z_rect' xl xh yl yh P)"
proof -
  have R: "Zrect xl xh yl yh = List.product (Zrange xl xh) (Zrange yl yh)"
    by (simp only: Zrect_def product_concat_map)
  show ?thesis unfolding finite_Z_rect'_def R
    by unfold_locales (auto simp: prop_dec_def In_Zrange[symmetric] distinct_product NoDup_Zrange)
qed

lemma fold_sum_app:
  "foldr (\<lambda>x acc. f x + acc) (xs @ ys) 0 =
    foldr (\<lambda>x acc. f x + acc) xs 0 + foldr (\<lambda>x acc. f x + acc) ys 0"
  for f :: "'a \<Rightarrow> int"
  by (induction xs) (simp_all add: algebra_simps)

lemma fold_Zsum_map_pair:
  "foldr (\<lambda>p acc. f (fst p) (snd p) + acc) (map (\<lambda>y. (x,y)) ys) 0 =
    foldr (\<lambda>y acc. f x y + acc) ys 0"
  for x :: int and ys :: "int list" and f :: "int \<Rightarrow> int \<Rightarrow> int"
  by (induction ys) simp_all

lemma fold_Zsum_flat_map_rect:
  "foldr (\<lambda>p acc. f (fst p) (snd p) + acc)
      (concat (map (\<lambda>x. map (\<lambda>y. (x,y)) ys) xs)) 0 =
    foldr (\<lambda>x acc. foldr (\<lambda>y acc. f x y + acc) ys 0 + acc) xs 0"
  for xs ys :: "int list" and f :: "int \<Rightarrow> int \<Rightarrow> int"
  by (induction xs)
    (simp_all only: list.map concat.simps fold_sum_app fold_Zsum_map_pair foldr.simps comp_apply)

lemma fold_sum_zero: "foldr (\<lambda>x acc. (0::int) + acc) xs 0 = 0"
  by (induction xs) simp_all

lemma fold_sum_add:
  "foldr (\<lambda>x acc. f x + g x + acc) xs 0 =
    foldr (\<lambda>x acc. f x + acc) xs 0 + foldr (\<lambda>x acc. g x + acc) xs 0"
  for f g :: "'a \<Rightarrow> int"
  by (induction xs) (simp_all add: algebra_simps)

lemma fold_Zsum_nested_swap:
  "foldr (\<lambda>x acc. foldr (\<lambda>y acc. f x y + acc) ys 0 + acc) xs 0 =
    foldr (\<lambda>y acc. foldr (\<lambda>x acc. f x y + acc) xs 0 + acc) ys 0"
  for xs ys :: "int list" and f :: "int \<Rightarrow> int \<Rightarrow> int"
  by (induction xs)
    (simp_all only: foldr.simps id_apply comp_apply fold_sum_zero fold_sum_add)

context
  includes sumlib_range_syntax
begin

lemma sum_Z_rect_nested:
  "Finite_Operations.sum (finite_Z_rect xl xh yl yh)
      (\<lambda>p. (xl \<le> fst p \<and> fst p < xh) \<and> (yl \<le> snd p \<and> snd p < yh))
      (\<lambda>p. f (fst p) (snd p)) =
    (ZSUM x = xl ..< xh. ZSUM y = yl ..< yh. f x y)"
  by (simp add: Finite_Operations.sum_def finite_Z_rect_def Zrect_def
      finite_Z_range_def fold_Zsum_flat_map_rect)

lemma sum_Z_rect_swap:
  "(ZSUM x = xl ..< xh. ZSUM y = yl ..< yh. f x y) =
    (ZSUM y = yl ..< yh. ZSUM x = xl ..< xh. f x y)"
  unfolding Finite_Operations.sum_def finite_Z_range_def
  by (rule fold_Zsum_nested_swap)

lemma sum_Z_rect_pair_swap:
  "Finite_Operations.sum (finite_Z_rect xl xh yl yh)
      (\<lambda>p. (xl \<le> fst p \<and> fst p < xh) \<and> (yl \<le> snd p \<and> snd p < yh))
      (\<lambda>p. f (fst p) (snd p)) =
    Finite_Operations.sum (finite_Z_rect yl yh xl xh)
      (\<lambda>p. (yl \<le> fst p \<and> fst p < yh) \<and> (xl \<le> snd p \<and> snd p < xh))
      (\<lambda>p. f (snd p) (fst p))"
proof -
  note A = sum_Z_rect_nested[where xl=xl and xh=xh and yl=yl and yh=yh and f=f]
  note B = sum_Z_rect_nested[where xl=yl and xh=yh and yl=xl and yh=xh and f="\<lambda>x y. f y x"]
  show ?thesis unfolding A B by (rule sum_Z_rect_swap)
qed

end

end
