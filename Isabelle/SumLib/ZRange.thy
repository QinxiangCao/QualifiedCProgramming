theory ZRange
  imports Sum
begin

fun Zrange_aux :: "int \<Rightarrow> nat \<Rightarrow> int list" where
  "Zrange_aux low 0 = []"
| "Zrange_aux low (Suc n) = low # Zrange_aux (low + 1) n"

definition Zrange :: "int \<Rightarrow> int \<Rightarrow> int list" where
  "Zrange low high = Zrange_aux low (nat (high - low))"

lemma In_Zrange_aux:
  "x \<in> set (Zrange_aux low n) \<longleftrightarrow> low \<le> x \<and> x < low + int n"
proof (induction n arbitrary: low)
  case 0 then show ?case by simp
next
  case (Suc n)
  then show ?case
    by (simp only: Zrange_aux.simps list.set insert_iff Suc.IH of_nat_Suc; arith)
qed

lemma In_Zrange:
  "low \<le> x \<and> x < high \<longleftrightarrow> x \<in> set (Zrange low high)"
  by (auto simp: Zrange_def In_Zrange_aux; linarith)

lemma NoDup_Zrange_aux: "distinct (Zrange_aux low n)"
  by (induction n arbitrary: low) (auto simp: Zrange_aux.simps In_Zrange_aux)

lemma NoDup_Zrange: "distinct (Zrange low high)"
  by (simp add: Zrange_def NoDup_Zrange_aux)

definition finite_Z_range :: "int \<Rightarrow> int \<Rightarrow> int list" where
  "finite_Z_range low high = Zrange low high"

lemma finite_Z_range_valid:
  "Finite (\<lambda>x. low \<le> x \<and> x < high) (finite_Z_range low high)"
  unfolding finite_Z_range_def by unfold_locales (auto simp: In_Zrange[symmetric] NoDup_Zrange)

definition finite_Z_range' :: "int \<Rightarrow> int \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> int list" where
  "finite_Z_range' low high P =
    filter (\<lambda>x. if prop_dec (P x) then True else False) (Zrange low high)"

lemma finite_Z_range'_valid:
  "Finite (\<lambda>x. low \<le> x \<and> x < high \<and> P x) (finite_Z_range' low high P)"
  unfolding finite_Z_range'_def by unfold_locales
    (auto simp: prop_dec_def In_Zrange[symmetric] NoDup_Zrange)

bundle sumlib_range_syntax
begin
syntax
  "_sumlib_range" :: "pttrn \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic"
    ("(3ZSUM _ = _ ..< _./ _)" [0, 0, 0, 10] 10)
translations
  "ZSUM x = lo ..< hi. f" =>
    "CONST Finite_Operations.sum (CONST finite_Z_range lo hi)
      (\<lambda>x. lo \<le> x \<and> x < hi) (\<lambda>x. f)"
end

context
  includes sumlib_range_syntax
begin

lemma sum_range_unfold:
  "(ZSUM x = low ..< high. f x) = foldr (\<lambda>x acc. f x + acc) (Zrange low high) 0"
  by (simp add: Finite_Operations.sum_def finite_Z_range_def)

lemma fold_Zrange_aux_shift:
  "foldr (\<lambda>x acc. f x + acc) (Zrange_aux (low + 1) n) 0 =
    foldr (\<lambda>x acc. f (x + 1) + acc) (Zrange_aux low n) 0"
  for f :: "int \<Rightarrow> int"
proof (induction n arbitrary: low)
  case 0 then show ?case by simp
next
  case (Suc n)
  then show ?case using Suc.IH[of "low+1"] by (simp add: algebra_simps)
qed

lemma Zrange_aux_app:
  "Zrange_aux low (n + m) = Zrange_aux low n @ Zrange_aux (low + int n) m"
  by (induction n arbitrary: low) (simp_all add: algebra_simps)

lemma fold_Zsum_app:
  "foldr (\<lambda>x acc. f x + acc) (xs @ ys) 0 =
    foldr (\<lambda>x acc. f x + acc) xs 0 + foldr (\<lambda>x acc. f x + acc) ys 0"
  for f :: "int \<Rightarrow> int"
  by (induction xs) (simp_all add: algebra_simps)

lemma fold_Zrange_aux_shift_by:
  "foldr (\<lambda>x acc. f x + acc) (Zrange_aux (low + k) n) 0 =
    foldr (\<lambda>x acc. f (x + k) + acc) (Zrange_aux low n) 0"
  for f :: "int \<Rightarrow> int"
proof (induction n arbitrary: low)
  case 0 then show ?case by simp
next
  case (Suc n)
  then show ?case using Suc.IH[of "low+1"] by (simp add: algebra_simps)
qed

lemma fold_Zsum_ext_in:
  "(\<And>x. x \<in> set xs \<Longrightarrow> f x = g x) \<Longrightarrow>
    foldr (\<lambda>x acc. f x + acc) xs 0 = foldr (\<lambda>x acc. g x + acc) xs 0"
  for f g :: "int \<Rightarrow> int"
  by (induction xs) auto

lemma In_Zrange_aux_lb:
  "x \<in> set (Zrange_aux low n) \<Longrightarrow> low \<le> x"
  by (simp add: In_Zrange_aux)

lemma range_set_equation:
  "(ZSUM x = low ..< high. f x) = Groups_Big.sum f {low..<high}"
proof -
  have C: "{x. low \<le> x \<and> x < high} = {low..<high}" by auto
  show ?thesis
    using Finite.set_sum_equation[OF finite_Z_range_valid[where low=low and high=high], where f=f]
    by (simp only: C)
qed

private lemma range_set_sum_equation:
  "Finite_Operations.sum (finite_Z_range low high) P f = Groups_Big.sum f {low..<high}"
  using range_set_equation[where low=low and high=high and f=f]
  by (simp only: Finite_Operations.sum_def finite_Z_range_def)

lemma sum_Z_range_empty:
  "high \<le> low \<Longrightarrow> (ZSUM x = low ..< high. f x) = 0"
  by (simp add: Finite_Operations.sum_def finite_Z_range_def Zrange_def)

lemma sum_Z_range_cons:
  assumes "low < high"
  shows "(ZSUM x = low ..< high. f x) = f low + (ZSUM x = low+1 ..< high. f x)"
proof -
  have N: "nat (high - low) = Suc (nat (high - (low + 1)))" using assms by simp
  show ?thesis by (simp add: Finite_Operations.sum_def finite_Z_range_def Zrange_def N)
qed

lemma sum_Z_range_shift_1:
  "(ZSUM x = low+1 ..< high+1. f x) = (ZSUM x = low ..< high. f (x+1))"
  by (simp add: Finite_Operations.sum_def finite_Z_range_def Zrange_def fold_Zrange_aux_shift)

lemma sum_Z_range_shift:
  "(ZSUM x = low+k ..< high+k. f x) = (ZSUM x = low ..< high. f (x+k))"
  by (simp add: Finite_Operations.sum_def finite_Z_range_def Zrange_def fold_Zrange_aux_shift_by)

lemma sum_Z_range_factor_l:
  "(ZSUM x = low ..< high. c * f x) = c * (ZSUM x = low ..< high. f x)"
  by (simp add: range_set_sum_equation sum_distrib_left)

lemma sum_Z_range_factor_r:
  "(ZSUM x = low ..< high. f x * c) = (ZSUM x = low ..< high. f x) * c"
  by (simp add: range_set_sum_equation sum_distrib_right)

lemma sum_Z_range_ext:
  "(\<And>x. low \<le> x \<and> x < high \<Longrightarrow> f x = g x) \<Longrightarrow>
    (ZSUM x = low ..< high. f x) = (ZSUM x = low ..< high. g x)"
  by (auto simp: range_set_sum_equation intro: sum.cong)

lemma sum_Z_range_zero: "(ZSUM x = low ..< high. 0) = 0"
  by (simp add: range_set_sum_equation)

lemma sum_Z_range_eq_zero:
  "(\<And>x. low \<le> x \<and> x < high \<Longrightarrow> f x = 0) \<Longrightarrow>
    (ZSUM x = low ..< high. f x) = 0"
  by (auto simp: range_set_sum_equation intro: sum.neutral)

lemma sum_Z_range_single: "(ZSUM x = i ..< i+1. f x) = f i"
  by (simp add: Finite_Operations.sum_def finite_Z_range_def Zrange_def)

lemma sum_Z_range_add:
  "(ZSUM x = low ..< high. f x + g x) =
    (ZSUM x = low ..< high. f x) + (ZSUM x = low ..< high. g x)"
  by (simp add: range_set_sum_equation sum.distrib)

lemma sum_Z_range_sub:
  "(ZSUM x = low ..< high. f x - g x) =
    (ZSUM x = low ..< high. f x) - (ZSUM x = low ..< high. g x)"
  by (simp add: range_set_sum_equation sum_subtractf)

lemma sum_Z_range_le:
  "(\<And>x. low \<le> x \<and> x < high \<Longrightarrow> f x \<le> g x) \<Longrightarrow>
    (ZSUM x = low ..< high. f x) \<le> (ZSUM x = low ..< high. g x)"
  by (auto simp: range_set_sum_equation intro: sum_mono)

lemma sum_Z_range_const:
  "low \<le> high \<Longrightarrow> (ZSUM x = low ..< high. c) = (high-low) * c"
  by (simp add: range_set_sum_equation)

lemma sum_Z_range_upper_bound:
  assumes L: "low \<le> high" and B: "\<And>x. low \<le> x \<and> x < high \<Longrightarrow> f x \<le> b"
  shows "(ZSUM x = low ..< high. f x) \<le> (high-low) * b"
proof -
  have "(ZSUM x = low ..< high. f x) \<le> (ZSUM x = low ..< high. b)"
    by (rule sum_Z_range_le[OF B])
  also have "\<dots> = (high-low) * b" by (rule sum_Z_range_const[OF L])
  finally show ?thesis .
qed

lemma sum_Z_range_lower_bound:
  assumes L: "low \<le> high" and B: "\<And>x. low \<le> x \<and> x < high \<Longrightarrow> b \<le> f x"
  shows "(high-low) * b \<le> (ZSUM x = low ..< high. f x)"
proof -
  have "(high-low) * b = (ZSUM x = low ..< high. b)"
    by (rule sum_Z_range_const[OF L, symmetric])
  also have "\<dots> \<le> (ZSUM x = low ..< high. f x)" by (rule sum_Z_range_le[OF B])
  finally show ?thesis .
qed

lemma sum_Z_range_bounds:
  assumes L: "low \<le> high" and B: "\<And>x. low \<le> x \<and> x < high \<Longrightarrow> lb \<le> f x \<and> f x \<le> ub"
  shows "(high-low) * lb \<le> (ZSUM x = low ..< high. f x) \<and>
      (ZSUM x = low ..< high. f x) \<le> (high-low) * ub"
  by (intro conjI sum_Z_range_lower_bound[OF L] sum_Z_range_upper_bound[OF L])
    (use B in auto)

lemma sum_Z_range_split:
  assumes "low \<le> mid \<and> mid \<le> high"
  shows "(ZSUM x = low ..< high. f x) =
    (ZSUM x = low ..< mid. f x) + (ZSUM x = mid ..< high. f x)"
proof -
  have N: "nat (high-low) = nat (mid-low) + nat (high-mid)"
    using assms by (simp add: nat_add_distrib[symmetric])
  have A: "low + int (nat (mid-low)) = mid" using assms by simp
  show ?thesis
    by (simp only: Finite_Operations.sum_def finite_Z_range_def Zrange_def N
      Zrange_aux_app fold_Zsum_app A)
qed

lemma sum_Z_range_extend_right:
  assumes "low \<le> high"
  shows "(ZSUM x = low ..< high+1. f x) = (ZSUM x = low ..< high. f x) + f high"
proof -
  have B: "low \<le> high \<and> high \<le> high+1" using assms by arith
  show ?thesis
    using sum_Z_range_split[OF B, where f=f]
    by (simp only: sum_Z_range_single)
qed

lemma sum_Z_range_extend_left:
  assumes "low \<le> high"
  shows "(ZSUM x = low-1 ..< high. f x) = f (low-1) + (ZSUM x = low ..< high. f x)"
proof -
  have B: "low-1 < high" using assms by arith
  show ?thesis
    using sum_Z_range_cons[OF B, where f=f]
    by (simp only: diff_add_cancel)
qed

lemma Znth_In_Zlength:
  "0 \<le> i \<and> i < Zlength xs \<Longrightarrow> Znth i xs d \<in> set xs"
  by (auto simp: Znth_def)

lemma Forall_Znth_Zlength:
  assumes F: "list_all P xs" and I: "0 \<le> i \<and> i < Zlength xs"
  shows "P (Znth i xs d)"
  using F Znth_In_Zlength[OF I] by (auto simp: list_all_iff)

private lemma Zrange_aux_map:
  "Zrange_aux low n = map (\<lambda>k. low + int k) [0..<n]"
proof (induction n arbitrary: low)
  case 0 then show ?case by simp
next
  case (Suc n)
  show ?case
    by (simp only: Zrange_aux.simps map_upt_Suc Suc.IH) (simp add: algebra_simps)
qed

private lemma index_sum_equation:
  "(ZSUM i = 0 ..< Zlength xs. F i (Znth i xs d)) =
    sum_list (map (\<lambda>n. F (int n) (xs ! n)) [0..<length xs])"
proof -
  have R: "Zrange 0 (Zlength xs) = map int [0..<length xs]"
    by (simp add: Zrange_def Zrange_aux_map)
  show ?thesis
    unfolding Finite_Operations.sum_list_equation finite_Z_range_def R
    by (simp only: map_map; intro arg_cong[where f=sum_list] map_cong) (simp_all add: Znth_def)
qed

lemma sum_Z_range_Znth_cons_indexed:
  "(ZSUM i = 0 ..< Zlength (a # xs). F i (Znth i (a # xs) d)) =
    F 0 a + (ZSUM i = 0 ..< Zlength xs. F (i+1) (Znth i xs d))"
proof -
  note E1 = index_sum_equation[where xs="a # xs" and F=F and d=d]
  note E2 = index_sum_equation[where xs=xs and F="\<lambda>i x. F (i+1) x" and d=d]
  show ?thesis
    unfolding E1 E2
    by (simp only: length_Cons map_upt_Suc sum_list.Cons
        nth_Cons_0 nth_Cons_Suc of_nat_0 of_nat_Suc) (simp add: add.commute)
qed

lemma sum_Z_range_Znth_cons:
  "(ZSUM i = 0 ..< Zlength (a # xs). f (Znth i (a # xs) d)) =
    f a + (ZSUM i = 0 ..< Zlength xs. f (Znth i xs d))"
  using sum_Z_range_Znth_cons_indexed[where F="\<lambda>_. f"] by simp

lemma sum_Z_range_Znth_app_indexed:
  "(ZSUM i = 0 ..< Zlength (xs @ ys). F i (Znth i (xs @ ys) d)) =
    (ZSUM i = 0 ..< Zlength xs. F i (Znth i xs d)) +
    (ZSUM i = 0 ..< Zlength ys. F (i + Zlength xs) (Znth i ys d))"
proof (induction xs arbitrary: F)
  case Nil then show ?case by (simp add: sum_range_unfold Zrange_def)
next
  case (Cons a xs)
  note I = Cons.IH[where F="\<lambda>i x. F (i+1) x"]
  show ?case
    by (simp only: append_Cons sum_Z_range_Znth_cons_indexed I)
      (simp add: algebra_simps)
qed

lemma sum_Z_range_Znth_app:
  "(ZSUM i = 0 ..< Zlength (xs @ ys). f (Znth i (xs @ ys) d)) =
    (ZSUM i = 0 ..< Zlength xs. f (Znth i xs d)) +
    (ZSUM i = 0 ..< Zlength ys. f (Znth i ys d))"
  using sum_Z_range_Znth_app_indexed[where F="\<lambda>_. f"] by simp

lemma sum_Z_range_Znth_app_single_indexed:
  "(ZSUM i = 0 ..< Zlength (xs @ [x]). F i (Znth i (xs @ [x]) d)) =
    (ZSUM i = 0 ..< Zlength xs. F i (Znth i xs d)) + F (Zlength xs) x"
proof -
  note A = sum_Z_range_Znth_app_indexed[where xs=xs and ys="[x]" and F=F and d=d]
  note C = sum_Z_range_Znth_cons_indexed[where xs="[]" and a=x and
    F="\<lambda>i y. F (i + Zlength xs) y" and d=d]
  show ?thesis unfolding A C
    by (simp add: Finite_Operations.sum_def finite_Z_range_def Zrange_def)
qed

lemma sum_Z_range_Znth_app_single:
  "(ZSUM i = 0 ..< Zlength (xs @ [x]). f (Znth i (xs @ [x]) d)) =
    (ZSUM i = 0 ..< Zlength xs. f (Znth i xs d)) + f x"
  using sum_Z_range_Znth_app_single_indexed[where F="\<lambda>_. f"] by simp

lemma sum_Z_range_Znth_repeat_indexed:
  "(ZSUM i = 0 ..< Zlength (replicate n x). F i (Znth i (replicate n x) d)) =
    (ZSUM i = 0 ..< int n. F i x)"
  apply (simp only: Zlength_def length_replicate)
  apply (rule sum_Z_range_ext)
  apply (simp add: Znth_repeat_lt)
  done

lemma sum_Z_range_Znth_repeat:
  "(ZSUM i = 0 ..< Zlength (replicate n x). f (Znth i (replicate n x) d)) = int n * f x"
  using sum_Z_range_Znth_repeat_indexed[where F="\<lambda>_. f"]
  by (simp add: sum_Z_range_const)

lemma list_sum_as_Z_range_sum:
  "ListLib.sum xs = (ZSUM i = 0 ..< Zlength xs. Znth i xs 0)"
  using index_sum_equation[where xs=xs and F="\<lambda>_. id" and d=0]
  by (simp add: ListLib.sum_def map_nth)

lemma list_sum_sublist_as_Z_range_sum:
  assumes "0 \<le> lo \<and> lo \<le> hi" "hi \<le> Zlength xs"
  shows "ListLib.sum (sublist lo hi xs) = (ZSUM i = lo ..< hi. Znth i xs 0)"
proof -
  have L: "Zlength (sublist lo hi xs) = hi - lo"
    by (rule Zlength_sublist) (use assms in auto)
  have E: "(ZSUM i = 0 ..< hi-lo. Znth i (sublist lo hi xs) 0) =
    (ZSUM i = 0 ..< hi-lo. Znth (i+lo) xs 0)"
  proof (rule sum_Z_range_ext)
    fix i assume I: "0 \<le> i \<and> i < hi - lo"
    show "Znth i (sublist lo hi xs) 0 = Znth (i+lo) xs 0"
      by (rule Znth_sublist) (use assms I in auto)
  qed
  show ?thesis
    using sum_Z_range_shift[where low=0 and high="hi-lo" and k=lo and f="\<lambda>i. Znth i xs 0"]
    by (simp only: list_sum_as_Z_range_sum L E) simp
qed

lemma list_sum_map_as_Z_range_sum:
  "ListLib.sum (map f xs) = (ZSUM i = 0 ..< Zlength xs. f (Znth i xs d))"
proof -
  have M: "map (\<lambda>n. f (xs ! n)) [0..<length xs] = map f xs"
  proof -
    have "map f (map (nth xs) [0..<length xs]) = map f xs"
      by (simp only: map_nth)
    then show ?thesis by (simp only: map_map comp_def)
  qed
  show ?thesis using index_sum_equation[where xs=xs and F="\<lambda>_. f" and d=d]
    by (simp add: ListLib.sum_def M)
qed

lemma list_sum_map_combine_as_Z_range_sum:
  "ListLib.sum (map (\<lambda>p. f (fst p) (snd p)) (zip xs ys)) =
    (ZSUM i = 0 ..< min (Zlength xs) (Zlength ys). f (Znth i xs dA) (Znth i ys dB))"
proof -
  have L: "Zlength (zip xs ys) = min (Zlength xs) (Zlength ys)" by simp
  have E: "\<And>i. 0 \<le> i \<and> i < min (Zlength xs) (Zlength ys) \<Longrightarrow>
    Znth i (zip xs ys) (dA,dB) = (Znth i xs dA, Znth i ys dB)"
    by (auto simp: Znth_def nth_zip)
  show ?thesis
    unfolding list_sum_map_as_Z_range_sum[where d="(dA,dB)"] L
    by (rule sum_Z_range_ext) (simp add: E)
qed

end

end
