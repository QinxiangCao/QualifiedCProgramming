theory SumLib_Full_Test
  imports SumLib.SumLib
begin

context
  includes sumlib_range_syntax
begin

lemma signed_and_empty_intervals:
  "Zrange (-2) 2 = [-2,-1,0,1]"
  "Zrange 3 1 = []"
  "(ZSUM i = -2 ..< 2. i) = -2"
  "(ZSUM i = 3 ..< 1. i) = 0"
  by (simp_all add: Zrange_def Finite_Operations.sum_def finite_Z_range_def numeral_eq_Suc)

lemma source_expansion:
  "(ZSUM i = lo ..< hi. f i) =
    Finite_Operations.sum (finite_Z_range lo hi) (\<lambda>i. lo \<le> i \<and> i < hi) f"
  by simp

lemma list_index_default:
  "(ZSUM i = 0 ..< Zlength [True,False]. if Znth i [True,False] False then i+3 else -2) = 1"
  "(ZSUM i = 0 ..< Zlength [True,False]. if Znth i [True,False] True then i+3 else -2) = 1"
  by (simp_all add: Finite_Operations.sum_def finite_Z_range_def Zrange_def Znth_def numeral_eq_Suc)

lemma negative_repeat:
  "(ZSUM i = -1 ..< 1. 5) = 10"
  by (simp add: Finite_Operations.sum_def finite_Z_range_def Zrange_def numeral_eq_Suc)

end

lemma duplicate_and_missing_dictionaries:
  "\<not> Finite (\<lambda>x::int. x=1) [1,1]"
  "\<not> Finite (\<lambda>x::int. x=1 \<or> x=2) [1]"
proof -
  show "\<not> Finite (\<lambda>x::int. x=1) [1,1]"
    using Finite.enum_nodup[where P="\<lambda>x::int. x=1" and enum="[1,1]"] by auto
  show "\<not> Finite (\<lambda>x::int. x=1 \<or> x=2) [1]"
    using Finite.enum_ok[where P="\<lambda>x::int. x=1 \<or> x=2" and enum="[1]" and x=2] by auto
qed

lemma arbitrary_enumeration_independence:
  assumes A: "Finite P a" and B: "Finite P b"
  shows "Finite_Operations.sum a P f = Finite_Operations.sum b P f"
  using Finite.set_sum_equation[OF A, where f=f] Finite.set_sum_equation[OF B, where f=f] by simp

lemma empty_predicate:
  "Finite (\<lambda>x::int. False) []"
  "Finite_Operations.sum ([]::int list) (\<lambda>_. False) f = 0"
proof -
  show "Finite (\<lambda>x::int. False) []" by unfold_locales simp_all
  show "Finite_Operations.sum ([]::int list) (\<lambda>_. False) f = 0"
    by (simp add: Finite_Operations.sum_def)
qed

lemma list_deduplication_order:
  "finite_list_member (=) [1::int,2,1,3,2] = [1,3,2]"
  "Finite_Operations.sum (finite_list_member (=) [1::int,1,2]) (\<lambda>x. x=1 \<or> x=2) id = 3"
  by (simp_all add: finite_list_member_def Finite_Operations.sum_def)

lemma independent_product_carriers:
  "Finite_prod [False,True] [3::int,-2] (\<lambda>_. True) (\<lambda>x. x=3 \<or> x = -2) =
    [(False,3),(False,-2),(True,3),(True,-2)]"
  by (simp add: Finite_prod_def)

lemma matrix_order:
  "Zrect 1 3 3 5 = [(1,3),(1,4),(2,3),(2,4)]"
  "Zrect 1 3 5 3 = []"
  by (simp_all add: Zrect_def Zrange_def numeral_eq_Suc)

lemma bounded_list_order:
  "all_lists 2 [False,True] = [[False,False],[False,True],[True,False],[True,True]]"
  "Finite_Operations.Finite_bounded_lists [True] (-1) (\<lambda>_. True) = []"
  "Finite_Operations.Finite_bounded_lists ([]::bool list) 0 (\<lambda>_. False) = [[]]"
  "Finite_Operations.Finite_bounded_lists ([]::bool list) 1 (\<lambda>_. False) = []"
  by (simp_all add: Finite_Operations.Finite_bounded_lists_def numeral_eq_Suc)

lemma sublist_order:
  "sublists [False,True] = [[],[True],[False],[False,True]]"
  "\<not> [True,False] \<in> set (sublists [False,True])"
  by (simp_all add: Let_def)

lemma powerset_observations:
  "map (\<lambda>S. (S False,S True)) (Finite_Operations.Finite_powerset [False,True] (\<lambda>_. True)) =
    [(False,False),(False,True),(True,False),(True,True)]"
  "map (\<lambda>S. S (0::int)) (Finite_Operations.Finite_powerset [] (\<lambda>_. False)) = [False]"
  by (simp_all add: Finite_Operations.Finite_powerset_def Let_def)

lemma filtered_range_instance:
  "finite_Z_range' (-2) 3 (\<lambda>x. x mod 2 = 0) = [-2,0,2]"
  by (simp add: finite_Z_range'_def Zrange_def prop_dec_def numeral_eq_Suc)

end
