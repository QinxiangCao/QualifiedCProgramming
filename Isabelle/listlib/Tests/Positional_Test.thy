theory Positional_Test
  imports ListLib.Positional
begin

lemma rocq_nth_examples:
  "rocq_nth 1 ([10, 20] :: int list) 99 = 20"
  "rocq_nth 2 ([10, 20] :: int list) 99 = 99"
  "rocq_nth 0 ([] :: int list) 99 = 99"
  by simp_all

lemma hd_error_examples:
  "hd_error ([] :: int list) = None"
  "hd_error ([10, 20] :: int list) = Some 10"
  by simp_all

lemma rocq_index_recursion:
  "rocq_nth n [] d = d"
  "rocq_nth 0 (x # xs) d = x"
  "rocq_nth (Suc n) (x # xs) d = rocq_nth n xs d"
  "rocq_nth_error [] n = None"
  "rocq_nth_error (x # xs) 0 = Some x"
  "rocq_nth_error (x # xs) (Suc n) = rocq_nth_error xs n"
  by simp_all

lemma positional_expanded_equations:
  "Znth n xs d = (if nat n < length xs then xs ! nat n else d)"
  "Znth_error xs n =
    (if 0 \<le> n \<and> nat n < length xs then Some (xs ! nat n) else None)"
  "tl_error xs =
    (if length xs - 1 < length xs then Some (xs ! (length xs - 1)) else None)"
  by (simp_all add: Znth_def Znth_error_def tl_error_def)

lemma Znth_examples:
  "Znth 0 ([10, 20] :: int list) 99 = 10"
  "Znth 1 ([10, 20] :: int list) 99 = 20"
  "Znth 2 ([10, 20] :: int list) 99 = 99"
  "Znth (-1) ([10, 20] :: int list) 99 = 10"
  by (simp_all add: Znth_def)

lemma Znth_error_examples:
  "Znth_error ([10, 20] :: int list) 0 = Some 10"
  "Znth_error ([10, 20] :: int list) 2 = None"
  "Znth_error ([10, 20] :: int list) (-1) = None"
  by (simp_all add: Znth_error_def)

lemma tl_error_examples:
  "tl_error ([] :: int list) = None"
  "tl_error ([10] :: int list) = Some 10"
  "tl_error ([10, 20, 30] :: int list) = Some 30"
  by (simp_all add: tl_error_def)

lemma replace_examples:
  "replace_nth 1 ([10, 20, 30] :: int list) 7 = [10, 7, 30]"
  "replace_nth 8 ([10, 20] :: int list) 7 = [10, 20]"
  "replace_Znth (-1) 7 ([10, 20] :: int list) = [7, 20]"
  by (simp_all add: replace_nth_def replace_Znth_def)

lemma sublist_examples:
  "Nsublist 1 3 ([0, 1, 2, 3] :: int list) = [1, 2]"
  "sublist 1 3 ([0, 1, 2, 3] :: int list) = [1, 2]"
  "sublist (-2) 2 ([0, 1, 2] :: int list) = [0, 1]"
  "sublist 4 8 ([0, 1, 2] :: int list) = []"
  by (simp_all add: Nsublist_def sublist_def)

lemma nested_sublist_example:
  "sublist 1 3 (sublist 1 4 ([0, 1, 2, 3, 4] :: int list)) = [2, 3]"
  by (simp add: sublist_def)

end
