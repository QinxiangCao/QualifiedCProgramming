theory insertion_sort_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

text \<open>Complete mirror of Rocq/examples/LLM_bench/Algorithms/insertion_sort/insertion_sort_lib.v.
  The imported naive_C_Rules namespace is not a dependency of these pure list statements.
  Source order is retained; ordinary integer/list arguments remain explicit.\<close>

fun insert :: "int \<Rightarrow> int list \<Rightarrow> int list" where
  "insert x [] = [x]"
| "insert x (y # ys) = (if x > y then y # insert x ys else x # y # ys)"

lemma upperbound_insert_nil:
  "strict_lowerbound x xs \<Longrightarrow> insert x xs = x # xs"
  by (cases xs) auto

lemma upperbound_insert_cons:
  "y \<le> x \<Longrightarrow> strict_lowerbound x xs \<Longrightarrow>
    insert x (y # xs) = y # x # xs"
  by (auto simp: upperbound_insert_nil)

lemma increasing_aux_insert:
  "increasing_aux xs start \<Longrightarrow> start \<le> x \<Longrightarrow>
    increasing_aux (insert x xs) start"
  by (induction xs arbitrary: start) auto

lemma increasing_insert:
  "increasing xs \<Longrightarrow> increasing (insert x xs)"
  by (cases xs) (auto simp: increasing_aux_insert)

lemma increasing_aux_middle:
  "increasing_aux (xs @ y # ys) start \<Longrightarrow> y \<le> x \<Longrightarrow>
    strict_lowerbound x ys \<Longrightarrow> increasing_aux (xs @ y # x # ys) start"
  by (induction xs arbitrary: start; cases ys) auto

lemma increasing_middle:
  "increasing (xs @ y # ys) \<Longrightarrow> y \<le> x \<Longrightarrow>
    strict_lowerbound x ys \<Longrightarrow> increasing (xs @ y # x # ys)"
  by (cases xs; cases ys) (auto intro: increasing_aux_middle)

fun last_val_local :: "int \<Rightarrow> int list \<Rightarrow> int" where
  "last_val_local d [] = d"
| "last_val_local d (y # ys) = last_val_local y ys"

lemma last_val_local_in:
  "last_val_local x xs \<in> set (x # xs)"
  by (induction xs arbitrary: x) auto

lemma increasing_aux_snoc_local:
  "increasing_aux xs start \<Longrightarrow> last_val_local start xs \<le> x \<Longrightarrow>
    increasing_aux (xs @ [x]) start"
  by (induction xs arbitrary: start) auto

lemma increasing_snoc_local:
  "increasing xs \<Longrightarrow> (case xs of [] \<Rightarrow> True | y # ys \<Rightarrow> last_val_local y ys \<le> x)
    \<Longrightarrow> increasing (xs @ [x])"
  by (cases xs) (auto intro: increasing_aux_snoc_local)

lemma increasing_cons_local:
  "lowerbound x xs \<Longrightarrow> increasing xs \<Longrightarrow> increasing (x # xs)"
  by (cases xs) auto

lemma replace_Znth_length_local:
  "Zlength (replace_Znth n a xs) = Zlength xs"
  by (simp add: replace_Znth_def replace_nth_def)

lemma replace_Znth_boundary_local:
  "replace_Znth (Zlength prefix) x (prefix @ y # tail) = prefix @ x # tail"
  by (simp add: replace_Znth_def replace_nth_def list_update_append)

lemma replace_Znth_boundary_app_local:
  "replace_Znth (Zlength prefix) x ((prefix @ y # middle) @ tail) = (prefix @ x # middle) @ tail"
  by (simp add: append_assoc replace_Znth_def replace_nth_def list_update_append)

text \<open>Permutation is represented by equality of multisets, as in AUXLib.ListLib;
  no order or duplicate multiplicity is discarded.\<close>
lemma perm_insert:
  "mset (xs @ [x]) = mset (insert x xs)"
  by (induction xs) (auto simp: add_ac)

lemma perm_swap_with_prefix:
  "mset (l1 @ x # l2 @ y # l3) = mset (l1 @ y # l2 @ x # l3)"
  by (simp add: add_ac)

end
