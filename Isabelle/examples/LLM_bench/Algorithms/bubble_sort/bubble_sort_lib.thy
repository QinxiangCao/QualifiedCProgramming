theory bubble_sort_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "AUXLib.ListLib"
begin

text \<open>The support relation records the four source Permutation constructors.
  Public source statements and the printer use multiset equality, preserving multiplicities.
  The equivalence below justifies that representation.\<close>

context
begin

private inductive source_Permutation :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  perm_nil: "source_Permutation [] []"
| perm_skip: "source_Permutation l l' \<Longrightarrow> source_Permutation (x#l) (x#l')"
| perm_swap: "source_Permutation (y#x#l) (x#y#l)"
| perm_trans: "source_Permutation l l' \<Longrightarrow> source_Permutation l' l'' \<Longrightarrow> source_Permutation l l''"

private lemma Permutation_refl: "source_Permutation xs xs"
  by (induction xs) (auto intro: source_Permutation.intros)

private lemma Permutation_middle: "source_Permutation (x#(a@b)) (a@x#b)"
proof (induction a)
  case Nil then show ?case by (simp add: Permutation_refl)
next
  case (Cons y a)
  have "source_Permutation (x#y#(a@b)) (y#x#(a@b))" by (rule perm_swap)
  moreover have "source_Permutation (y#x#(a@b)) (y#(a@x#b))" by (rule perm_skip[OF Cons.IH])
  ultimately show ?case by (auto intro: perm_trans)
qed

private lemma source_Permutation_mset: "source_Permutation xs ys \<longleftrightarrow> mset xs = mset ys"
proof
  assume "source_Permutation xs ys"
  then show "mset xs = mset ys" by induction auto
next
  assume "mset xs = mset ys"
  then show "source_Permutation xs ys"
  proof (induction xs arbitrary: ys)
    case Nil then show ?case by (auto intro: perm_nil)
  next
    case (Cons x xs)
    have "x \<in> set ys" using Cons.prems by (metis list.set_intros(1) mset_eq_setD)
    then obtain a b where Y: "ys = a@x#b" by (meson split_list)
    have M: "mset xs = mset (a@b)" using Cons.prems Y by simp
    have "source_Permutation (x#xs) (x#(a@b))" by (rule perm_skip[OF Cons.IH[OF M]])
    then show ?case using Permutation_middle[of x a b] Y by (auto intro: perm_trans)
  qed
qed

end

fun insert :: "int \<Rightarrow> int list \<Rightarrow> int list" where
  "insert x [] = [x]"
| "insert x (y#l) = (if x>y then y#insert x l else x#y#l)"

lemma upperbound_insert_nil:
  "strict_lowerbound x l \<Longrightarrow> insert x l = x#l"
  by (cases l) auto

lemma upperbound_insert_cons:
  "y \<le> x \<Longrightarrow> strict_lowerbound x l \<Longrightarrow> insert x (y#l) = y#x#l"
  by (auto simp: upperbound_insert_nil)

lemma increasing_aux_insert:
  "increasing_aux l start \<Longrightarrow> start \<le> x \<Longrightarrow> increasing_aux (insert x l) start"
  by (induction l arbitrary: start) auto

lemma increasing_insert:
  "increasing l \<Longrightarrow> increasing (insert x l)"
  by (cases l) (auto simp: increasing_aux_insert)

lemma increasing_aux_middle:
  "increasing_aux (l@y#l2) start \<Longrightarrow> y \<le> x \<Longrightarrow> strict_lowerbound x l2 \<Longrightarrow>
   increasing_aux (l@y#x#l2) start"
  by (induction l arbitrary: start; cases l2) auto

lemma increasing_middle:
  "increasing (l1@y#l2) \<Longrightarrow> y \<le> x \<Longrightarrow> strict_lowerbound x l2 \<Longrightarrow>
   increasing (l1@y#x#l2)"
  by (cases l1; cases l2) (auto intro: increasing_aux_middle)

fun last_val_local :: "int \<Rightarrow> int list \<Rightarrow> int" where
  "last_val_local d [] = d"
| "last_val_local d (y#l) = last_val_local y l"

lemma last_val_local_in: "last_val_local x l \<in> set (x#l)"
  by (induction l arbitrary: x) auto

lemma increasing_aux_snoc_local:
  "increasing_aux l start \<Longrightarrow> last_val_local start l \<le> x \<Longrightarrow>
   increasing_aux (l@[x]) start"
  by (induction l arbitrary: start) auto

lemma increasing_snoc_local:
  "increasing l \<Longrightarrow> (case l of [] \<Rightarrow> True | y#l' \<Rightarrow> last_val_local y l' \<le> x) \<Longrightarrow>
   increasing (l@[x])"
  by (cases l) (auto simp: increasing_aux_snoc_local)

lemma increasing_cons_local:
  "lowerbound x l \<Longrightarrow> increasing l \<Longrightarrow> increasing (x#l)"
  by (cases l) auto

definition prefix_suffix_sorted :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "prefix_suffix_sorted prefix suffix \<longleftrightarrow> (\<forall>x\<in>set prefix. lowerbound x suffix)"

lemma prefix_suffix_sorted_perm_local:
  "prefix_suffix_sorted l1 l2 \<Longrightarrow> mset l2 = mset l3 \<Longrightarrow> prefix_suffix_sorted l1 l3"
  by (auto simp: prefix_suffix_sorted_def lowerbound_set_iff dest: mset_eq_setD)

lemma prefix_suffix_sorted_prefix_perm_local:
  "mset l1 = mset l2 \<Longrightarrow> prefix_suffix_sorted l1 l3 \<Longrightarrow> prefix_suffix_sorted l2 l3"
  by (auto simp: prefix_suffix_sorted_def dest: mset_eq_setD)

lemma prefix_suffix_sorted_singleton_le_local:
  "prefix_suffix_sorted l [x] \<Longrightarrow> x \<le> y \<Longrightarrow> prefix_suffix_sorted l [y]"
  by (auto simp: prefix_suffix_sorted_def intro: order_trans)

lemma prefix_suffix_sorted_snoc_singleton_local:
  "prefix_suffix_sorted l [y] \<Longrightarrow> x \<le> y \<Longrightarrow> prefix_suffix_sorted (l@[x]) [y]"
  by (auto simp: prefix_suffix_sorted_def)

lemma prefix_suffix_sorted_extend_suffix_local:
  "prefix_suffix_sorted l [x] \<Longrightarrow> prefix_suffix_sorted l l2 \<Longrightarrow> prefix_suffix_sorted l (x#l2)"
  by (auto simp: prefix_suffix_sorted_def)

lemma prefix_suffix_sorted_last_local:
  "prefix_suffix_sorted l1 (x#l2) \<Longrightarrow>
   (case l1 of [] \<Rightarrow> True | y#l' \<Rightarrow> last_val_local y l' \<le> x)"
proof (cases l1)
  case Nil then show ?thesis by simp
next
  case (Cons y ys)
  assume H: "prefix_suffix_sorted l1 (x#l2)"
  have IN: "last_val_local y ys \<in> set l1"
    using last_val_local_in[of y ys] Cons by simp
  have "last_val_local y ys \<le> x"
    using H IN unfolding prefix_suffix_sorted_def lowerbound_set_iff by auto
  then show ?thesis using Cons by simp
qed

lemma prefix_suffix_sorted_snoc_local:
  "prefix_suffix_sorted l1 (x#l2) \<Longrightarrow> lowerbound x l2 \<Longrightarrow> prefix_suffix_sorted (l1@[x]) l2"
  by (auto simp: prefix_suffix_sorted_def)

lemma replace_Znth_length_local:
  fixes l :: "'a list"
  shows "Zlength (replace_Znth n a l) = Zlength l"
  by (rule Zlength_replace_Znth)

lemma replace_Znth_boundary_local:
  fixes prefix tail :: "'a list"
  shows "replace_Znth (Zlength prefix) x (prefix@y#tail) = prefix@x#tail"
  by (simp add: replace_Znth_def replace_nth_def list_update_append)

lemma replace_Znth_boundary_app_local:
  fixes prefix middle tail :: "'a list"
  shows "replace_Znth (Zlength prefix) x ((prefix@y#middle)@tail) = (prefix@x#middle)@tail"
  by (simp add: append_assoc replace_Znth_def replace_nth_def list_update_append)

lemma perm_insert: "mset (l@[x]) = mset (insert x l)"
  by (induction l) (auto simp: add_ac)

lemma perm_swap_with_prefix:
  fixes l1 l2 l3 :: "int list" and x y :: int
  shows "mset (l1@x#l2@y#l3) = mset (l1@y#l2@x#l3)"
  by (simp add: add_ac)

end
