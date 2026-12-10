theory sat_shared_lib
  imports "ListLib.Positional" "ListLib.ListInductive" "ListLib.Length"
    "ListLib.Forall" "ListLib.NoDup" "ListLib.Presuffix" "ListLib.IndexedElements" SAT_Permutation
begin

declare [[quick_and_dirty=false]]

datatype (plugins del: "quickcheck") literal = Pos int | Neg int

type_synonym clause = "literal list"
type_synonym cnf = "clause list"
type_synonym valuation = "int \<Rightarrow> bool"
type_synonym Assignment = valuation
type_synonym partial_valuation = "int \<Rightarrow> bool option"

definition sat_function_update :: "(int \<Rightarrow> 'a) \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> int \<Rightarrow> 'a" where
  "sat_function_update f x v = (\<lambda>y. if y = x then v else f y)"

lemma sat_function_update_eq: "sat_function_update f x v x = v"
  by (simp add: sat_function_update_def)

lemma sat_function_update_neq: "x \<noteq> y \<Longrightarrow> sat_function_update f x v y = f y"
  by (simp add: sat_function_update_def)

definition var_in_range :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "var_in_range n x \<longleftrightarrow> 0 \<le> x \<and> x < n"

fun literal_var :: "literal \<Rightarrow> int" where
  "literal_var (Pos x) = x" | "literal_var (Neg x) = x"

definition literal_wf :: "int \<Rightarrow> literal \<Rightarrow> bool" where
  "literal_wf n l \<longleftrightarrow> var_in_range n (literal_var l)"

definition cnf_wf :: "int \<Rightarrow> cnf \<Rightarrow> bool" where
  "cnf_wf n f \<longleftrightarrow> 0 \<le> n \<and> list_all (list_all (literal_wf n)) f"

definition bounded_valuation :: "int \<Rightarrow> valuation \<Rightarrow> bool" where
  "bounded_valuation n rho \<longleftrightarrow> (\<forall>x. \<not> var_in_range n x \<longrightarrow> \<not> rho x)"

fun eval_literal :: "valuation \<Rightarrow> literal \<Rightarrow> bool" where
  "eval_literal rho (Pos x) = rho x" | "eval_literal rho (Neg x) = (\<not> rho x)"

definition eval_partial_literal :: "partial_valuation \<Rightarrow> literal \<Rightarrow> bool option" where
  "eval_partial_literal sigma l = (case sigma (literal_var l) of None \<Rightarrow> None
    | Some b \<Rightarrow> Some (case l of Pos _ \<Rightarrow> b | Neg _ \<Rightarrow> \<not> b))"

definition clause_satisfied :: "valuation \<Rightarrow> clause \<Rightarrow> bool" where
  "clause_satisfied rho c \<longleftrightarrow> (\<exists>l\<in>set c. eval_literal rho l)"

definition models :: "valuation \<Rightarrow> cnf \<Rightarrow> bool" where
  "models rho f \<longleftrightarrow> list_all (clause_satisfied rho) f"

definition cnf_sat :: "int \<Rightarrow> cnf \<Rightarrow> bool" where
  "cnf_sat n F \<longleftrightarrow> cnf_wf n F \<and> (\<exists>J. bounded_valuation n J \<and> models J F)"

definition entails_clause :: "cnf \<Rightarrow> clause \<Rightarrow> bool" where
  "entails_clause f c \<longleftrightarrow> (\<forall>rho. models rho f \<longrightarrow> clause_satisfied rho c)"

definition cnf_unsat :: "int \<Rightarrow> cnf \<Rightarrow> bool" where
  "cnf_unsat n f \<longleftrightarrow> cnf_wf n f \<and> (\<forall>rho. bounded_valuation n rho \<longrightarrow> \<not> models rho f)"

fun clause_true_count :: "partial_valuation \<Rightarrow> clause \<Rightarrow> int" where
  "clause_true_count sigma [] = 0"
| "clause_true_count sigma (l # c) = (case eval_partial_literal sigma l of
    Some True \<Rightarrow> 1 + clause_true_count sigma c | _ \<Rightarrow> clause_true_count sigma c)"

fun clause_unassigned_count :: "partial_valuation \<Rightarrow> clause \<Rightarrow> int" where
  "clause_unassigned_count sigma [] = 0"
| "clause_unassigned_count sigma (l # c) = (case eval_partial_literal sigma l of
    None \<Rightarrow> 1 + clause_unassigned_count sigma c | _ \<Rightarrow> clause_unassigned_count sigma c)"

definition clause_false :: "partial_valuation \<Rightarrow> clause \<Rightarrow> bool" where
  "clause_false sigma c \<longleftrightarrow> (\<forall>l\<in>set c. eval_partial_literal sigma l = Some False)"

definition clause_unit :: "partial_valuation \<Rightarrow> clause \<Rightarrow> bool" where
  "clause_unit sigma c \<longleftrightarrow> clause_true_count sigma c = 0 \<and> clause_unassigned_count sigma c = 1"

fun literal_var_count :: "int \<Rightarrow> clause \<Rightarrow> int" where
  "literal_var_count x [] = 0"
| "literal_var_count x (l # c) = (if literal_var l = x then 1 + literal_var_count x c else literal_var_count x c)"

fun literal_true_at_count :: "int \<Rightarrow> bool \<Rightarrow> clause \<Rightarrow> int" where
  "literal_true_at_count x b [] = 0"
| "literal_true_at_count x b (l # c) = (if literal_var l = x then
    if eval_literal (\<lambda>_. b) l then 1 + literal_true_at_count x b c else literal_true_at_count x b c
    else literal_true_at_count x b c)"

definition clear_partial :: "partial_valuation \<Rightarrow> int \<Rightarrow> partial_valuation" where
  "clear_partial sigma x = sat_function_update sigma x None"

definition satisfying_literal :: "int \<Rightarrow> bool \<Rightarrow> literal" where
  "satisfying_literal x b = (if b then Pos x else Neg x)"

definition falsified_literal :: "int \<Rightarrow> bool \<Rightarrow> literal" where
  "falsified_literal x b = (if b then Neg x else Pos x)"

definition literal_eq_dec :: "literal \<Rightarrow> literal \<Rightarrow> bool" where
  "literal_eq_dec l1 l2 \<longleftrightarrow> l1 = l2"

definition clause_mem_dec :: "literal \<Rightarrow> clause \<Rightarrow> bool" where
  "clause_mem_dec l c \<longleftrightarrow> l \<in> set c"

definition clause_var_occurs_dec :: "clause \<Rightarrow> int \<Rightarrow> bool" where
  "clause_var_occurs_dec c x \<longleftrightarrow> (\<exists>l\<in>set c. literal_var l = x)"

lemma Forall_Znth_elim:
  "list_all P l \<Longrightarrow> 0 \<le> i \<and> i < Zlength l \<Longrightarrow> P (Znth i l d)"
  by (auto simp: list_all_iff Znth_def nat_less_iff)

lemma Znth_In:
  "0 \<le> i \<and> i < Zlength l \<Longrightarrow> Znth i l d \<in> set l"
  by (simp add: Znth_def nat_less_iff)

lemma Znth_map:
  "0 \<le> i \<and> i < Zlength l \<Longrightarrow> Znth i (map f l) db = f (Znth i l da)"
  by (simp add: Znth_def nat_less_iff)

lemma replace_Znth_replace_Znth_Same:
  "0 \<le> i \<Longrightarrow> replace_Znth i b (replace_Znth i a l) = replace_Znth i b l"
  by (simp add: replace_Znth_def replace_nth_def)

lemma NoDup_Z_bounded_length:
  assumes "0 \<le> (n::int)" "distinct xs" "\<And>x. x \<in> set xs \<Longrightarrow> 0 \<le> x \<and> x < n"
  shows "int (length xs) \<le> n"
proof -
  have "set xs \<subseteq> {0..<n}" using assms by auto
  then have "card (set xs) \<le> card {0..<n}" by (intro card_mono) auto
  then show ?thesis using assms(1,2) by (simp add: distinct_card nat_le_iff)
qed

lemma znth_out_of_bounds:
  "0 \<le> i \<Longrightarrow> Zlength l \<le> i \<Longrightarrow> Znth i l d = d"
  by (simp add: Znth_def nat_less_iff)

lemma clause_false_counts:
  "clause_false sigma c \<Longrightarrow> clause_true_count sigma c = 0 \<and> clause_unassigned_count sigma c = 0"
  by (induction c) (auto simp: clause_false_def)

lemma entails_empty_cnf_unsat:
  "cnf_wf n F \<Longrightarrow> entails_clause F [] \<Longrightarrow> cnf_unsat n F"
  by (auto simp: entails_clause_def clause_satisfied_def cnf_unsat_def)

lemma partial_clause_false_or_true:
  assumes "\<And>l. l \<in> set c \<Longrightarrow> \<exists>b. sigma (literal_var l) = Some b"
  shows "clause_false sigma c \<or> (\<exists>l\<in>set c. eval_partial_literal sigma l = Some True)"
proof (cases "clause_false sigma c")
  case False
  then obtain l where l: "l \<in> set c" "eval_partial_literal sigma l \<noteq> Some False"
    unfolding clause_false_def by blast
  obtain b where b: "sigma (literal_var l) = Some b" using assms[OF l(1)] by blast
  have "eval_partial_literal sigma l = Some True" using l(2) b
    by (cases l) (auto simp: eval_partial_literal_def)
  then show ?thesis using l(1) by blast
qed auto

lemma partial_clause_has_true:
  "(\<And>l. l \<in> set c \<Longrightarrow> \<exists>b. sigma (literal_var l) = Some b) \<Longrightarrow>
    \<not> clause_false sigma c \<Longrightarrow> \<exists>l\<in>set c. eval_partial_literal sigma l = Some True"
  using partial_clause_false_or_true by blast

lemma eval_partial_literal_total_agree:
  "sigma (literal_var l) = Some b \<Longrightarrow> rho (literal_var l) = b \<Longrightarrow>
    eval_partial_literal sigma l = Some v \<Longrightarrow> eval_literal rho l = v"
  by (cases l) (auto simp: eval_partial_literal_def)

lemma eval_partial_literal_assigned:
  "eval_partial_literal sigma l = Some v \<Longrightarrow> \<exists>b. sigma (literal_var l) = Some b"
  by (auto simp: eval_partial_literal_def split: option.splits)

lemma literal_var_count_nonneg: "0 \<le> literal_var_count x c"
  by (induction c) auto

lemma literal_true_at_count_nonneg: "0 \<le> literal_true_at_count x b c"
  by (induction c) auto

lemma clause_counts_assign:
  "sigma x = None \<Longrightarrow>
    clause_unassigned_count (sat_function_update sigma x (Some b)) c =
      clause_unassigned_count sigma c - literal_var_count x c \<and>
    clause_true_count (sat_function_update sigma x (Some b)) c =
      clause_true_count sigma c + literal_true_at_count x b c"
  by (induction c) (auto simp: eval_partial_literal_def sat_function_update_def
      split: literal.splits option.splits bool.splits)

lemma clause_counts_clear:
  "sigma x = Some b \<Longrightarrow>
    clause_unassigned_count (clear_partial sigma x) c =
      clause_unassigned_count sigma c + literal_var_count x c \<and>
    clause_true_count (clear_partial sigma x) c =
      clause_true_count sigma c - literal_true_at_count x b c"
  by (induction c) (auto simp: clear_partial_def eval_partial_literal_def sat_function_update_def
      split: literal.splits option.splits bool.splits)

lemma clause_true_count_bounds:
  "0 \<le> clause_true_count sigma c \<and> clause_true_count sigma c \<le> Zlength c"
  by (induction c) (auto split: option.splits bool.splits)

lemma clause_unassigned_count_bounds:
  "0 \<le> clause_unassigned_count sigma c \<and> clause_unassigned_count sigma c \<le> Zlength c"
  by (induction c) (auto split: option.splits)

lemma clause_true_count_nonnegative_base: "0 \<le> clause_true_count sigma c"
  using clause_true_count_bounds by blast

lemma clause_unassigned_count_nonnegative_base: "0 \<le> clause_unassigned_count sigma c"
  using clause_unassigned_count_bounds by blast

lemma clause_counts_zero_false:
  "clause_true_count sigma c = 0 \<Longrightarrow> clause_unassigned_count sigma c = 0 \<Longrightarrow> clause_false sigma c"
proof (induction c)
  case Nil
  then show ?case by (simp add: clause_false_def)
next
  case (Cons a c)
  have nn: "0 \<le> clause_true_count sigma c" "0 \<le> clause_unassigned_count sigma c"
    using clause_true_count_nonnegative_base clause_unassigned_count_nonnegative_base by auto
  show ?case using Cons nn
    by (auto simp: clause_false_def split: option.splits bool.splits; linarith)
qed

lemma clause_true_count_member_true:
  "l \<in> set c \<Longrightarrow> eval_partial_literal sigma l = Some True \<Longrightarrow> 1 \<le> clause_true_count sigma c"
  by (induction c) (auto simp: clause_true_count_nonnegative_base split: option.splits bool.splits)

lemma clause_unassigned_count_member_none:
  "l \<in> set c \<Longrightarrow> eval_partial_literal sigma l = None \<Longrightarrow> 1 \<le> clause_unassigned_count sigma c"
  by (induction c) (auto simp: clause_unassigned_count_nonnegative_base split: option.splits)

lemma clause_unassigned_count_two_none:
  "l1 \<noteq> l2 \<Longrightarrow> l1 \<in> set c \<Longrightarrow> l2 \<in> set c \<Longrightarrow>
    eval_partial_literal sigma l1 = None \<Longrightarrow> eval_partial_literal sigma l2 = None \<Longrightarrow>
    2 \<le> clause_unassigned_count sigma c"
  by (induction c) (auto split: option.splits
      dest: clause_unassigned_count_member_none)

lemma eval_satisfying_literal_none:
  "sigma x = None \<Longrightarrow> eval_partial_literal sigma (satisfying_literal x b) = None"
  by (simp add: satisfying_literal_def eval_partial_literal_def)

lemma eval_satisfying_literal_true:
  "sigma x = Some b \<Longrightarrow> eval_partial_literal sigma (satisfying_literal x b) = Some True"
  by (simp add: satisfying_literal_def eval_partial_literal_def)

lemma eval_satisfying_literal_true_inv:
  "eval_literal rho (satisfying_literal x b) \<Longrightarrow> rho x = b"
  by (cases b) (auto simp: satisfying_literal_def)

lemma eval_falsified_literal_false:
  "sigma x = Some b \<Longrightarrow> eval_partial_literal sigma (falsified_literal x b) = Some False"
  by (simp add: falsified_literal_def eval_partial_literal_def)

lemma clause_unit_other_false:
  assumes "clause_unit sigma c" "sigma x = None" "satisfying_literal x b \<in> set c"
    "l \<in> set c" "literal_var l \<noteq> x"
  shows "eval_partial_literal sigma l = Some False"
proof -
  have u: "clause_true_count sigma c = 0" "clause_unassigned_count sigma c = 1"
    using assms(1) unfolding clause_unit_def by auto
  have sl: "eval_partial_literal sigma (satisfying_literal x b) = None"
    using assms(2) by (rule eval_satisfying_literal_none)
  have ne: "satisfying_literal x b \<noteq> l" using assms(5)
    by (auto simp: satisfying_literal_def)
  show ?thesis
    using clause_unassigned_count_two_none[OF ne assms(3,4) sl]
      clause_true_count_member_true[OF assms(4), where sigma=sigma] u
    by (cases "eval_partial_literal sigma l") auto
qed

lemma literal_counts_no_var:
  "(\<And>l. l \<in> set c \<Longrightarrow> literal_var l \<noteq> x) \<Longrightarrow>
    literal_var_count x c = 0 \<and> literal_true_at_count x b c = 0"
  by (induction c) auto

lemma eval_partial_literal_unassigned:
  "sigma (literal_var l) = None \<Longrightarrow> eval_partial_literal sigma l = None"
  by (simp add: eval_partial_literal_def)

lemma literal_var_count_member:
  "l \<in> set c \<Longrightarrow> literal_var l = x \<Longrightarrow> 1 \<le> literal_var_count x c"
  by (induction c) (auto simp: literal_var_count_nonneg)

lemma literal_true_count_member_satisfying:
  "satisfying_literal x b \<in> set c \<Longrightarrow> 1 \<le> literal_true_at_count x b c"
  by (cases b; induction c) (auto simp: satisfying_literal_def literal_true_at_count_nonneg)

lemma literal_true_count_le_var_count:
  "literal_true_at_count x b c \<le> literal_var_count x c"
  by (induction c) auto

lemma unit_assignment_counts:
  assumes "sigma x = None" "clause_unit sigma c" "satisfying_literal x b \<in> set c"
  shows "clause_true_count (sat_function_update sigma x (Some b)) c = 1 \<and>
    clause_unassigned_count (sat_function_update sigma x (Some b)) c = 0"
proof -
  have update: "clause_unassigned_count (sat_function_update sigma x (Some b)) c =
      1 - literal_var_count x c"
    "clause_true_count (sat_function_update sigma x (Some b)) c = literal_true_at_count x b c"
    using clause_counts_assign[where sigma=sigma and x=x and b=b and c=c] assms(1,2)
    unfolding clause_unit_def by auto
  have "literal_true_at_count x b c \<ge> 1" using assms(3)
    by (rule literal_true_count_member_satisfying)
  then show ?thesis using update literal_true_count_le_var_count[of x b c]
    clause_unassigned_count_nonnegative_base[of "sat_function_update sigma x (Some b)" c]
    by linarith
qed

lemma clause_true_count_positive:
  "l \<in> set c \<Longrightarrow> eval_partial_literal sigma l = Some True \<Longrightarrow> 0 < clause_true_count sigma c"
  using clause_true_count_member_true by fastforce

lemma literal_var_count_zero_below:
  "(\<And>l. l \<in> set c \<Longrightarrow> x < literal_var l) \<Longrightarrow> literal_var_count x c = 0"
  by (induction c) auto

lemma literal_var_count_positive_of_in:
  "Pos x \<in> set c \<or> Neg x \<in> set c \<Longrightarrow> 0 < literal_var_count x c"
  using literal_var_count_member[of "Pos x" c x] literal_var_count_member[of "Neg x" c x] by auto

lemma literal_var_count_zero_if_absent:
  assumes "Pos x \<notin> set c" "Neg x \<notin> set c"
  shows "literal_var_count x c = 0"
proof -
  have no: "\<And>l. l \<in> set c \<Longrightarrow> literal_var l \<noteq> x"
  proof -
    fix l assume "l \<in> set c"
    then show "literal_var l \<noteq> x" using assms by (cases l rule: literal.exhaust) auto
  qed
  show ?thesis using literal_counts_no_var[where c=c and x=x and b=True, OF no] by blast
qed

lemma literal_true_at_count_le_true_count:
  "sigma x = Some b \<Longrightarrow> literal_true_at_count x b c \<le> clause_true_count sigma c"
  by (induction c) (auto simp: eval_partial_literal_def split: literal.splits option.splits bool.splits)

lemma clause_unassigned_count_nonneg: "0 \<le> clause_unassigned_count sigma L"
  by (rule clause_unassigned_count_nonnegative_base)

lemma clause_unassigned_count_ge_one:
  "u \<in> set L \<Longrightarrow> eval_partial_literal sigma u = None \<Longrightarrow> 1 \<le> clause_unassigned_count sigma L"
  by (rule clause_unassigned_count_member_none)

lemma clause_counts_unique_none:
  "distinct L \<Longrightarrow> u \<in> set L \<Longrightarrow> eval_partial_literal sigma u = None \<Longrightarrow>
    (\<And>l. l \<in> set L \<Longrightarrow> l \<noteq> u \<Longrightarrow> eval_partial_literal sigma l = Some False) \<Longrightarrow>
    clause_true_count sigma L = 0 \<and> clause_unassigned_count sigma L = 1"
proof (induction L)
  case Nil
  then show ?case by simp
next
  case (Cons a L)
  show ?case
  proof (cases "a = u")
    case True
    have "clause_false sigma L" using Cons.prems True unfolding clause_false_def by auto
    then have "clause_true_count sigma L = 0 \<and> clause_unassigned_count sigma L = 0"
      by (rule clause_false_counts)
    then show ?thesis using Cons.prems True by simp
  next
    case False
    have head: "eval_partial_literal sigma a = Some False" using Cons.prems False by auto
    have tail: "clause_true_count sigma L = 0 \<and> clause_unassigned_count sigma L = 1"
      using Cons.IH Cons.prems False by auto
    show ?thesis using head tail by simp
  qed
qed

lemma clause_unassigned_count_ge_two:
  "distinct L \<Longrightarrow> u \<in> set L \<Longrightarrow> v \<in> set L \<Longrightarrow> u \<noteq> v \<Longrightarrow>
    eval_partial_literal sigma u = None \<Longrightarrow> eval_partial_literal sigma v = None \<Longrightarrow>
    2 \<le> clause_unassigned_count sigma L"
  by (rule clause_unassigned_count_two_none)

lemma literal_var_count_unique_one:
  "distinct c \<Longrightarrow>
    (\<And>l1 l2. l1 \<in> set c \<Longrightarrow> l2 \<in> set c \<Longrightarrow> literal_var l1 = literal_var l2 \<Longrightarrow> l1 = l2) \<Longrightarrow>
    (\<exists>l\<in>set c. literal_var l = x) \<Longrightarrow> literal_var_count x c = 1"
proof (induction c)
  case Nil
  then show ?case by simp
next
  case (Cons a c)
  show ?case
  proof (cases "literal_var a = x")
    case True
    have no: "\<And>l. l \<in> set c \<Longrightarrow> literal_var l \<noteq> x"
    proof -
      fix l assume l: "l \<in> set c"
      have "a \<noteq> l" using Cons.prems(1) l by auto
      moreover have "literal_var a = literal_var l \<Longrightarrow> a = l"
        by (rule Cons.prems(2)) (use l in auto)
      ultimately show "literal_var l \<noteq> x" using True by blast
    qed
    have "literal_var_count x c = 0"
      using literal_counts_no_var[where c=c and x=x and b=True, OF no] by blast
    then show ?thesis using True by simp
  next
    case False
    have "literal_var_count x c = 1"
      by (rule Cons.IH) (use Cons.prems False in auto)
    then show ?thesis using False by simp
  qed
qed

definition clause_var_injective :: "clause \<Rightarrow> bool" where
  "clause_var_injective c \<longleftrightarrow> (\<forall>l1\<in>set c. \<forall>l2\<in>set c.
    literal_var l1 = literal_var l2 \<longrightarrow> l1 = l2)"

lemma NoDup_map_var_injective:
  "distinct (map literal_var c) \<Longrightarrow> clause_var_injective c"
  by (auto simp: distinct_map clause_var_injective_def inj_on_def)

lemma clause_var_injective_var_lit:
  "clause_var_injective c \<Longrightarrow> satisfying_literal x b \<in> set c \<Longrightarrow> l \<in> set c \<Longrightarrow>
    literal_var l = x \<Longrightarrow> l = satisfying_literal x b"
proof -
  assume inv: "clause_var_injective c" and s: "satisfying_literal x b \<in> set c"
    and l: "l \<in> set c" and x: "literal_var l = x"
  have var: "literal_var (satisfying_literal x b) = x" by (simp add: satisfying_literal_def)
  have eq: "literal_var l = literal_var (satisfying_literal x b) \<longrightarrow> l = satisfying_literal x b"
    by (rule bspec[OF bspec[OF inv[unfolded clause_var_injective_def] l] s])
  show "l = satisfying_literal x b" using eq x var by simp
qed

lemma eval_partial_literal_other:
  "(\<And>y. y \<noteq> x \<Longrightarrow> sigma2 y = sigma1 y) \<Longrightarrow> literal_var l \<noteq> x \<Longrightarrow>
    eval_partial_literal sigma2 l = eval_partial_literal sigma1 l"
  by (simp add: eval_partial_literal_def)


lemma eval_partial_literal_assignment_at:
  "sigma1 (literal_var l) = sigma2 (literal_var l) \<Longrightarrow>
    eval_partial_literal sigma1 l = eval_partial_literal sigma2 l"
  by (simp add: eval_partial_literal_def)

lemma eval_false_var_not_none:
  "sigma x = None \<Longrightarrow> eval_partial_literal sigma l = Some False \<Longrightarrow> literal_var l \<noteq> x"
  by (auto simp: eval_partial_literal_def)

fun literal_neg :: "literal \<Rightarrow> literal" where
  "literal_neg (Pos x) = Neg x" | "literal_neg (Neg x) = Pos x"

lemma literal_neg_involutive: "literal_neg (literal_neg l) = l" by (cases l) auto

lemma literal_var_neg: "literal_var (literal_neg l) = literal_var l" by (cases l) auto

lemma eval_literal_neg: "eval_literal rho (literal_neg l) = (\<not> eval_literal rho l)"
  by (cases l) auto

lemma eval_partial_literal_neg:
  "eval_partial_literal s (literal_neg l) = map_option Not (eval_partial_literal s l)"
  by (cases l) (auto simp: eval_partial_literal_def split: option.splits)

lemma literal_neg_satisfying: "literal_neg (satisfying_literal x b) = falsified_literal x b"
  by (simp add: satisfying_literal_def falsified_literal_def)

lemma eval_partial_false_shape:
  "eval_partial_literal s l = Some False \<Longrightarrow>
    \<exists>b. s (literal_var l) = Some b \<and> l = falsified_literal (literal_var l) b"
  by (cases l) (auto simp: eval_partial_literal_def falsified_literal_def split: option.splits)

definition unit_clause :: "literal \<Rightarrow> clause" where "unit_clause l = [l]"

definition cnf_with_units :: "cnf \<Rightarrow> literal list \<Rightarrow> cnf" where
  "cnf_with_units F A = F @ map unit_clause A"


lemma clause_satisfied_perm:
  "mset c = mset c' \<Longrightarrow> clause_satisfied rho c \<Longrightarrow> clause_satisfied rho c'"
  by (auto simp: clause_satisfied_def dest: mset_eq_setD)

lemma clause_false_perm:
  "mset c = mset c' \<Longrightarrow> clause_false sigma c \<Longrightarrow> clause_false sigma c'"
  by (auto simp: clause_false_def dest: mset_eq_setD)

lemma entails_clause_perm:
  "mset c = mset c' \<Longrightarrow> entails_clause F c \<Longrightarrow> entails_clause F c'"
  using clause_satisfied_perm unfolding entails_clause_def by blast

lemma entails_clause_in: "c \<in> set F \<Longrightarrow> entails_clause F c"
  by (auto simp: entails_clause_def models_def list_all_iff)

lemma models_incl: "set F \<subseteq> set G \<Longrightarrow> models rho G \<Longrightarrow> models rho F"
  by (auto simp: models_def list_all_iff)

lemma entails_clause_mono:
  "set F \<subseteq> set G \<Longrightarrow> entails_clause F c \<Longrightarrow> entails_clause G c"
  using models_incl unfolding entails_clause_def by blast

lemma cnf_with_units_incl:
  "set A \<subseteq> set B \<Longrightarrow> set (cnf_with_units F A) \<subseteq> set (cnf_with_units F B)"
  by (auto simp: cnf_with_units_def)

lemma entails_units_mono:
  "set A \<subseteq> set B \<Longrightarrow> entails_clause (cnf_with_units F A) c \<Longrightarrow>
    entails_clause (cnf_with_units F B) c"
  using cnf_with_units_incl entails_clause_mono by blast

lemma entails_unit_step:
  "entails_clause F c \<Longrightarrow> l \<in> set c \<Longrightarrow>
    (\<And>l'. l' \<in> set c \<Longrightarrow> l' \<noteq> l \<Longrightarrow> entails_clause F [literal_neg l']) \<Longrightarrow>
    entails_clause F [l]"
  unfolding entails_clause_def clause_satisfied_def
  using eval_literal_neg by fastforce

lemma models_units_iff:
  "models rho (map unit_clause A) \<longleftrightarrow> list_all (eval_literal rho) A"
  by (auto simp: models_def unit_clause_def clause_satisfied_def list_all_iff)

lemma models_clause_units_intro:
  "models rho F \<Longrightarrow> list_all (eval_literal rho) A \<Longrightarrow> models rho (cnf_with_units F A)"
  by (simp add: cnf_with_units_def models_def models_units_iff[unfolded models_def])

lemma models_clause_units_elim:
  "models rho (cnf_with_units F A) \<Longrightarrow> models rho F \<and> list_all (eval_literal rho) A"
  by (simp add: cnf_with_units_def models_def models_units_iff[unfolded models_def])

lemma models_cnf_with_units:
  "models rho (cnf_with_units F A) \<longleftrightarrow> models rho F \<and> list_all (eval_literal rho) A"
  by (simp add: cnf_with_units_def models_def models_units_iff[unfolded models_def])

lemma entails_clause_units_weaken:
  "entails_clause F c \<Longrightarrow> entails_clause (cnf_with_units F A) c"
  by (auto simp: entails_clause_def models_cnf_with_units)

lemma entails_clause_units_unit:
  "a \<in> set A \<Longrightarrow> entails_clause (cnf_with_units F A) [a]"
  by (auto simp: entails_clause_def models_cnf_with_units clause_satisfied_def list_all_iff)

lemma cnf_with_units_wf:
  "cnf_wf n F \<Longrightarrow> list_all (literal_wf n) A \<Longrightarrow> cnf_wf n (cnf_with_units F A)"
  by (auto simp: cnf_wf_def cnf_with_units_def unit_clause_def list_all_iff)

lemma eval_literal_congr:
  "rho (literal_var l) = rho' (literal_var l) \<Longrightarrow> eval_literal rho l = eval_literal rho' l"
  by (cases l) auto

lemma models_congr_on_range:
  assumes wf: "cnf_wf n G" and eq: "\<And>x. 0 \<le> x \<and> x < n \<Longrightarrow> rho x = rho' x"
    and model: "models rho G"
  shows "models rho' G"
  unfolding models_def list_all_iff
proof (intro ballI)
  fix c assume c: "c \<in> set G"
  obtain l where l: "l \<in> set c" "eval_literal rho l"
    using model c unfolding models_def list_all_iff clause_satisfied_def by auto
  have "literal_wf n l" using wf c l(1) unfolding cnf_wf_def list_all_iff by auto
  then have "rho (literal_var l) = rho' (literal_var l)"
    by (intro eq) (simp add: literal_wf_def var_in_range_def)
  then have "eval_literal rho l = eval_literal rho' l" by (rule eval_literal_congr)
  then show "clause_satisfied rho' c" using l unfolding clause_satisfied_def by blast
qed

definition rho_restrict :: "int \<Rightarrow> valuation \<Rightarrow> valuation" where
  "rho_restrict n rho = (\<lambda>x. if 0 \<le> x \<and> x < n then rho x else False)"

lemma rho_restrict_in: "0 \<le> x \<and> x < n \<Longrightarrow> rho_restrict n rho x = rho x"
  by (simp add: rho_restrict_def)

lemma rho_restrict_bounded: "bounded_valuation n (rho_restrict n rho)"
  by (simp add: bounded_valuation_def rho_restrict_def var_in_range_def)

lemma models_rho_restrict:
  "cnf_wf n G \<Longrightarrow> models rho G \<Longrightarrow> models (rho_restrict n rho) G"
  by (rule models_congr_on_range) (auto simp: rho_restrict_def)

lemma cnf_unsat_units_mono:
  assumes incl: "set A \<subseteq> set A'" and wf: "list_all (literal_wf n) A'"
    and unsat: "cnf_unsat n (cnf_with_units F A)"
  shows "cnf_unsat n (cnf_with_units F A')"
proof -
  have wfF: "cnf_wf n F" using unsat
    unfolding cnf_unsat_def cnf_wf_def cnf_with_units_def by auto
  have wfnew: "cnf_wf n (cnf_with_units F A')" by (rule cnf_with_units_wf[OF wfF wf])
  have no_model: "\<And>rho. bounded_valuation n rho \<Longrightarrow> \<not> models rho (cnf_with_units F A')"
  proof
    fix rho assume bound: "bounded_valuation n rho" and new: "models rho (cnf_with_units F A')"
    have old: "models rho (cnf_with_units F A)"
      by (rule models_incl[OF cnf_with_units_incl[OF incl] new])
    show False using unsat bound old unfolding cnf_unsat_def by blast
  qed
  show ?thesis using wfnew no_model unfolding cnf_unsat_def by blast
qed

end
