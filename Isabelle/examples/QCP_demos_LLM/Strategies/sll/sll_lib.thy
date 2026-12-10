theory sll_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

context QCP32BE_Operations
begin

no_notation derivable1 (infix "|--" 70)
notation derivable1 (infix "|--" 40)

fun sll :: "addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "sll x [] = (\<lceil>x = NULL\<rceil>\<^sub>p && emp)"
| "sll x (a # l) = (\<lceil>x \<noteq> NULL\<rceil>\<^sub>p && exp (\<lambda>y.
    (store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a
     \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) y)
     \<star>\<^sub>p sll y l))"

fun sllseg :: "addr \<Rightarrow> addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "sllseg x y [] = (\<lceil>x = y\<rceil>\<^sub>p && emp)"
| "sllseg x y (a # l) = (\<lceil>x \<noteq> NULL\<rceil>\<^sub>p && exp (\<lambda>z.
    (store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a
     \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) z)
     \<star>\<^sub>p sllseg z y l))"

fun sllbseg :: "addr \<Rightarrow> addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "sllbseg x y [] = (\<lceil>x = y\<rceil>\<^sub>p && emp)"
| "sllbseg x y (a # l) = exp (\<lambda>z. \<lceil>z \<noteq> NULL\<rceil>\<^sub>p &&
    ((store_ptr x z \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const z (FET_alias ''list'')) ''data''))) a)
     \<star>\<^sub>p sllbseg (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const z (FET_alias ''list'')) ''next''))) y l))"

interpretation SL: LogicTheoremSig FunAssertion.SL.join FunAssertion.SL.is_unit
  by unfold_locales
    (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+

lemma sep_unit [simp]: "P \<star>\<^sub>p emp = P" "emp \<star>\<^sub>p P = P"
  unfolding sepcon_def emp_def
  using FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
    FunAssertion.SL.join_comm by blast+

lemma sep_assoc:
  "(P \<star>\<^sub>p Q) \<star>\<^sub>p R = P \<star>\<^sub>p (Q \<star>\<^sub>p R)"
proof (rule set_eqI, rule iffI)
  fix m
  assume "m \<in> (P \<star>\<^sub>p Q) \<star>\<^sub>p R"
  then obtain ab c a b where A: "FunAssertion.SL.join ab c m"
    "FunAssertion.SL.join a b ab" "a\<in>P" "b\<in>Q" "c\<in>R"
    unfolding sepcon_def by blast
  obtain bc where B: "FunAssertion.SL.join b c bc" "FunAssertion.SL.join a bc m"
    using FunAssertion.SL.join_assoc[OF A(2,1)] by blast
  show "m\<in>P \<star>\<^sub>p (Q \<star>\<^sub>p R)"
    using A(3,4,5) B unfolding sepcon_def by blast
next
  fix m
  assume "m\<in>P \<star>\<^sub>p (Q \<star>\<^sub>p R)"
  then obtain a bc b c where A: "FunAssertion.SL.join a bc m"
    "FunAssertion.SL.join b c bc" "a\<in>P" "b\<in>Q" "c\<in>R"
    unfolding sepcon_def by blast
  have X: "FunAssertion.SL.join c b bc" "FunAssertion.SL.join bc a m"
    using A(1,2) FunAssertion.SL.join_comm by blast+
  obtain ba where B: "FunAssertion.SL.join b a ba" "FunAssertion.SL.join c ba m"
    using FunAssertion.SL.join_assoc[OF X] by blast
  have Y: "FunAssertion.SL.join a b ba" "FunAssertion.SL.join ba c m"
    using B FunAssertion.SL.join_comm by blast+
  show "m\<in>(P \<star>\<^sub>p Q) \<star>\<^sub>p R"
    using A(3,4,5) Y unfolding sepcon_def by blast
qed

lemma sep_comm: "P \<star>\<^sub>p Q = Q \<star>\<^sub>p P"
  unfolding sepcon_def by (blast intro: FunAssertion.SL.join_comm)

lemma sep_pure_left:
  "(\<lceil>B\<rceil>\<^sub>p && P) \<star>\<^sub>p Q = (\<lceil>B\<rceil>\<^sub>p && (P \<star>\<^sub>p Q))"
  unfolding sepcon_def andp_def coq_prop_def by auto

lemma sep_exp_left:
  "exp P \<star>\<^sub>p Q = exp (\<lambda>x. P x \<star>\<^sub>p Q)"
  unfolding sepcon_def exp_def by auto

lemma sep_pure_right:
  "P \<star>\<^sub>p (\<lceil>B\<rceil>\<^sub>p && Q) = (\<lceil>B\<rceil>\<^sub>p && (P \<star>\<^sub>p Q))"
  unfolding sepcon_def andp_def coq_prop_def by auto

lemma sep_exp_right:
  "P \<star>\<^sub>p exp Q = exp (\<lambda>x. P \<star>\<^sub>p Q x)"
  unfolding sepcon_def exp_def by auto

lemma sep_subset:
  "P \<subseteq> Q \<Longrightarrow> A \<star>\<^sub>p P \<subseteq> A \<star>\<^sub>p Q"
  unfolding sepcon_def by blast

lemma sep_empty [simp]: "{} \<star>\<^sub>p P = {}" "P \<star>\<^sub>p {} = {}"
  unfolding sepcon_def by auto

lemma sll_zero:
  "x = NULL \<Longrightarrow> sll x l |-- (\<lceil>l = []\<rceil>\<^sub>p && emp)"
  by (cases l; simp add: derivable1_def andp_def coq_prop_def)

lemma sll_not_zero:
  "x \<noteq> NULL \<Longrightarrow> sll x l |-- exp (\<lambda>y. exp (\<lambda>a. exp (\<lambda>l0.
     \<lceil>l = a # l0\<rceil>\<^sub>p &&
       ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a
         \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) y)
         \<star>\<^sub>p sll y l0))))"
  by (cases l; auto simp: derivable1_def andp_def coq_prop_def exp_def)

lemma sll_not_zero':
  "x \<noteq> NULL \<Longrightarrow> sll x l |-- \<lceil>l \<noteq> []\<rceil>\<^sub>p"
  by (cases l; simp add: derivable1_def andp_def coq_prop_def)

lemma sllseg_len1:
  "x \<noteq> NULL \<Longrightarrow>
    store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a
      \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) y
    |-- sllseg x y [a]"
  by (auto simp: derivable1_def andp_def coq_prop_def exp_def)

lemma sllseg_sllseg:
  "sllseg x y l1 \<star>\<^sub>p sllseg y z l2 |-- sllseg x z (l1 @ l2)"
proof (induction l1 arbitrary: x y z)
  case Nil
  then show ?case
    by (simp add: sep_pure_left derivable1_def andp_def coq_prop_def)
next
  case (Cons a l1)
  have IH: "sllseg u y l1 \<star>\<^sub>p sllseg y z l2 \<subseteq> sllseg u z (l1 @ l2)" for u y z
    using Cons.IH unfolding derivable1_def by blast
  show ?case
    by (simp only: sllseg.simps append_Cons sep_pure_left sep_exp_left sep_assoc;
      auto simp: derivable1_def andp_def coq_prop_def exp_def
        intro: subsetD[OF sep_subset[OF sep_subset[OF IH]]])
qed

lemma sllseg_sll:
  "sllseg x y l1 \<star>\<^sub>p sll y l2 |-- sll x (l1 @ l2)"
proof (induction l1 arbitrary: x y)
  case Nil
  then show ?case
    by (simp add: sep_pure_left derivable1_def andp_def coq_prop_def)
next
  case (Cons a l1)
  have IH: "sllseg u y l1 \<star>\<^sub>p sll y l2 \<subseteq> sll u (l1 @ l2)" for u y
    using Cons.IH unfolding derivable1_def by blast
  show ?case
    by (simp only: sllseg.simps sll.simps append_Cons sep_pure_left sep_exp_left sep_assoc;
      auto simp: derivable1_def andp_def coq_prop_def exp_def
        intro: subsetD[OF sep_subset[OF sep_subset[OF IH]]])
qed

lemma sllseg_unfold_head:
  "p \<noteq> q \<Longrightarrow> sllseg p q l |-- exp (\<lambda>a. exp (\<lambda>z. exp (\<lambda>l'.
     \<lceil>l = a # l'\<rceil>\<^sub>p &&
       ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''data''))) a
         \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''next''))) z)
         \<star>\<^sub>p sllseg z q l'))))"
  by (cases l; auto simp: derivable1_def andp_def coq_prop_def exp_def)

lemma sllbseg_2_sllseg:
  "sllbseg x y l \<star>\<^sub>p store_ptr y z |--
    exp (\<lambda>y'. store_ptr x y' \<star>\<^sub>p sllseg y' z l)"
proof (induction l arbitrary: x y)
  case Nil
  then show ?case
    by (auto simp: sep_pure_left derivable1_def andp_def coq_prop_def exp_def)
next
  case (Cons a l)
  have IH: "sllbseg u y l \<star>\<^sub>p store_ptr y z \<subseteq>
    exp (\<lambda>t. store_ptr u t \<star>\<^sub>p sllseg t z l)" for u y
    using Cons.IH unfolding derivable1_def by blast
  show ?case
  proof (unfold derivable1_def, intro allI impI)
    fix m
    assume M: "m\<in>sllbseg x y (a#l) \<star>\<^sub>p store_ptr y z"
    obtain u where U: "u\<noteq>NULL" and S:
      "m\<in>store_ptr x u \<star>\<^sub>p
        (store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const u (FET_alias ''list'')) ''data''))) a
        \<star>\<^sub>p (sllbseg (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const u (FET_alias ''list'')) ''next''))) y l
        \<star>\<^sub>p store_ptr y z))"
      using M
      apply (simp only: sllbseg.simps sep_exp_left sep_pure_left sep_assoc)
      by (auto simp: exp_def andp_def coq_prop_def split: if_splits)
    let ?N = "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const u (FET_alias ''list'')) ''next''))"
    let ?D = "store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const u (FET_alias ''list'')) ''data''))) a"
    have F: "store_ptr x u \<star>\<^sub>p (?D \<star>\<^sub>p (sllbseg ?N y l \<star>\<^sub>p store_ptr y z))
      \<subseteq> store_ptr x u \<star>\<^sub>p (?D \<star>\<^sub>p exp (\<lambda>t. store_ptr ?N t \<star>\<^sub>p sllseg t z l))"
      by (rule sep_subset, rule sep_subset, rule IH)
    obtain t where T: "m\<in>store_ptr x u \<star>\<^sub>p (?D \<star>\<^sub>p (store_ptr ?N t \<star>\<^sub>p sllseg t z l))"
      using subsetD[OF F S]
      apply (simp only: sep_exp_right)
      by (auto simp: exp_def)
    show "m\<in>exp (\<lambda>y'. store_ptr x y' \<star>\<^sub>p sllseg y' z (a#l))"
      using U T
      apply (simp only: sllseg.simps sep_pure_right sep_exp_right sep_assoc)
      by (auto simp: exp_def andp_def coq_prop_def split: if_splits)
  qed
qed

lemma sllbseg_len1:
  "y \<noteq> 0 \<Longrightarrow> store_ptr x y \<star>\<^sub>p
    store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const y (FET_alias ''list'')) ''data''))) a
    |-- sllbseg x (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const y (FET_alias ''list'')) ''next''))) [a]"
  by (auto simp: NULL_def derivable1_def andp_def coq_prop_def exp_def)

lemma sllbseg_sllbseg:
  "sllbseg x y l1 \<star>\<^sub>p sllbseg y z l2 |-- sllbseg x z (l1 @ l2)"
proof (induction l1 arbitrary: x y z)
  case Nil
  then show ?case by (simp add: sep_pure_left derivable1_def andp_def coq_prop_def)
next
  case (Cons a l1)
  have IH: "sllbseg u y l1 \<star>\<^sub>p sllbseg y z l2 \<subseteq> sllbseg u z (l1 @ l2)" for u y z
    using Cons.IH unfolding derivable1_def by blast
  show ?case
    by (simp only: sllbseg.simps append_Cons sep_exp_left sep_pure_left sep_assoc;
      auto simp: derivable1_def andp_def coq_prop_def exp_def
        intro: subsetD[OF sep_subset[OF sep_subset[OF IH]]])
qed

lemma sllseg_0_sll:
  "sllseg x 0 l |-- sll x l"
proof (induction l arbitrary: x)
  case Nil
  then show ?case by (simp add: NULL_def derivable1_def)
next
  case (Cons a l)
  have IH: "sllseg u 0 l \<subseteq> sll u l" for u
    using Cons.IH unfolding derivable1_def by blast
  show ?case
    by (simp only: sllseg.simps sll.simps;
      auto simp: derivable1_def andp_def coq_prop_def exp_def
        intro: subsetD[OF sep_subset[OF IH]])
qed

end

context QCP32BE_Rules
begin

no_notation derivable1 (infix "|--" 70)
notation derivable1 (infix "|--" 40)

lemma sll_length:
  "QCP32BE_Operations.sll x l |-- store_align4_n (Zlength l * 2)"
proof (induction l arbitrary: x)
  case Nil
  have unit: "emp |-- store_align4_n 0"
    unfolding derivable1_def store_align4_n_def exp_def andp_def coq_prop_def
    by (auto intro!: exI[where x="[]"] simp: Zlength_def ListLib.interval_list_nil)
  show ?case
    using unit unfolding derivable1_def QCP32BE_Operations.sll.simps
      Zlength_def andp_def coq_prop_def by auto
next
  case (Cons a l)
  show ?case
  proof (unfold derivable1_def, intro allI impI)
    fix m
    assume M: "m\<in>QCP32BE_Operations.sll x (a#l)"
    obtain y d p t dp where RES:
      "FunAssertion.SL.join dp t m"
      "FunAssertion.SL.join d p dp"
      "d\<in>store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a"
      "p\<in>store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) y"
      "t\<in>QCP32BE_Operations.sll y l"
      using M unfolding QCP32BE_Operations.sll.simps andp_def coq_prop_def exp_def sepcon_def by blast
    have D: "d\<in>store_align4_n 1"
      using store_int_align4 RES(3) unfolding derivable1_def by blast
    have ptr: "ptr_size = 4"
      by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_def CArch.Arch32.ptr_size_def)
    have P: "p\<in>store_align4_n 1"
      using store_ptr_align4[OF ptr] RES(4)
      unfolding derivable1_def
      by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_align_def CArch.Arch32.ptr_align_def)
    have T: "t\<in>store_align4_n (Zlength l * 2)"
      using Cons.IH[of y] RES(5) unfolding derivable1_def by blast
    have DP: "dp\<in>store_align4_n 1 \<star>\<^sub>p store_align4_n 1"
      using RES(2) D P unfolding sepcon_def by blast
    have TWO: "dp\<in>store_align4_n 2"
      using store_align4_merge[of 1 1] DP unfolding derivable1_def by simp
    have ALL: "m\<in>store_align4_n 2 \<star>\<^sub>p store_align4_n (Zlength l * 2)"
      using RES(1) TWO T unfolding sepcon_def by blast
    have "m\<in>store_align4_n (2+Zlength l*2)"
      using store_align4_merge[of 2 "Zlength l*2"] ALL unfolding derivable1_def by blast
    then show "m\<in>store_align4_n (Zlength (a#l)*2)"
      by (simp add: Zlength_def algebra_simps)
  qed
qed

lemma sll_length_max:
  "QCP32BE_Operations.sll x l |--
    \<lceil>Zlength l * 2 \<le> Int.max_unsigned div 4 + 1\<rceil>\<^sub>p"
proof -
  have bound: "store_align4_n (Zlength l*2) |--
      \<lceil>Zlength l*2 \<le> addr_max_unsigned div 4+1\<rceil>\<^sub>p"
    by (rule store_align4_n_valid)
  have arch: "addr_max_unsigned = Int.max_unsigned"
    by (simp add: CommonAssertion.DerivedPred_Operations_Internal.addr_max_unsigned_def CArch.Arch32.addr_max_unsigned_def)
  show ?thesis using sll_length[of x l] bound
    unfolding arch derivable1_def by blast
qed

end

end
