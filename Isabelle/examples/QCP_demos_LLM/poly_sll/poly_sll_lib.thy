theory poly_sll_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "poly_sll_c_program"
begin

abbreviation poly_sll_list_data where
  "poly_sll_list_data p \<equiv> field_address_for_arch CArch.Arch32.ptr_size poly_sll_c_program.ProgramCEnv p (COT_base (FET_struct ''list'')) ''data''"

abbreviation poly_sll_list_next where
  "poly_sll_list_next p \<equiv> field_address_for_arch CArch.Arch32.ptr_size poly_sll_c_program.ProgramCEnv p (COT_base (FET_struct ''list'')) ''next''"

context QCP32BE_Operations
begin

no_notation derivable1 (infix "|--" 70)
notation derivable1 (infix "|--" 40)

fun sll :: "(addr \<Rightarrow> 'a \<Rightarrow> FunAssertion.SL.model Model_L) \<Rightarrow> addr \<Rightarrow> 'a list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "sll storeA x [] = (\<lceil>x = NULL\<rceil>\<^sub>p && emp)"
| "sll storeA x (a # l) = (\<lceil>x \<noteq> NULL\<rceil>\<^sub>p && exp (\<lambda>h. exp (\<lambda>y.
    ((store_ptr (poly_sll_list_data x) h
      \<star>\<^sub>p store_ptr (poly_sll_list_next x) y)
      \<star>\<^sub>p storeA h a) \<star>\<^sub>p sll storeA y l)))"

fun sllseg :: "(addr \<Rightarrow> 'a \<Rightarrow> FunAssertion.SL.model Model_L) \<Rightarrow> addr \<Rightarrow> addr \<Rightarrow> 'a list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "sllseg storeA x y [] = (\<lceil>x = y\<rceil>\<^sub>p && emp)"
| "sllseg storeA x y (a # l) = (\<lceil>x \<noteq> NULL\<rceil>\<^sub>p && exp (\<lambda>h. exp (\<lambda>q.
    ((store_ptr (poly_sll_list_data x) h
      \<star>\<^sub>p store_ptr (poly_sll_list_next x) q)
      \<star>\<^sub>p storeA h a) \<star>\<^sub>p sllseg storeA q y l)))"

definition append :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "append l1 l2 = l1 @ l2"

lemma sll_zero:
  "x = NULL \<Longrightarrow> sll storeA x l |-- (\<lceil>l = []\<rceil>\<^sub>p && emp)"
  by (cases l; simp add: derivable1_def andp_def coq_prop_def)

lemma sll_not_zero:
  "x \<noteq> NULL \<Longrightarrow> sll storeA x l |-- exp (\<lambda>h. exp (\<lambda>y. exp (\<lambda>a. exp (\<lambda>l0.
    \<lceil>l = a # l0\<rceil>\<^sub>p &&
    (((store_ptr (poly_sll_list_data x) h
      \<star>\<^sub>p store_ptr (poly_sll_list_next x) y)
      \<star>\<^sub>p storeA h a) \<star>\<^sub>p sll storeA y l0)))))"
  by (cases l; auto simp: derivable1_def andp_def coq_prop_def exp_def)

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

lemma sep_pure_left:
  "(\<lceil>B\<rceil>\<^sub>p && P) \<star>\<^sub>p Q = (\<lceil>B\<rceil>\<^sub>p && (P \<star>\<^sub>p Q))"
  unfolding sepcon_def andp_def coq_prop_def by auto

lemma sep_exp_left:
  "exp P \<star>\<^sub>p Q = exp (\<lambda>x. P x \<star>\<^sub>p Q)"
  unfolding sepcon_def exp_def by auto

lemma sep_subset:
  "P \<subseteq> Q \<Longrightarrow> A \<star>\<^sub>p P \<subseteq> A \<star>\<^sub>p Q"
  unfolding sepcon_def by blast

lemma sep_empty [simp]: "{} \<star>\<^sub>p P = {}" "P \<star>\<^sub>p {} = {}"
  unfolding sepcon_def by auto

lemma sllseg_sll:
  "sllseg storeA x y l1 \<star>\<^sub>p sll storeA y l2 |-- sll storeA x (l1 @ l2)"
proof (induction l1 arbitrary: x y)
  case Nil
  then show ?case
    by (simp add: sep_pure_left derivable1_def andp_def coq_prop_def)
next
  case (Cons a l1)
  have IH: "sllseg storeA u y l1 \<star>\<^sub>p sll storeA y l2 \<subseteq> sll storeA u (l1 @ l2)" for u y
    using Cons.IH unfolding derivable1_def by blast
  show ?case
    by (simp only: sllseg.simps sll.simps append_Cons sep_pure_left sep_exp_left sep_assoc;
      auto simp: derivable1_def andp_def coq_prop_def exp_def
        intro: subsetD[OF sep_subset[OF sep_subset[OF sep_subset[OF IH]]]])
qed

definition sll_para :: "(addr \<Rightarrow> 'a \<Rightarrow> FunAssertion.SL.model Model_L) \<Rightarrow> bool" where
  "sll_para storeA = True"

end

end
