theory dll_queue_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
    "Strategy_sll.sll_lib"
begin
context QCP32BE_Operations
begin
no_notation derivable1 (infix "|--" 70)
notation derivable1 (infix "|--" 40)
fun dlistrep :: "addr \<Rightarrow> addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "dlistrep x prev [] = (\<lceil>x = NULL\<rceil>\<^sub>p && emp)"
| "dlistrep x prev (a # l0) = (\<lceil>x \<noteq> NULL\<rceil>\<^sub>p && exp (\<lambda>y. ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''prev''))) prev) \<star>\<^sub>p dlistrep y x l0))"
fun dllseg :: "addr \<Rightarrow> addr \<Rightarrow> addr \<Rightarrow> addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "dllseg x y px py [] = (\<lceil>x = y\<rceil>\<^sub>p && \<lceil>px = py\<rceil>\<^sub>p && emp)"
| "dllseg x y px py (a # l0) = (\<lceil>x \<noteq> NULL\<rceil>\<^sub>p && exp (\<lambda>z. ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) z) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''prev''))) px) \<star>\<^sub>p dllseg z y x py l0))"
definition store_queue :: "addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_queue x l = exp (\<lambda>h. exp (\<lambda>t.
    (store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''queue'')) ''head''))) h
     \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''queue'')) ''tail''))) t)
     \<star>\<^sub>p dllseg h NULL NULL t l))"
lemma dllseg_len1:
  "x \<noteq> NULL \<Longrightarrow> ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) nx) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''prev''))) px) |-- dllseg x nx px x [a]"
  by (auto simp: derivable1_def andp_def coq_prop_def exp_def sep_pure_right)
lemma dllseg_dllseg:
  "dllseg x y px py l1 \<star>\<^sub>p dllseg y z py pz l2 |-- dllseg x z px pz (l1 @ l2)"
proof (induction l1 arbitrary: x y z px py pz)
  case Nil
  then show ?case by (simp add: sep_pure_left derivable1_def andp_def coq_prop_def)
next
  case (Cons a l1)
  have IH: "dllseg u y p py l1 \<star>\<^sub>p dllseg y z py pz l2 \<subseteq> dllseg u z p pz (l1 @ l2)" for u y z p py pz
    using Cons.IH unfolding derivable1_def by blast
  show ?case
    by (simp only: dllseg.simps append_Cons sep_pure_left sep_exp_left sep_assoc;
      auto simp: derivable1_def andp_def coq_prop_def exp_def
        intro: subsetD[OF sep_subset[OF sep_subset[OF sep_subset[OF IH]]]])
qed
lemma dllseg_head_zero:
  "x = 0 \<Longrightarrow> dllseg x y px py l |--
    (\<lceil>y = 0\<rceil>\<^sub>p && \<lceil>px = py\<rceil>\<^sub>p && \<lceil>l = []\<rceil>\<^sub>p && emp)"
  by (cases l; auto simp: NULL_def derivable1_def andp_def coq_prop_def)
lemma dllseg_head_neq:
  "x \<noteq> y \<Longrightarrow> dllseg x y px py l |--
    exp (\<lambda>z. exp (\<lambda>a. exp (\<lambda>l0.
      \<lceil>l = a # l0\<rceil>\<^sub>p && ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) z) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''prev''))) px) \<star>\<^sub>p dllseg z y x py l0)))"
  by (cases l; auto simp: derivable1_def andp_def coq_prop_def exp_def)
lemma dllseg_head_neq_destruct_tail_aux:
  "dllseg x y px py l |--
    ((\<lceil>x = y\<rceil>\<^sub>p && \<lceil>px = py\<rceil>\<^sub>p && \<lceil>l = []\<rceil>\<^sub>p && emp) || exp (\<lambda>z. exp (\<lambda>l0. exp (\<lambda>a. \<lceil>py \<noteq> 0\<rceil>\<^sub>p && \<lceil>l = l0 @ [a]\<rceil>\<^sub>p && (((dllseg x py px z l0 \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''data''))) a) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''prev''))) z)))))"
proof (induction l arbitrary: x y px py)
  case Nil
  then show ?case by (auto simp: derivable1_def andp_def coq_prop_def orp_def)
next
  case (Cons a l)
  note induction_step = Cons.IH
  show ?case
  proof (cases l)
    case Nil
    then show ?thesis
      by (auto simp: derivable1_def andp_def coq_prop_def exp_def orp_def
          sep_pure_right sep_unit NULL_def)
  next
    case (Cons b ls)
    have IH: "dllseg u y x py l \<subseteq> exp (\<lambda>z. exp (\<lambda>l0. exp (\<lambda>a. \<lceil>py \<noteq> 0\<rceil>\<^sub>p && \<lceil>l = l0 @ [a]\<rceil>\<^sub>p && (((dllseg u py x z l0 \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''data''))) a) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''prev''))) z))))" for u
      using induction_step[of u y x py] Cons
      unfolding derivable1_def andp_def coq_prop_def orp_def exp_def
      by (auto split: if_splits)
    have F: "((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) u) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''prev''))) px) \<star>\<^sub>p dllseg u y x py l \<subseteq>
      ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) u) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''prev''))) px) \<star>\<^sub>p exp (\<lambda>z. exp (\<lambda>l0. exp (\<lambda>a. \<lceil>py \<noteq> 0\<rceil>\<^sub>p && \<lceil>l = l0 @ [a]\<rceil>\<^sub>p && (((dllseg u py x z l0 \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''data''))) a) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''prev''))) z))))" for u
      by (rule sep_subset[OF IH])
    show ?thesis
    proof (unfold derivable1_def, intro allI impI)
      fix m
      assume M: "m \<in> dllseg x y px py (a # l)"
      obtain u where X: "x \<noteq> NULL" and S:
        "m \<in> ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) u) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''prev''))) px) \<star>\<^sub>p dllseg u y x py l"
        using M by (auto simp only: dllseg.simps andp_def coq_prop_def exp_def mem_Collect_eq split: if_splits)
      obtain z l0 v where PY: "py \<noteq> 0" and EQ: "l = l0 @ [v]" and T:
        "m \<in> ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) u) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''prev''))) px) \<star>\<^sub>p (((dllseg u py x z l0 \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''data''))) v) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''prev''))) z)"
        using subsetD[OF F S]
        apply (simp only: sep_exp_right sep_pure_right)
        by (auto simp: exp_def andp_def coq_prop_def split: if_splits)
      have RES: "m \<in> (((dllseg x py px z (a # l0) \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''data''))) v) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''prev''))) z)"
        using X T
        apply (simp only: dllseg.simps sep_pure_left sep_exp_left sep_assoc)
        by (auto simp: exp_def andp_def coq_prop_def)
      show "m \<in> (\<lceil>x = y\<rceil>\<^sub>p && \<lceil>px = py\<rceil>\<^sub>p && \<lceil>a # l = []\<rceil>\<^sub>p && emp) ||
        exp (\<lambda>z. exp (\<lambda>l0. exp (\<lambda>a0.
          \<lceil>py \<noteq> 0\<rceil>\<^sub>p && \<lceil>a # l = l0 @ [a0]\<rceil>\<^sub>p &&
          (((dllseg x py px z l0 \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''data''))) a0)
            \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''prev''))) z))))"
        apply (simp only: orp_def Un_iff exp_def mem_Collect_eq)
        apply (rule disjI2, rule exI[where x=z], rule exI[where x="a # l0"], rule exI[where x=v])
        using PY EQ RES by (simp add: andp_def coq_prop_def)
    qed
  qed
qed
lemma dllseg_head_neq_destruct_tail:
  "x \<noteq> y \<Longrightarrow> dllseg x y px py l |-- exp (\<lambda>z. exp (\<lambda>l0. exp (\<lambda>a. \<lceil>py \<noteq> 0\<rceil>\<^sub>p && \<lceil>l = l0 @ [a]\<rceil>\<^sub>p && (((dllseg x py px z l0 \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''data''))) a) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''prev''))) z))))"
  using dllseg_head_neq_destruct_tail_aux[of x y px py l]
  unfolding derivable1_def orp_def andp_def coq_prop_def by auto
lemma dllseg_head_neq_destruct_tail':
  "px \<noteq> py \<Longrightarrow> dllseg x y px py l |-- exp (\<lambda>z. exp (\<lambda>l0. exp (\<lambda>a. \<lceil>py \<noteq> 0\<rceil>\<^sub>p && \<lceil>l = l0 @ [a]\<rceil>\<^sub>p && (((dllseg x py px z l0 \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''data''))) a) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const py (FET_alias ''list'')) ''prev''))) z))))"
  using dllseg_head_neq_destruct_tail_aux[of x y px py l]
  unfolding derivable1_def orp_def andp_def coq_prop_def by auto
lemma dll_zero:
  "x = NULL \<Longrightarrow> dlistrep x prev l |-- (\<lceil>l = []\<rceil>\<^sub>p && emp)"
  by (cases l; simp add: derivable1_def andp_def coq_prop_def)
lemma dll_not_zero:
  "x \<noteq> NULL \<Longrightarrow> dlistrep x prev l |--
    exp (\<lambda>y. exp (\<lambda>a. exp (\<lambda>l0.
      \<lceil>l = a # l0\<rceil>\<^sub>p && ((store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''data''))) a \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''next''))) y) \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''list'')) ''prev''))) prev) \<star>\<^sub>p dlistrep y x l0)))"
  by (cases l; auto simp: derivable1_def andp_def coq_prop_def exp_def)
lemma dllseg_dlistrep:
  "dllseg x y px py l1 \<star>\<^sub>p dlistrep y py l2 |-- dlistrep x px (l1 @ l2)"
proof (induction l1 arbitrary: x y px py)
  case Nil
  then show ?case by (simp add: sep_pure_left derivable1_def andp_def coq_prop_def)
next
  case (Cons a l1)
  have IH: "dllseg u y p py l1 \<star>\<^sub>p dlistrep y py l2 \<subseteq> dlistrep u p (l1 @ l2)" for u y p py
    using Cons.IH unfolding derivable1_def by blast
  show ?case
    by (simp only: dllseg.simps dlistrep.simps append_Cons sep_pure_left sep_exp_left sep_assoc;
      auto simp: derivable1_def andp_def coq_prop_def exp_def
        intro: subsetD[OF sep_subset[OF sep_subset[OF sep_subset[OF IH]]]])
qed
end
end
