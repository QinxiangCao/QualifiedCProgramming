theory CommonAssertion_Rules imports "Unifysl.Facade" begin

text \<open>Proof-only bridges. No source declaration is mapped primarily here.\<close>
named_theorems common_sep_assoc
named_theorems common_sep_emp
named_theorems common_sep_comm
named_theorems common_sep_swap
named_theorems common_cancel_emp
named_theorems common_wand_emp

lemma qcp_application_forward:
  "DerivedNamesSig.logic_equiv P Q \<Longrightarrow> DerivedNamesSig.derivable1 P Q"
  unfolding DerivedNamesSig.logic_equiv_def by (rule conjunct1)

ML \<open>
structure CommonAssertion_Application =
struct
  fun forward ctxt fact =
    let
      val th = Object_Logic.rulify ctxt fact;
      val conclusion = HOLogic.dest_Trueprop (Thm.concl_of th);
    in
      (case Term.head_of conclusion of
        Const (name, _) =>
          if name = @{const_name DerivedNamesSig.logic_equiv}
          then SOME (th RS @{thm qcp_application_forward})
          else if name = @{const_name DerivedNamesSig.derivable1} then SOME th
          else NONE
      | _ => NONE)
    end handle TERM _ => NONE;

  (* Reconstruct source cut contexts, without solving any obligation. *)
  fun cuts ctxt rule =
    let
      val ((_, [frozen]), inner) = Variable.import true [rule] ctxt;
      val premises = Thm.prems_of frozen;
      val _ = if null premises then raise THM ("missing application residual", 0, [rule]) else ();
      val obligations = map_index (fn (i, p) => Logic.list_implies (take i premises, p)) premises;
      val goals = map (Thm.cterm_of inner) (rev obligations);
      val assumptions = rev (map Thm.assume goals);
      fun collect next known = known @ [fold (fn p => fn th => Thm.implies_elim th p) known next];
      val evidence = fold collect assumptions [];
      val result = fold (fn p => fn th => Thm.implies_elim th p) evidence frozen;
    in singleton (Variable.export inner ctxt) (fold_rev Thm.implies_intr goals result) end;

  fun pure_forward allow_equiv require_closed ctxt fact =
    let
      val th = Object_Logic.rulify ctxt fact;
      val root = Term.head_of (HOLogic.dest_Trueprop (Thm.concl_of th));
      val is_equiv = (case root of Const (n, _) => n = @{const_name DerivedNamesSig.logic_equiv} | _ => false);
      val closed = Thm.nprems_of th = 0 andalso null (Term.add_vars (Thm.prop_of th) []);
    in
      if (is_equiv andalso not allow_equiv) orelse (require_closed andalso not closed) then NONE
      else (case forward ctxt th of
        SOME result => (case strip_comb (HOLogic.dest_Trueprop (Thm.concl_of result)) of
          (_, [_, Const (n, _) $ _]) =>
            if n = @{const_name DerivedNamesSig.coq_prop} then SOME result else NONE
        | _ => NONE)
      | NONE => NONE)
    end handle TERM _ => NONE;

  fun apply_checked prepare templates ctxt [fact] =
        (case prepare ctxt fact of
          NONE => no_tac
        | SOME th => FIRST (map (fn template =>
            resolve_tac ctxt [cuts ctxt (template OF [th])] 1) templates))
    | apply_checked _ _ _ _ = no_tac;
  val apply = apply_checked forward;
end
\<close>

lemma qcp_application_left:
  "DerivedNamesSig.derivable1 P Q \<Longrightarrow>
   DerivedNamesSig.derivable1 Q S \<Longrightarrow> DerivedNamesSig.derivable1 P S"
  unfolding DerivedNamesSig.derivable1_def by blast

lemma qcp_application_left_frame:
  "DerivedNamesSig.derivable1 P Q \<Longrightarrow>
   DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J Q S) T \<Longrightarrow>
   DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J P S) T"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast

lemma qcp_application_right:
  "DerivedNamesSig.derivable1 P Q \<Longrightarrow>
   DerivedNamesSig.derivable1 S P \<Longrightarrow> DerivedNamesSig.derivable1 S Q"
  unfolding DerivedNamesSig.derivable1_def by blast

lemma qcp_application_right_frame:
  "DerivedNamesSig.derivable1 P Q \<Longrightarrow>
   DerivedNamesSig.derivable1 T (DerivedNamesSig.sepcon J P S) \<Longrightarrow>
   DerivedNamesSig.derivable1 T (DerivedNamesSig.sepcon J Q S)"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast

lemma qcp_application_right_and:
  "DerivedNamesSig.derivable1 P Q \<Longrightarrow>
   DerivedNamesSig.derivable1 T (DerivedNamesSig.andp P S) \<Longrightarrow>
   DerivedNamesSig.derivable1 T (DerivedNamesSig.andp Q S)"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast

method_setup qcp_application_left = \<open>
  (Scan.lift (Args.$$$ "rule" -- Args.colon) |-- Attrib.thms) >>
    (fn rules => fn ctxt => SIMPLE_METHOD (CommonAssertion_Application.apply
      [@{thm qcp_application_left}, @{thm qcp_application_left_frame}] ctxt rules))
\<close>
method_setup qcp_application_right = \<open>
  (Scan.lift (Args.$$$ "rule" -- Args.colon) |-- Attrib.thms) >>
    (fn rules => fn ctxt => SIMPLE_METHOD (CommonAssertion_Application.apply
      [@{thm qcp_application_right}, @{thm qcp_application_right_frame},
       @{thm qcp_application_right_and}] ctxt rules))
\<close>

lemma qcp_application_prop:
  "DerivedNamesSig.derivable1 P (DerivedNamesSig.coq_prop B) \<Longrightarrow>
   DerivedNamesSig.derivable1 (DerivedNamesSig.andp (DerivedNamesSig.coq_prop B) P) R \<Longrightarrow>
   DerivedNamesSig.derivable1 P R"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by blast

method_setup qcp_application_prop = \<open>
  (Scan.lift (Args.$$$ "rule" -- Args.colon) |-- Attrib.thms) >>
    (fn rules => fn ctxt => SIMPLE_METHOD (CommonAssertion_Application.apply_checked
      (CommonAssertion_Application.pure_forward false false) [@{thm qcp_application_prop}] ctxt rules))
\<close>
method_setup qcp_application_prop_explicit = \<open>
  (Scan.lift (Args.$$$ "rule" -- Args.colon) |-- Attrib.thms) >>
    (fn rules => fn ctxt => SIMPLE_METHOD (CommonAssertion_Application.apply_checked
      (CommonAssertion_Application.pure_forward true true) [@{thm qcp_application_prop}] ctxt rules))
\<close>

lemma qcp_tt_left:
  "DerivedNamesSig.andp DerivedNamesSig.truep P = P"
  by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.truep_def)
lemma qcp_tt_right:
  "DerivedNamesSig.andp P DerivedNamesSig.truep = P"
  by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.truep_def)
lemma qcp_and_assoc:
  "DerivedNamesSig.andp (DerivedNamesSig.andp P Q) R =
    DerivedNamesSig.andp P (DerivedNamesSig.andp Q R)"
  by (auto simp: DerivedNamesSig.andp_def)
lemma qcp_and_comm:
  "DerivedNamesSig.andp P Q = DerivedNamesSig.andp Q P"
  by (auto simp: DerivedNamesSig.andp_def)
lemma qcp_and_swap:
  "DerivedNamesSig.andp P (DerivedNamesSig.andp Q R) =
    DerivedNamesSig.andp Q (DerivedNamesSig.andp P R)"
  by (auto simp: DerivedNamesSig.andp_def)
lemma qcp_pure_sep_left:
  "DerivedNamesSig.sepcon J (DerivedNamesSig.andp (DerivedNamesSig.coq_prop B) P) Q =
    DerivedNamesSig.andp (DerivedNamesSig.coq_prop B) (DerivedNamesSig.sepcon J P Q)"
  by (auto simp: DerivedNamesSig.sepcon_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
lemma qcp_pure_sep_right:
  "DerivedNamesSig.sepcon J P (DerivedNamesSig.andp (DerivedNamesSig.coq_prop B) Q) =
    DerivedNamesSig.sepcon J (DerivedNamesSig.andp (DerivedNamesSig.coq_prop B) P) Q"
  by (auto simp: DerivedNamesSig.sepcon_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
lemma qcp_sep_pure:
  "DerivedNamesSig.sepcon J P (DerivedNamesSig.coq_prop B) =
    DerivedNamesSig.andp (DerivedNamesSig.coq_prop B) (DerivedNamesSig.sepcon J P DerivedNamesSig.truep)"
  by (auto simp: DerivedNamesSig.sepcon_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
lemma qcp_or_sep_left:
  "DerivedNamesSig.sepcon J (DerivedNamesSig.orp P Q) R =
    DerivedNamesSig.orp (DerivedNamesSig.sepcon J P R) (DerivedNamesSig.sepcon J Q R)"
  by (auto simp: DerivedNamesSig.sepcon_def DerivedNamesSig.orp_def)
lemma qcp_or_sep_right:
  "DerivedNamesSig.sepcon J P (DerivedNamesSig.orp Q R) =
    DerivedNamesSig.orp (DerivedNamesSig.sepcon J P Q) (DerivedNamesSig.sepcon J P R)"
  by (auto simp: DerivedNamesSig.sepcon_def DerivedNamesSig.orp_def)
lemma qcp_exp_and:
  "DerivedNamesSig.andp (DerivedNamesSig.exp P) Q =
    DerivedNamesSig.exp (\<lambda>x. DerivedNamesSig.andp (P x) Q)"
  by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.exp_def)
lemma qcp_exp_sep:
  "DerivedNamesSig.sepcon J (DerivedNamesSig.exp P) Q =
    DerivedNamesSig.exp (\<lambda>x. DerivedNamesSig.sepcon J (P x) Q)"
  by (auto simp: DerivedNamesSig.sepcon_def DerivedNamesSig.exp_def)

lemma qcp_exists_right:
  "DerivedNamesSig.derivable1 P (Q witness) \<Longrightarrow>
    DerivedNamesSig.derivable1 P (DerivedNamesSig.exp Q)"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def)
lemma qcp_exists_left:
  "(\<And>x. DerivedNamesSig.derivable1 (P x) Q) \<Longrightarrow>
    DerivedNamesSig.derivable1 (DerivedNamesSig.exp P) Q"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def)
lemma qcp_forall_left:
  "DerivedNamesSig.derivable1 (P witness) Q \<Longrightarrow>
    DerivedNamesSig.derivable1 (DerivedNamesSig.allp P) Q"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.allp_def)
lemma qcp_forall_right:
  "(\<And>x. DerivedNamesSig.derivable1 P (Q x)) \<Longrightarrow>
    DerivedNamesSig.derivable1 P (DerivedNamesSig.allp Q)"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.allp_def)
lemma qcp_pure_intro:
  "(P \<Longrightarrow> DerivedNamesSig.derivable1 Q R) \<Longrightarrow>
    DerivedNamesSig.derivable1 (DerivedNamesSig.andp (DerivedNamesSig.coq_prop P) Q) R"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
lemma qcp_and_mono:
  "DerivedNamesSig.derivable1 A B \<Longrightarrow> DerivedNamesSig.derivable1 C D \<Longrightarrow>
   DerivedNamesSig.derivable1 (DerivedNamesSig.andp A C) (DerivedNamesSig.andp B D)"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def)
lemma qcp_and_split:
  "DerivedNamesSig.derivable1 P A \<Longrightarrow> DerivedNamesSig.derivable1 P B \<Longrightarrow>
   DerivedNamesSig.derivable1 P (DerivedNamesSig.andp A B)"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def)
lemma qcp_and_elim_left:
  "DerivedNamesSig.derivable1 (DerivedNamesSig.andp P Q) P"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def)
lemma qcp_and_elim_right:
  "DerivedNamesSig.derivable1 (DerivedNamesSig.andp P Q) Q"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def)
lemma qcp_pure_right:
  "DerivedNamesSig.derivable1 R Q \<Longrightarrow> P \<Longrightarrow>
   DerivedNamesSig.derivable1 R (DerivedNamesSig.andp (DerivedNamesSig.coq_prop P) Q)"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
lemma qcp_pure_imply:
  "(P \<longrightarrow> Q) \<Longrightarrow> DerivedNamesSig.derivable1 (DerivedNamesSig.coq_prop P) (DerivedNamesSig.coq_prop Q)"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
lemma qcp_pure_goal:
  "P \<Longrightarrow> DerivedNamesSig.derivable1 Q (DerivedNamesSig.coq_prop P)"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
lemma qcp_pure_antecedent:
  "(P \<Longrightarrow> DerivedNamesSig.derivable1 DerivedNamesSig.truep Q) \<Longrightarrow>
   DerivedNamesSig.derivable1 (DerivedNamesSig.coq_prop P) Q"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
lemma qcp_true_goal: "DerivedNamesSig.derivable1 Q DerivedNamesSig.truep"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.truep_def)
lemma qcp_false_goal: "DerivedNamesSig.derivable1 (DerivedNamesSig.coq_prop False) Q"
  by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)

context LogicTheoremSig
begin
lemma qcp_wand_emp[common_wand_emp]: "(emp -\<star>\<^sub>p emp) = emp"
proof -
  have forward: "emp |-- (emp -\<star>\<^sub>p emp)"
    using derivable1s_wand_sepcon_adjoint derivable1_sepcon_emp_l by blast
  have backward: "(emp -\<star>\<^sub>p emp) |-- emp"
    using derivable1_sepcon_emp_r derivable1_wand_elim1 derivable1_trans by blast
  show ?thesis using forward backward unfolding derivable1_def by blast
qed
lemma qcp_cancel_emp[common_cancel_emp]:
  "emp |-- Q \<Longrightarrow> P |-- (P \<star>\<^sub>p Q)"
  using derivable1_sepcon_emp_r derivable1_sepcon_mono derivable1_refl derivable1_trans by blast
lemma qcp_sep_assoc[common_sep_assoc]:
  "((P \<star>\<^sub>p Q) \<star>\<^sub>p R) = (P \<star>\<^sub>p (Q \<star>\<^sub>p R))"
  using logic_equiv_sepcon_assoc[of P Q R]
  unfolding logic_equiv_def derivable1_def by blast
lemma qcp_sep_emp_right[common_sep_emp]: "(P \<star>\<^sub>p emp) = P"
  using logic_equiv_sepcon_emp[of P]
  unfolding logic_equiv_def derivable1_def by blast
lemma qcp_sep_emp_left[common_sep_emp]: "(emp \<star>\<^sub>p P) = P"
  using logic_equiv_sepcon_emp[of P] logic_equiv_sepcon_comm[of emp P]
  unfolding logic_equiv_def derivable1_def by blast
lemma qcp_sep_comm[common_sep_comm]: "(P \<star>\<^sub>p Q) = (Q \<star>\<^sub>p P)"
  using logic_equiv_sepcon_comm[of P Q]
  unfolding logic_equiv_def derivable1_def by blast
lemma qcp_sep_swap[common_sep_swap]:
  "(P \<star>\<^sub>p (Q \<star>\<^sub>p R)) = (Q \<star>\<^sub>p (P \<star>\<^sub>p R))"
  by (metis qcp_sep_assoc qcp_sep_comm)
end

end
