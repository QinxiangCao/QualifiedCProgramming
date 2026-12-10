theory EqDec_Test
  imports AUXLib.EqDec
begin

interpretation Z: EqDec Z_eqdec
  by standard (simp add: Z_eqdec_def)

interpretation Fibres: soft_dependent_family
  "\<lambda>b::bool. if b then ({0, 1::int}) else ({2::int})"
  by unfold_locales

lemma fixed_fibre_inj_pair:
  assumes "Fibres.sigma_wf (True, x)" "Fibres.sigma_wf (True, y)"
    "(True, x) = (True, y)"
  shows "x = y"
  apply (rule Z.inj_pair2_eqdec[where
      carrier="\<lambda>b::bool. if b then {0, 1::int} else {2}" and p=True])
  apply (rule assms(1))
  apply (rule assms(2))
  apply (rule assms(3))
  done

lemma invalid_fibre_rejected: "\<not> Fibres.sigma_wf (False, 0)"
  by (simp add: Fibres.sigma_wf_def)

lemma option_decision_contract:
  "eq_dec (EqDec_Operations.option_eqdec Z_eqdec) (Some (x::int)) (Some y)
    \<longleftrightarrow> x = y"
  by (simp add: EqDec_Operations.option_eqdec_def Z_eqdec_def)

lemma fin_guard_contract:
  assumes "fin_wf n i" "fin_wf n j"
  shows "eq_dec fin_eqdec i j \<longleftrightarrow> i = j"
  by (rule fin_eqdec_guarded[OF assms])

lemma vector_guard_contract:
  assumes "vector_wf n xs" "vector_wf n ys"
  shows "eq_dec (EqDec_Operations.vector_eqdec Z_eqdec) xs ys \<longleftrightarrow> xs = ys"
  by (rule Z.vector_eqdec_guarded[OF assms])

definition parity_first_decision :: "int eq_decision" where
  "parity_first_decision = \<lparr>eq_dec = (\<lambda>x y. x mod 2 = y mod 2 \<and> x = y)\<rparr>"

lemma parity_first_decision_valid:
  "eq_decision_valid parity_first_decision"
  by (auto simp: eq_decision_valid_def parity_first_decision_def)

lemma explicit_dictionary_contract:
  "eq_dec parity_first_decision 3 3 \<and> \<not> eq_dec parity_first_decision 3 5"
  by (simp add: parity_first_decision_def)

lemma fixed_fibre_pair_contract:
  assumes "soft_dependent_family.sigma_wf carrier (p, x)"
    "soft_dependent_family.sigma_wf carrier (p, y)"
    "(p, x) = (p, y)"
  shows "x = y"
  using assms by (rule Z.inj_pair2_eqdec)

ML \<open>
  val eqdec_operation_definitions =
    [@{thm EqDec_Operations.equiv_decb_def},
     @{thm EqDec_Operations.option_eqdec_def},
     @{thm EqDec_Operations.vector_eqdec_def}]
  val _ =
    if List.all (fn thm => Thm.nprems_of thm = 0) eqdec_operation_definitions
    then ()
    else error "an EqDec operation definition unexpectedly depends on correctness laws"
\<close>

end
