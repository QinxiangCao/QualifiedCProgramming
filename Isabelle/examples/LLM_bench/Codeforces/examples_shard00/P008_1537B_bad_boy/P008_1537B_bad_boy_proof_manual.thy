theory P008_1537B_bad_boy_proof_manual
  imports P008_1537B_bad_boy_goal P008_1537B_bad_boy_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P008_1537B_bad_boy_goal.P008_1537B_bad_boy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_return_wit_1 [P008_1537B_bad_boy_goal_vc_proofs]: "vc.solver_return_wit_1"
  proof -
  let ?s = "DerivedNamesSig.sepcon FunAssertion.SL.join"
  let ?e = "DerivedNamesSig.emp FunAssertion.SL.is_unit"
  have C: "?s P Q = ?s Q P" for P Q
    unfolding DerivedNamesSig.sepcon_def
    by (blast intro: FunAssertion.SL.join_comm)
  have A: "?s (?s P Q) R = ?s P (?s Q R)" for P Q R
    by (rule FunAssertion.SL.isabelle_sepcon_assoc_eq)
  have L: "?s P (?s Q R) = ?s Q (?s P R)" for P Q R
    by (simp only: A[symmetric] C[of P Q])
  have E: "?s P ?e = P" for P
  proof (rule set_eqI)
    fix h
    have U: "\<exists>u. FunAssertion.SL.is_unit u \<and> FunAssertion.SL.join h u h"
      using FunAssertion.SL.unit_join by blast
    show "h \<in> ?s P ?e \<longleftrightarrow> h \<in> P"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
      using U FunAssertion.SL.unit_spec by blast
  qed
  show ?thesis
    unfolding c_layout_operations_Internal.sizeof_int64
    apply (rule disjI1)
    apply (intro allI impI)
  proof -
    fix start :: "int \<times> int" and n m i j out :: int
    assume H: "1 \<le> n" "n \<le> 1000000000" "1 \<le> m" "m \<le> 1000000000"
      "i = zpair_fst start" "j = zpair_snd start"
      "1 \<le> i" "i \<le> n" "1 \<le> j" "j \<le> m"
    have S: "Spec n m start (1,1) (n,m)"
      by (rule opposite_corners_spec__final_result[OF H(1) H(3)];
          use H in \<open>auto simp: InRoom_def zpair_fst_def zpair_snd_def\<close>)
    show "DerivedNamesSig.derivable1
      (?s (?s (?s (?s (rules.Int64Array.undef_seg out (1 + 1 + 1 + 1) 4)
      (rules.store_int64 (out + 3 * 8) m))
      (rules.store_int64 (out + 2 * 8) n))
      (rules.store_int64 (out + 1 * 8) 1))
      (rules.store_int64 (out + 0 * 8) 1))
      (DerivedNamesSig.exp (\<lambda>p. DerivedNamesSig.exp (\<lambda>q.
      DerivedNamesSig.andp (DerivedNamesSig.coq_prop (Spec n m start p q))
      (rules.Int64Array.full out 4 [zpair_fst p,zpair_snd p,zpair_fst q,zpair_snd q]))))"
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
    proof (intro allI impI)
      fix h
      assume V: "h \<in> ?s (?s (?s (?s (rules.Int64Array.undef_seg out (1 + 1 + 1 + 1) 4)
        (rules.store_int64 (out + 3 * 8) m))
        (rules.store_int64 (out + 2 * 8) n))
        (rules.store_int64 (out + 1 * 8) 1))
        (rules.store_int64 (out + 0 * 8) 1)"
      have W: "h \<in> rules.Int64Array.full out 4 [1,1,n,m]"
        using V
        by (simp add: ArrayLib_Operations_Internal.full_def ArrayLib_Operations_Internal.undef_seg_def
          SimpleC_Store_Operations.store_array_def StoreInt64AsElement_Internal.storeA_def
          c_layout_operations_Internal.sizeof_int64
          DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def A C L E)
      show "h \<in> {h. \<exists>p. h \<in> {h. \<exists>q. h \<in>
        DerivedNamesSig.andp (DerivedNamesSig.coq_prop (Spec n m start p q))
        (rules.Int64Array.full out 4 [zpair_fst p,zpair_snd p,zpair_fst q,zpair_snd q])}}"
        using S W unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        by (auto simp: zpair_fst_def zpair_snd_def intro!: exI[of _ "(1,1)"] exI[of _ "(n,m)"])
    qed
  qed
qed

end

end
