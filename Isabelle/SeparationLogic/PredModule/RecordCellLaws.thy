theory RecordCellLaws
  imports "SimpleC_SL.StoreAux"
begin

context StoreLibSig_Internal
begin

lemma record_emp_to_align: "emp |-- store_align_n 0"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume "w \<in> emp"
  moreover have "interval_list 0 0 addr_max_unsigned []"
    by (rule interval_list_nil)
  ultimately show "w \<in> store_align_n 0"
    unfolding store_align_n_def addr_max_unsigned_def ptr_size_def ptr_align_def
      exp_def andp_def coq_prop_def
    by (auto intro!: exI[where x="[]"])
qed

lemma record_sepcon_to_align:
  assumes "P |-- store_align_n n" and "Q |-- store_align_n m"
  shows "P \<star>\<^sub>p Q |-- store_align_n (n + m)"
  by (rule derivable1_trans[OF derivable1_sepcon_mono[OF assms] store_align_merge])

lemma record_pure_to_align:
  assumes "P |-- store_align_n n"
  shows "\<lceil>b\<rceil>\<^sub>p && P |-- store_align_n n"
  using assms unfolding derivable1_def andp_def coq_prop_def by blast

lemma record_to_existential:
  assumes "P |-- Q v"
  shows "P |-- exp Q"
  using assms unfolding derivable1_def exp_def by blast

lemma record_existential_to_align:
  assumes "\<And>v. Q v |-- store_align_n n"
  shows "exp Q |-- store_align_n n"
  using assms unfolding derivable1_def exp_def by blast

end

end
