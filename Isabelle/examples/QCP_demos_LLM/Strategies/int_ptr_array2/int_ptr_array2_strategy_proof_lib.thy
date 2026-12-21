theory int_ptr_array2_strategy_proof_lib imports int_ptr_array2_strategy_goal begin

lemma emp_left__ptr_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) P = P"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis
proof (rule set_eqI, rule iffI)
  fix m assume "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) P"
  then obtain e p where U: "u e" and J: "j e p m" and P: "p \<in> P"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
  have "p=m" by (rule R.unit_spec[OF U R.join_comm[OF J]])
  with P show "m \<in> P" by simp
next
  fix m assume P: "m \<in> P"
  obtain e where U: "u e" and J: "j m e m" using R.unit_join[of m] by blast
  show "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.emp u) P"
    unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def using U R.join_comm[OF J] P by blast
qed
qed

lemma sep_swap__ptr_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j A B) C =
    DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j C B) A"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis
proof (rule set_eqI, rule iffI)
  fix m assume "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j A B) C"
  then obtain a b c ab where J: "j a b ab" "j ab c m"
    and M: "a \<in> A" "b \<in> B" "c \<in> C" unfolding DerivedNamesSig.sepcon_def by blast
  obtain bc where K: "j b c bc" "j a bc m" using R.join_assoc[OF J(1) J(2)] by blast
  show "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j C B) A"
    unfolding DerivedNamesSig.sepcon_def using R.join_comm[OF K(1)] R.join_comm[OF K(2)] M by blast
next
  fix m assume "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j C B) A"
  then obtain c b a cb where J: "j c b cb" "j cb a m"
    and M: "a \<in> A" "b \<in> B" "c \<in> C" unfolding DerivedNamesSig.sepcon_def by blast
  obtain ba where K: "j b a ba" "j c ba m" using R.join_assoc[OF J(1) J(2)] by blast
  show "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j A B) C"
    unfolding DerivedNamesSig.sepcon_def using R.join_comm[OF K(1)] R.join_comm[OF K(2)] M by blast
qed
qed

lemma saved_value__ptr_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u" and M: "m \<in> P t"
  shows "m \<in> DerivedNamesSig.allp (\<lambda>v. DerivedNamesSig.wand j
    {a. v=t \<and> u a} (P v))"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis
    unfolding DerivedNamesSig.allp_def DerivedNamesSig.wand_def
    apply (simp only: mem_Collect_eq UNIV_I simp_thms)
  proof (intro allI impI)
    fix v a b
    assume J: "j m a b" and V: "v=t \<and> u a"
    have E: "m=b" by (rule R.unit_spec[OF V[THEN conjunct2] J])
    show "b \<in> P v" using M E V by simp
  qed
qed

lemma emp_wand__ptr_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
  shows "DerivedNamesSig.emp u \<subseteq> DerivedNamesSig.wand j (DerivedNamesSig.emp u) (DerivedNamesSig.emp u)"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  show ?thesis unfolding DerivedNamesSig.wand_def DerivedNamesSig.emp_def using R.unit_spec by blast
qed

lemma read_ramify__ptr_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u"
    and M: "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j (P t) Q) S"
  shows "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j S Q)
    (DerivedNamesSig.allp (\<lambda>v. DerivedNamesSig.wand j
      {a. v=t \<and> u a} (P v)))"
proof -
  have "m \<in> DerivedNamesSig.sepcon j (DerivedNamesSig.sepcon j S Q) (P t)"
    using M sep_swap__ptr_rows[OF PR, of "P t" Q S] by simp
  then obtain a b where J: "j a b m" and A: "a \<in> DerivedNamesSig.sepcon j S Q" and B: "b \<in> P t"
    unfolding DerivedNamesSig.sepcon_def by blast
  have W: "b \<in> DerivedNamesSig.allp (\<lambda>v. DerivedNamesSig.wand j
      {a. v=t \<and> u a} (P v))"
    by (rule saved_value__ptr_rows[where P=P and t=t and m=b, OF PR B])
  show ?thesis using J A W unfolding DerivedNamesSig.sepcon_def by blast
qed

lemma frame_unit_wand__ptr_rows:
  fixes j :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool" and u :: "'m \<Rightarrow> bool"
  assumes PR: "PrimitiveRuleSig j u" and M: "m \<in> P"
  shows "m \<in> DerivedNamesSig.sepcon j P (DerivedNamesSig.wand j (DerivedNamesSig.emp u) (DerivedNamesSig.emp u))"
proof -
  interpret R: PrimitiveRuleSig j u by fact
  obtain e where E: "u e" and J: "j m e m" using R.unit_join[of m] by blast
  have W: "e \<in> DerivedNamesSig.wand j (DerivedNamesSig.emp u) (DerivedNamesSig.emp u)"
    using emp_wand__ptr_rows[OF PR] E unfolding DerivedNamesSig.emp_def by blast
  show ?thesis using J M W unfolding DerivedNamesSig.sepcon_def by blast
qed

text \<open>Historical strategies removed from the current source interface.
Their full original propositions and proofs remain available as unregistered helpers.\<close>

context int_ptr_array2_strategy_goal.int_ptr_array2_strategy_goal_Operations
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: int_ptr_array2_strategy_goal.int_ptr_array2_strategy_goal_Operations by unfold_locales
unbundle qcp_sac
unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma legacy_int_ptr_array2_strategy5__retired:
  "(\<forall> sp si::int. \<forall> srows::((int list) list). \<forall> srow_x5f_ptr sn::int.
      ((TT &&
       (emp **
        ((IntPtrArray2.missing_i (sp) (sn) (si) (srow_x5f_ptr) (srows))))) |--
      ((TT && (emp)) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((IntPtrArray2.missing_i (sp) (sn) (si) (srow_x5f_ptr) (srows)))))))))"
  proof -
  have E: "\<And>P. DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
  proof (rule set_eqI)
    fix P x
    show "x \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit) P \<longleftrightarrow> x \<in> P"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
      using FunAssertion.SL.unit_join[rule_format, of x]
      by (auto dest: FunAssertion.SL.join_comm
          FunAssertion.SL.unit_spec)
  qed
  show ?thesis
    unfolding DerivedNamesSig.truep_def DerivedNamesSig.andp_def
      DerivedNamesSig.derivable1_def
    by (simp only: UNIV_I simp_thms Collect_mem_eq E;
        auto simp: DerivedNamesSig.wand_def DerivedNamesSig.emp_def
          dest: FunAssertion.SL.unit_spec)
qed

lemma legacy_int_ptr_array2_strategy2__retired:
  "(\<forall> si sn::int. \<forall> srows::((int list) list). \<forall> srow_x5f_ptr sp::int. \<forall> s_x5f__x5f_default_x5f_app1_x5f_Z::(int list).
      ((TT &&
        (\<lceil>(0 <= si)\<rceil>\<^sub>p) &&
        (\<lceil>(si < sn)\<rceil>\<^sub>p) &&
       (emp **
        ((IntPtrArray2.missing_i (sp) (sn) (si) (srow_x5f_ptr) (srows))) **
        ((IntArray.full (srow_x5f_ptr) ((Zlength ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))) :: int)) ((Znth (si) (srows) (s_x5f__x5f_default_x5f_app1_x5f_Z))))) **
        ((poly_store FET_ptr ((sp + (si * sizeof(PTR)))) (srow_x5f_ptr))))) |--
      ((TT && (emp **
        ((IntPtrArray2.full (sp) (sn) (srows))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  have size_ptr: "sizeof(PTR) = int Arch32.ptr_size"
    by (simp add: sizeof_front_end_type_with_env_def SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance_def
        ArchDefaultCEnv.CEnvInstance_def)
  show ?thesis
    unfolding size_ptr
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      emp_left__ptr_rows[OF PR]
    apply (intro allI impI)
    subgoal premises H for i n rows r p d w
  proof -
    have B: "0 \<le> i" "i < n" using H by (auto split: if_splits)
    note M = rules.IntPtrArray2.missing_i_merge_to_full[of i n p r "Znth i rows d" rows, OF B]
    note SW = sep_swap__ptr_rows[OF PR]
    note FW = frame_unit_wand__ptr_rows[OF PR]
    show ?thesis using H B M
      unfolding DerivedNamesSig.derivable1_def
      by (fastforce intro: FW simp: SW replace_Znth_Znth
        DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        StorePtrAsElement_Internal.cell_def StorePtrAsElement_Internal.sizeA_def
        DerivedPred_Operations_Internal.poly_store_def
        Arch32.ptr_size_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done
qed

end

end
