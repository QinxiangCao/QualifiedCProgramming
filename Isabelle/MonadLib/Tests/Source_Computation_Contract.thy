theory Source_Computation_Contract
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

text \<open>General source equations: these are semantic proof checks, distinct
  from declaration-name coverage and the typed-receipt structural checker.\<close>

lemma state_bind_source_equation:
  "StateRelMonad.bind c f s b t \<longleftrightarrow> (\<exists>a mid. c s a mid \<and> f a mid b t)"
  by (simp add: StateRelMonad.bind_def)
lemma state_ret_source_equation:
  "StateRelMonad.ret a s b t \<longleftrightarrow> b=a \<and> s=t"
  by (simp add: StateRelMonad.ret_def)
lemma error_bind_normal_source_equation:
  "MonadErr.nrm (MonadErr.bind c f) s b t \<longleftrightarrow>
    (\<exists>a mid. MonadErr.nrm c s a mid \<and> MonadErr.nrm (f a) mid b t)"
  by (simp add: MonadErr.bind_def MonadErr.nrm_nrm_def)
lemma error_bind_error_source_equation:
  "MonadErr.err (MonadErr.bind c f) s \<longleftrightarrow>
    MonadErr.err c s \<or> (\<exists>a mid. MonadErr.nrm c s a mid \<and> MonadErr.err (f a) mid)"
  by (simp add: MonadErr.bind_def MonadErr.nrm_err_def)
lemma error_test_assert_source_equations:
  "MonadErr.nrm (MonadErrBasic.testPure B) s () t \<longleftrightarrow> s=t \<and> B"
  "\<not> MonadErr.err (MonadErrBasic.testPure B) s"
  "MonadErr.nrm (MonadErrBasic.assert B) s () t \<longleftrightarrow> s=t \<and> B"
  "MonadErr.err (MonadErrBasic.assert B) s \<longleftrightarrow> \<not> B"
  by (simp_all add: MonadErrBasic.testPure_def MonadErrBasic.assert_def)
lemma independent_choice_fields:
  "MonadErr.nrm (MonadErrBasic.choice c d) s a t \<longleftrightarrow> MonadErr.nrm c s a t \<or> MonadErr.nrm d s a t"
  "MonadErr.err (MonadErrBasic.choice c d) s \<longleftrightarrow> MonadErr.err c s \<or> MonadErr.err d s"
  by (simp_all add: MonadErrBasic.choice_def)


lemma state_Rec_consumes_arbitrary_operations:
  "SetsFixedpoints_Operations.Rec initial U F = U (\<lambda>n. (F ^^ n) initial)"
  by (simp add: SetsFixedpoints_Operations.Rec_def HOL_Sets_Model.Lfix_data_equation)
lemma error_Rec_consumes_FP_operations:
  "OmegaFix_Operations.Rec OL BT F = BourbakiWitt.OmegaLub.omega_lub OL
    (\<lambda>n. (F ^^ n) (BourbakiWitt.Bot.bot BT))"
  by (simp add: OmegaFix_Operations.Rec_def OmegaFix_Operations.BW_fix_def)

definition first_bool_union :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "first_bool_union T = T 0"

definition first_bool_omega :: "bool OmegaLub" where
  "first_bool_omega = \<lparr>omega_lub = (\<lambda>T. T 0)\<rparr>"

definition false_bool_bot :: "bool Bot" where
  "false_bool_bot = \<lparr>BourbakiWitt.Bot.bot = False\<rparr>"

definition true_bool_bot :: "bool Bot" where
  "true_bool_bot = \<lparr>BourbakiWitt.Bot.bot = True\<rparr>"

lemma state_Rec_instances_remain_distinct:
  "SetsFixedpoints_Operations.Rec False first_bool_union id = False"
  "SetsFixedpoints_Operations.Rec True first_bool_union id = True"
  by (simp_all add: SetsFixedpoints_Operations.Rec_def
      SetsFixedpoints_Operations.Lfix_def first_bool_union_def)

lemma error_Rec_instances_remain_distinct:
  "OmegaFix_Operations.Rec first_bool_omega false_bool_bot id = False"
  "OmegaFix_Operations.Rec first_bool_omega true_bool_bot id = True"
  by (simp_all add: OmegaFix_Operations.Rec_def OmegaFix_Operations.BW_fix_def
      first_bool_omega_def false_bool_bot_def true_bool_bot_def)

definition bool_forward_order :: "bool Order" where
  "bool_forward_order = \<lparr>order_rel = (\<longrightarrow>)\<rparr>"

definition bool_reverse_order :: "bool Order" where
  "bool_reverse_order = \<lparr>order_rel = (\<lambda>x y. y \<longrightarrow> x)\<rparr>"

definition bool_step :: "nat \<Rightarrow> bool" where
  "bool_step n \<longleftrightarrow> n > 0"

lemma order_instances_remain_distinct:
  "MonadErr_Order_Operations.increasing bool_forward_order bool_step"
  "\<not> MonadErr_Order_Operations.increasing bool_reverse_order bool_step"
  by (auto simp: MonadErr_Order_Operations.increasing_def
      Order_Operations.seq_mono_def bool_forward_order_def
      bool_reverse_order_def bool_step_def)

ML \<open>
  val monad_operation_definitions =
    [@{thm SetsFixedpoints_Operations.Rec_def},
     @{thm SetsFixedpoints_Operations.increasing_def},
     @{thm Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def]},
     @{thm Set_Fixpoint_Operations.continuous_def},
     @{thm Set_Fixpoint_Operations.mono_cont_def},
     @{thm OmegaFix_Operations.Rec_def},
     @{thm MonadErr_Order_Operations.increasing_def},
     @{thm MonadErr_Mono_Operations.mono_def[unfolded Proper_def respectful_def]},
     @{thm MonadErr_Continuous_Operations.continuous_def},
     @{thm MonadErr_MonoCont_Operations.mono_cont_def}]
  val _ =
    if List.all (fn thm => Thm.nprems_of thm = 0) monad_operation_definitions
    then ()
    else error "a MonadLib operation definition unexpectedly depends on laws"
\<close>

lemma state_Hoare_source_equation:
  "StateRelHoare.Hoare P c Q \<longleftrightarrow> (\<forall>s a t. P s \<longrightarrow> c s a t \<longrightarrow> Q a t)"
  by (simp add: StateRelHoare.Hoare_def)
lemma error_Hoare_source_equation:
  "MonadErrHoare.Hoare P c Q \<longleftrightarrow>
    (\<forall>a s t. P s \<longrightarrow> MonadErr.nrm c s a t \<longrightarrow> Q a t) \<and>
    (\<forall>s. P s \<longrightarrow> \<not> MonadErr.err c s)"
  by (simp add: MonadErrHoare.Hoare_def)
lemma error_wp_remains_liberal:
  "MonadErrHoare.weakestpre c Q s \<longleftrightarrow>
    \<not> MonadErr.err c s \<and> (\<forall>a t. MonadErr.nrm c s a t \<longrightarrow> Q a t)"
  by (simp add: MonadErrHoare.weakestpre_def)
lemma state_safeExec_existence:
  "safeexec_lib.safeExec P c X \<longleftrightarrow>
    (\<exists>s. P s \<and> (\<forall>a t. c s a t \<longrightarrow> X a t))"
  by (simp add: safeexec_lib.safeExec_def safeexec_lib.safe_def StateRelHoare.weakestpre_def)
lemma error_safeExec_existence:
  "monadesafe_lib.safeExec P c X \<longleftrightarrow>
    (\<exists>s. P s \<and> \<not> MonadErr.err c s \<and> (\<forall>a t. MonadErr.nrm c s a t \<longrightarrow> X a t))"
  by (simp add: monadesafe_lib.safeExec_def monadesafe_lib.safe_def MonadErrHoare.weakestpre_def)
lemma angelic_error_semantics_has_only_normal_witness:
  "MonadErrHoare.valid_angelic_triple P c Q \<longleftrightarrow>
    (\<forall>s. P s \<longrightarrow> (\<exists>a t. MonadErr.nrm c s a t \<and> Q a t))"
  by (simp add: MonadErrHoare.valid_angelic_triple_def)

lemma state_local_values_are_guarded:
  "StateRelHoare.monad_sat_funcspec m fs \<longleftrightarrow>
    (\<forall>a v. v \<in> StateRelHoare.mFS_lv fs \<longrightarrow>
      StateRelHoare.Hoare (StateRelHoare.mFS_pre fs a v) (m a) (StateRelHoare.mFS_Post fs a v))"
  by (simp add: StateRelHoare.monad_sat_funcspec_def Ball_def)
lemma error_local_values_are_guarded:
  "MonadErrHoare.monad_sat_funcspec m fs \<longleftrightarrow>
    (\<forall>a v. v \<in> MonadErrHoare.mFS_lv fs \<longrightarrow>
      MonadErrHoare.Hoare (MonadErrHoare.mFS_pre fs a v) (m a) (MonadErrHoare.mFS_Post fs a v))"
  by (simp add: MonadErrHoare.monad_sat_funcspec_def Ball_def)

end
