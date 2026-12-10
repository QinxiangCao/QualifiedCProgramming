theory Representation_Boundaries
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

text \<open>Kernel equations for concrete polymorphic families. These do not
  assert that arbitrary unrelated fixed-type dictionaries form one Rocq
  higher-kinded dictionary. No naturality or additional source law is assumed.\<close>

lemma state_ret_independent_of_bind_result_type:
  "Monad.ret (StateRelBasic.state_rel_monad ::
    ('a,'b,('s,'a) StateRelMonad.M,('s,'b) StateRelMonad.M) Monad) = StateRelMonad.ret"
  by (simp add: StateRelBasic.state_rel_monad_def)

lemma error_ret_independent_of_bind_result_type:
  "Monad.ret (MonadErrBasic.state_rel_monad ::
    ('a,'b,('s,'a) MonadErr.M,('s,'b) MonadErr.M) Monad) = MonadErr.ret"
  by (simp add: MonadErrBasic.state_rel_monad_def)

lemma state_bind_three_distinct_types:
  fixes m :: "(unit,nat) StateRelMonad.M"
    and f :: "nat \<Rightarrow> (unit,bool) StateRelMonad.M"
  shows "Monad.bind StateRelBasic.state_rel_monad m f = StateRelMonad.bind m f"
  by (simp add: StateRelBasic.state_rel_monad_def)

lemma error_bind_three_distinct_types:
  fixes m :: "(unit,nat) MonadErr.M"
    and f :: "nat \<Rightarrow> (unit,bool) MonadErr.M"
  shows "Monad.bind MonadErrBasic.state_rel_monad m f = MonadErr.bind m f"
  by (simp add: MonadErrBasic.state_rel_monad_def)

lemma natural_index_lift_source_equation:
  fixes X :: "nat \<Rightarrow> 'a \<Rightarrow> bool"
  shows "Sets.lift_indexed_union Ex X = (\<lambda>a. \<exists>n::nat. X n a)"
  by (rule ext; simp add: Sets.lift_indexed_union_def)

lemma boolean_index_lift_source_equation:
  fixes X :: "bool \<Rightarrow> 'a \<Rightarrow> bool"
  shows "Sets.lift_indexed_union Ex X = (\<lambda>a. \<exists>b::bool. X b a)"
  by (rule ext; simp add: Sets.lift_indexed_union_def)

lemma wrong_index_operation_observable:
  "Sets.lift_indexed_union Ex (\<lambda>b::bool. \<lambda>_::unit. b) () \<noteq>
   Sets.lift_indexed_union All (\<lambda>b::bool. \<lambda>_::unit. b) ()"
proof -
  have yes: "\<exists>b::bool. b" by (rule exI[where x=True]) simp
  have no: "\<not> (\<forall>b::bool. b)"
    by (rule notI; drule spec[where x=False]; assumption)
  show ?thesis using yes no unfolding Sets.lift_indexed_union_def by blast
qed

ML \<open>
  val facts = [@{thm state_ret_independent_of_bind_result_type},
    @{thm error_ret_independent_of_bind_result_type},
    @{thm state_bind_three_distinct_types}, @{thm error_bind_three_distinct_types},
    @{thm natural_index_lift_source_equation}, @{thm boolean_index_lift_source_equation},
    @{thm wrong_index_operation_observable}];
  val _ = if forall (fn th => Thm.nprems_of th = 0) facts then ()
    else error "Concrete family equation acquired an assumption";
  val _ = if null (Thm_Deps.all_oracles facts) then ()
    else error "Representation boundary check contains an oracle";
\<close>

end
