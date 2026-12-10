theory MonadErrBasic
  imports MonadLib.Monad FP.BourbakiWitt
begin

unbundle proper_relation_syntax


locale MonadErr

text \<open>The source module has a locale for its operations. Its record
  is a static HOL declaration and retains the same global type namespace.\<close>
setup \<open>Sign.add_path "MonadErr"\<close>

record ('s,'a) M =
  nrm :: "'s \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool"
  err :: "'s \<Rightarrow> bool"

setup \<open>Sign.parent_path\<close>

context MonadErr
begin

abbreviation Build_M where
  "Build_M normal error \<equiv> \<lparr>M.nrm=normal, M.err=error\<rparr>"

abbreviation nrm :: "('s,'a) M \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool" where
  "nrm \<equiv> M.nrm"
abbreviation err :: "('s,'a) M \<Rightarrow> 's \<Rightarrow> bool" where
  "err \<equiv> M.err"

definition ret :: "'a \<Rightarrow> ('s,'a) M" where
  "ret a = \<lparr>M.nrm = (\<lambda>s1 r s2. r=a \<and> s2=s1), M.err = (\<lambda>_. False)\<rparr>"

definition nrm_err :: "('s \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow>
  ('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> bool" where
  "nrm_err f g = (\<lambda>s1. \<exists>a s0. f s1 a s0 \<and> g a s0)"

definition nrm_nrm :: "('s \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow>
  ('a \<Rightarrow> 's \<Rightarrow> 'b \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow>
  's \<Rightarrow> 'b \<Rightarrow> 's \<Rightarrow> bool" where
  "nrm_nrm f g = (\<lambda>s1 b s2. \<exists>a s0. f s1 a s0 \<and> g a s0 b s2)"

definition bind :: "('s,'a) M \<Rightarrow> ('a \<Rightarrow> ('s,'b) M) \<Rightarrow> ('s,'b) M" where
  "bind m f = \<lparr>M.nrm = nrm_nrm (nrm m) (\<lambda>a. nrm (f a)),
    M.err = (\<lambda>s. err m s \<or> nrm_err (nrm m) (\<lambda>a. err (f a)) s)\<rparr>"
end

definition state_rel_monad :: "('a,'b,('s,'a) MonadErr.M,('s,'b) MonadErr.M) Monad" where
  "state_rel_monad = \<lparr>Monad.bind = MonadErr.bind, Monad.ret = MonadErr.ret\<rparr>"

type_synonym ('s,'a) program = "('s,'a) MonadErr.M"
type_synonym 'a MONAD = "(unit,'a) program"

context OmegaFix_Operations
begin

definition Rec :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "Rec F = BW_fix F"

end

lemmas [monad_unfold] = MonadErr.bind_def MonadErr.ret_def state_rel_monad_def

lemma dictionary_bind_evaluation: "Monad.bind state_rel_monad = MonadErr.bind"
  by (simp add: state_rel_monad_def)

lemma dictionary_ret_evaluation:
  "Monad.ret (state_rel_monad :: ('a,'a,('s,'a) program,('s,'a) program) Monad) = MonadErr.ret"
  by (simp add: state_rel_monad_def)

type_synonym 's step = "'s \<Rightarrow> 's \<Rightarrow> bool"

definition step_to_program :: "'s step \<Rightarrow> ('s,unit) program" where
  "step_to_program m = \<lparr>MonadErr.M.nrm = (\<lambda>s1 a s2. a=() \<and> m s1 s2), MonadErr.M.err = (\<lambda>_. False)\<rparr>"

definition choice :: "('s,'a) program \<Rightarrow> ('s,'a) program \<Rightarrow> ('s,'a) program" where
  "choice f g = \<lparr>MonadErr.M.nrm = (\<lambda>s a t. MonadErr.nrm f s a t \<or> MonadErr.nrm g s a t),
    MonadErr.M.err = (\<lambda>s. MonadErr.err f s \<or> MonadErr.err g s)\<rparr>"

definition testPure :: "bool \<Rightarrow> ('s,unit) program" where
  "testPure P = \<lparr>MonadErr.M.nrm = (\<lambda>s1 _ s2. s1=s2 \<and> P), MonadErr.M.err = (\<lambda>_. False)\<rparr>"

definition test :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,unit) program" where
  "test P = \<lparr>MonadErr.M.nrm = (\<lambda>s1 _ s2. s1=s2 \<and> P s1), MonadErr.M.err = (\<lambda>_. False)\<rparr>"

definition assert :: "bool \<Rightarrow> ('s,unit) program" where
  "assert P = \<lparr>MonadErr.M.nrm = (\<lambda>s1 _ s2. s1=s2 \<and> P), MonadErr.M.err = (\<lambda>_. \<not> P)\<rparr>"

definition assertS :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,unit) program" where
  "assertS P = \<lparr>MonadErr.M.nrm = (\<lambda>s1 _ s2. s1=s2 \<and> P s1), MonadErr.M.err = (\<lambda>s. \<not> P s)\<rparr>"

definition put :: "'s \<Rightarrow> ('s,unit) program" where
  "put s = \<lparr>MonadErr.M.nrm = (\<lambda>s1 a s2. a=() \<and> s2=s), MonadErr.M.err = (\<lambda>_. False)\<rparr>"

definition any :: "'a itself \<Rightarrow> ('s,'a) program" where
  "any A = \<lparr>MonadErr.M.nrm = (\<lambda>s1 _ s2. s1=s2), MonadErr.M.err = (\<lambda>_. False)\<rparr>"

definition get :: "('s \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('s,'a) program" where
  "get P = \<lparr>MonadErr.M.nrm = (\<lambda>s1 a s2. P s1 a \<and> s1=s2), MonadErr.M.err = (\<lambda>_. False)\<rparr>"

definition get' :: "('s \<Rightarrow> 'a) \<Rightarrow> ('s,'a) program" where
  "get' f = get (\<lambda>s a. a=f s)"

definition update :: "('s \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> ('s,unit) program" where
  "update P = \<lparr>MonadErr.M.nrm = (\<lambda>s1 _ s2. P s1 s2), MonadErr.M.err = (\<lambda>_. False)\<rparr>"

definition update' :: "('s \<Rightarrow> 's) \<Rightarrow> ('s,unit) program" where
  "update' f = update (\<lambda>s t. t=f s)"

definition read :: "('s,'s) program" where
  "read = \<lparr>MonadErr.M.nrm = (\<lambda>s1 a s2. a=s1 \<and> s1=s2), MonadErr.M.err = (\<lambda>_. False)\<rparr>"

definition If :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program" where
  "If cond c = choice (MonadErr.bind (test cond) (\<lambda>_. c)) (test (\<lambda>s. \<not> cond s))"

definition if_else :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,'a) program \<Rightarrow> ('s,'a) program \<Rightarrow> ('s,'a) program" where
  "if_else cond c1 c2 = choice (MonadErr.bind (test cond) (\<lambda>_. c1))
    (MonadErr.bind (test (\<lambda>s. \<not> cond s)) (\<lambda>_. c2))"

locale ProgramPO
begin

definition full :: "('s,'a) program" where
  "full = \<lparr>MonadErr.M.nrm = (\<lambda>_ _ _. True), MonadErr.M.err = (\<lambda>_. True)\<rparr>"

definition bot :: "('s,'a) program" where
  "bot = \<lparr>MonadErr.M.nrm = (\<lambda>_ _ _. False), MonadErr.M.err = (\<lambda>_. False)\<rparr>"

definition intersect :: "('s,'a) program \<Rightarrow> ('s,'a) program \<Rightarrow> ('s,'a) program" where
  "intersect x y = \<lparr>MonadErr.M.nrm = (\<lambda>s a t. MonadErr.nrm x s a t \<and> MonadErr.nrm y s a t),
    MonadErr.M.err = (\<lambda>s. MonadErr.err x s \<and> MonadErr.err y s)\<rparr>"

definition union :: "('s,'a) program \<Rightarrow> ('s,'a) program \<Rightarrow> ('s,'a) program" where
  "union x y = \<lparr>MonadErr.M.nrm = (\<lambda>s a t. MonadErr.nrm x s a t \<or> MonadErr.nrm y s a t),
    MonadErr.M.err = (\<lambda>s. MonadErr.err x s \<or> MonadErr.err y s)\<rparr>"

definition indexed_intersect :: "('i \<Rightarrow> ('s,'a) program) \<Rightarrow> ('s,'a) program" where
  "indexed_intersect x = \<lparr>MonadErr.M.nrm = (\<lambda>s a t. \<forall>i. MonadErr.nrm (x i) s a t),
    MonadErr.M.err = (\<lambda>s. \<forall>i. MonadErr.err (x i) s)\<rparr>"

definition indexed_union :: "('i \<Rightarrow> ('s,'a) program) \<Rightarrow> ('s,'a) program" where
  "indexed_union x = \<lparr>MonadErr.M.nrm = (\<lambda>s a t. \<exists>i. MonadErr.nrm (x i) s a t),
    MonadErr.M.err = (\<lambda>s. \<exists>i. MonadErr.err (x i) s)\<rparr>"

definition equiv :: "('s,'a) program \<Rightarrow> ('s,'a) program \<Rightarrow> bool" where
  "equiv p q \<longleftrightarrow> MonadErr.nrm p = MonadErr.nrm q \<and> MonadErr.err p = MonadErr.err q"

lemma Build_equiv:
  "MonadErr.nrm p1=MonadErr.nrm p2 \<Longrightarrow> MonadErr.err p1=MonadErr.err p2 \<Longrightarrow> equiv p1 p2"
  by (simp add: equiv_def)

lemma nrmequiv: "equiv p q \<Longrightarrow> MonadErr.nrm p = MonadErr.nrm q"
  by (simp add: equiv_def)
lemma errequiv: "equiv p q \<Longrightarrow> MonadErr.err p = MonadErr.err q"
  by (simp add: equiv_def)

definition order :: "('s,'a) program \<Rightarrow> ('s,'a) program \<Rightarrow> bool" where
  "order p q \<longleftrightarrow> MonadErr.nrm p \<le> MonadErr.nrm q \<and> MonadErr.err p \<le> MonadErr.err q"

lemma Build_order:
  "MonadErr.nrm p1\<le>MonadErr.nrm p2 \<Longrightarrow> MonadErr.err p1\<le>MonadErr.err p2 \<Longrightarrow> order p1 p2"
  by (simp add: order_def)

lemma nrmle: "order p q \<Longrightarrow> MonadErr.nrm p \<le> MonadErr.nrm q"
  by (simp add: order_def)
lemma errle: "order p q \<Longrightarrow> MonadErr.err p \<le> MonadErr.err q"
  by (simp add: order_def)
end

lemma program_equiv_is_record_equality:
  "ProgramPO.equiv p q \<longleftrightarrow> p=q"
  by (auto simp: ProgramPO.equiv_def intro: MonadErr.M.equality)

definition program_equiv :: "('s,'a) program Equiv" where
  "program_equiv = \<lparr>PartialOrder_Setoid.Equiv.equiv = ProgramPO.equiv\<rparr>"

lemma Equivalence_program: "equivp (PartialOrder_Setoid.Equiv.equiv program_equiv)"
  by (simp add: program_equiv_def program_equiv_is_record_equality[abs_def]
      equivp_reflp_symp_transp reflp_def symp_def transp_def)

definition program_order :: "('s,'a) program Order" where
  "program_order = \<lparr>order_rel = ProgramPO.order\<rparr>"

lemma Transitive_program: "transp (order_rel program_order)"
  by (auto simp: program_order_def ProgramPO.order_def transp_def intro: order_trans)

lemma Reflexive_program: "reflp (order_rel program_order)"
  by (simp add: program_order_def ProgramPO.order_def reflp_def)

interpretation program_PO: PartialOrder_Setoid program_order program_equiv
  by unfold_locales
    (auto simp: program_order_def program_equiv_def ProgramPO.order_def ProgramPO.equiv_def intro: order_trans antisym)

lemmas program_PO = program_PO.PartialOrder_Setoid_axioms

lemma bind_equiv:
  fixes c1 c1' c2 c2'
  shows "ProgramPO.equiv c1 c1' \<Longrightarrow> (\<And>a. ProgramPO.equiv (c2 a) (c2' a)) \<Longrightarrow> ProgramPO.equiv (MonadErr.bind c1 c2) (MonadErr.bind c1' c2')"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma bindpat_equiv:
  fixes c1 c1' c2 c2'
  shows "ProgramPO.equiv c1 c1' \<Longrightarrow> (\<And>a. ProgramPO.equiv (c2 a) (c2' a)) \<Longrightarrow> ProgramPO.equiv (MonadErr.bind c1 (\<lambda>pat. c2 pat)) (MonadErr.bind c1' (\<lambda>pat. c2' pat))"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma assume_equiv:
  fixes P c
  shows "P \<Longrightarrow> ProgramPO.equiv (MonadErr.bind (testPure P) (\<lambda>_. c)) c"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def testPure_def fun_eq_iff; blast)

lemma assert_equiv:
  fixes P c
  shows "P \<Longrightarrow> ProgramPO.equiv (MonadErr.bind (assert P) (\<lambda>_. c)) c"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def assert_def fun_eq_iff; blast)

lemma bind_assoc:
  fixes c0 c1 c2
  shows "ProgramPO.equiv (MonadErr.bind (MonadErr.bind c0 c1) c2) (MonadErr.bind c0 (\<lambda>x. MonadErr.bind (c1 x) c2))"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma bind_choice_equiv:
  fixes c0 c1 c2
  shows "ProgramPO.equiv (MonadErr.bind (choice c0 c1) c2) (choice (MonadErr.bind c0 c2) (MonadErr.bind c1 c2))"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def choice_def fun_eq_iff; blast)

lemma choice_comm:
  fixes c0 c1
  shows "ProgramPO.equiv (choice c0 c1) (choice c1 c0)"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def choice_def fun_eq_iff; blast)

lemma choice_case_equiv:
  fixes c0 c1 c2 c3
  shows "ProgramPO.equiv c0 c2 \<Longrightarrow> ProgramPO.equiv c1 c3 \<Longrightarrow> ProgramPO.equiv (choice c0 c1) (choice c2 c3)"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def choice_def fun_eq_iff; blast)

lemma bind_ret_l:
  fixes a c
  shows "ProgramPO.equiv (MonadErr.bind (MonadErr.ret a) c) (c a)"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def MonadErr.ret_def fun_eq_iff; blast)

lemma bind_ret_r:
  fixes c
  shows "ProgramPO.equiv (MonadErr.bind c MonadErr.ret) c"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def MonadErr.ret_def fun_eq_iff; blast)

lemma bind_ret_l':
  fixes f c
  shows "\<forall>k. ProgramPO.equiv (MonadErr.bind (MonadErr.ret (f k)) (c k)) (c k (f k))"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def MonadErr.ret_def fun_eq_iff; blast)

lemma common_step_equiv:
  fixes c0 c1 c2
  shows "(\<And>a. ProgramPO.equiv (c1 a) (c2 a)) \<Longrightarrow> ProgramPO.equiv (MonadErr.bind c0 c1) (MonadErr.bind c0 c2)"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma choice_l_equiv:
  fixes c0 c1
  shows "ProgramPO.equiv c1 ProgramPO.bot \<Longrightarrow> ProgramPO.equiv (choice c0 c1) c0"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def choice_def ProgramPO.bot_def fun_eq_iff; blast)

lemma choice_r_equiv:
  fixes c0 c1
  shows "ProgramPO.equiv c0 ProgramPO.bot \<Longrightarrow> ProgramPO.equiv (choice c0 c1) c1"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def choice_def ProgramPO.bot_def fun_eq_iff; blast)

lemma choice_idem_equiv:
  fixes c
  shows "ProgramPO.equiv (choice c c) c"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def choice_def fun_eq_iff; blast)

lemma assume_false_equiv:
  fixes P c
  shows "\<not> P \<Longrightarrow> ProgramPO.equiv (MonadErr.bind (testPure P) (\<lambda>_. c)) ProgramPO.bot"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def testPure_def ProgramPO.bot_def fun_eq_iff; blast)

lemma bind_err_iff:
  fixes c1 c2 s
  shows "MonadErr.err (MonadErr.bind c1 c2) s \<longleftrightarrow> MonadErr.err c1 s \<or> (\<exists>a t. MonadErr.nrm c1 s a t \<and> MonadErr.err (c2 a) t)"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma bind_noerr_iff:
  fixes c1 c2 s
  shows "\<not> MonadErr.err (MonadErr.bind c1 c2) s \<longleftrightarrow> \<not> MonadErr.err c1 s \<and> (\<forall>a t. MonadErr.nrm c1 s a t \<longrightarrow> \<not> MonadErr.err (c2 a) t)"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma bind_err_left:
  fixes c1 c2 s
  shows "MonadErr.err c1 s \<Longrightarrow> MonadErr.err (MonadErr.bind c1 c2) s"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma bind_noerr_left:
  fixes c1 c2 s
  shows "\<not> MonadErr.err (MonadErr.bind c1 c2) s \<Longrightarrow> \<not> MonadErr.err c1 s"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma bind_err_right:
  fixes c1 c2 s a t
  shows "MonadErr.nrm c1 s a t \<Longrightarrow> MonadErr.err (c2 a) t \<Longrightarrow> MonadErr.err (MonadErr.bind c1 c2) s"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma bind_noerr_right:
  fixes c1 c2 s
  shows "\<not> MonadErr.err (MonadErr.bind c1 c2) s \<Longrightarrow> (\<forall>a t. MonadErr.nrm c1 s a t \<longrightarrow> \<not> MonadErr.err (c2 a) t)"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma bind_nrm_iff:
  fixes c1 c2 s1 b s2
  shows "MonadErr.nrm (MonadErr.bind c1 c2) s1 b s2 \<longleftrightarrow> (\<exists>a t. MonadErr.nrm c1 s1 a t \<and> MonadErr.nrm (c2 a) t b s2)"
  by (auto simp: ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def  fun_eq_iff; blast)

lemma programbind_Proper:
  "Proper (ProgramPO.equiv \<Rightarrow>\<^sub>r ((\<lambda>F G. \<forall>a. ProgramPO.equiv (F a) (G a)) \<Rightarrow>\<^sub>r ProgramPO.equiv)) MonadErr.bind"
  by (auto simp: Proper_def respectful_def ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def ProgramPO.order_def le_fun_def le_bool_def fun_eq_iff; blast)

lemma programbindpat_Proper:
  "Proper (ProgramPO.equiv \<Rightarrow>\<^sub>r ((\<lambda>F G. \<forall>a. ProgramPO.equiv (F a) (G a)) \<Rightarrow>\<^sub>r ProgramPO.equiv)) (\<lambda>c1 c2. MonadErr.bind c1 (\<lambda>pat. c2 pat))"
  by (auto simp: Proper_def respectful_def ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def ProgramPO.order_def le_fun_def le_bool_def fun_eq_iff; blast)

lemma programbind_included_Proper:
  "Proper (ProgramPO.order \<Rightarrow>\<^sub>r ((\<lambda>F G. \<forall>a. ProgramPO.order (F a) (G a)) \<Rightarrow>\<^sub>r ProgramPO.order)) MonadErr.bind"
  by (auto simp: Proper_def respectful_def ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def ProgramPO.order_def le_fun_def le_bool_def fun_eq_iff; blast)

lemma choice_equiv_Proper:
  "Proper (ProgramPO.equiv \<Rightarrow>\<^sub>r (ProgramPO.equiv \<Rightarrow>\<^sub>r ProgramPO.equiv)) choice"
  by (auto simp: Proper_def respectful_def ProgramPO.equiv_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def ProgramPO.order_def le_fun_def le_bool_def fun_eq_iff choice_def; blast)

definition ATrue :: "'s \<Rightarrow> bool" where "ATrue = (\<lambda>_. True)"

bundle monad_syntax
begin
syntax
  "_error_do_bind" :: "pttrn \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c"
    ("(_ <- _;;/ _)" [0,61,60] 60)
  "_error_do_seq" :: "'a \<Rightarrow> 'b \<Rightarrow> 'c" ("(_;;/ _)" [61,60] 60)
  "_error_return" :: "'a \<Rightarrow> 'b" ("return _" [61] 61)
  "_monad_infix_bind" :: "'a \<Rightarrow> 'b \<Rightarrow> 'c" ("(_ >>= _)" [61,60] 60)
  "_monad_left_section" :: "'a \<Rightarrow> 'b" ("'( _ >>=.')" [0] 1000)
  "_monad_right_section" :: "'a \<Rightarrow> 'b" ("'(.>>= _')" [0] 1000)
  "_monad_operator" :: "'a" ("'(>>=')" 1000)

translations
  "x <- c;; d" == "CONST Monad.bind CONST MonadErrBasic.state_rel_monad c (\<lambda>x. d)"
  "c;; d" == "CONST Monad.bind CONST MonadErrBasic.state_rel_monad c (\<lambda>_. d)"
  "return x" == "CONST Monad.ret CONST MonadErrBasic.state_rel_monad x"
  "m >>= f" == "CONST Monad.bind CONST MonadErrBasic.state_rel_monad m f"
  "(m >>=.)" == "CONST Monad.source_bind_left CONST MonadErrBasic.state_rel_monad m"
  "(.>>= f)" == "CONST Monad.bind CONST MonadErrBasic.state_rel_monad f"
  "(>>=)" == "CONST Monad.source_bind_operator CONST MonadErrBasic.state_rel_monad"

end


lemma prog_nf_dictionary_assoc:
  "Monad.bind state_rel_monad (Monad.bind state_rel_monad c f) g =
    Monad.bind state_rel_monad c (\<lambda>a. Monad.bind state_rel_monad (f a) g)"
  by (simp add: state_rel_monad_def bind_assoc[unfolded program_equiv_is_record_equality])

lemma prog_nf_dictionary_choice:
  "Monad.bind state_rel_monad (choice c d) f =
    choice (Monad.bind state_rel_monad c f) (Monad.bind state_rel_monad d f)"
  by (simp add: state_rel_monad_def bind_choice_equiv[unfolded program_equiv_is_record_equality])

lemma prog_nf_dictionary_ret:
  "Monad.bind state_rel_monad (Monad.ret state_rel_monad a) f = f a"
  by (simp add: state_rel_monad_def bind_ret_l[unfolded program_equiv_is_record_equality])

lemma prog_nf_dictionary_ret_fun:
  "(\<lambda>k. Monad.bind state_rel_monad (Monad.ret state_rel_monad (f k)) (c k)) = (\<lambda>k. c k (f k))"
  by (simp add: prog_nf_dictionary_ret)

lemma prog_nf_dictionary_ret_right:
  "Monad.bind state_rel_monad c (Monad.ret state_rel_monad) = c"
  by (simp add: state_rel_monad_def bind_ret_r[unfolded program_equiv_is_record_equality])

lemmas prog_nf_equations = prog_nf_dictionary_assoc prog_nf_dictionary_choice
  prog_nf_dictionary_ret prog_nf_dictionary_ret_fun prog_nf_dictionary_ret_right

method_setup prog_nf = \<open>
  Scan.optional (Scan.lift (Args.$$$ "in" |-- Args.name) >> SOME) NONE >>
    Monad_Methods.rewrite_method (K @{thms prog_nf_equations})
\<close> "Normalize error programs through proved record equations"

method_setup prog_nf_in = \<open>
  Scan.lift Args.name >> (fn name => Monad_Methods.rewrite_method
    (K @{thms prog_nf_equations}) (SOME name))
\<close> "Normalize one named error-program fact"

local_setup \<open>Monad_Methods.register_methods "MonadErr"
  [("prog_nf", "MonadErrBasic.prog_nf"),
   ("prog_nf_in", "MonadErrBasic.prog_nf_in")]\<close>

unbundle no proper_relation_syntax

end
