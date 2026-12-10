theory StateRelBasic
  imports MonadLib.Monad MonadLib.HOL_Sets_Model
begin

unbundle proper_relation_syntax


locale StateRelMonad
begin

type_synonym ('s, 'a) M = "'s \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool"

definition bind :: "('s,'a) M \<Rightarrow> ('a \<Rightarrow> ('s,'b) M) \<Rightarrow> ('s,'b) M" where
  "bind f g = (\<lambda>s1 b s3. \<exists>a s2. f s1 a s2 \<and> g a s2 b s3)"

definition ret :: "'a \<Rightarrow> ('s,'a) M" where
  "ret a0 = (\<lambda>s1 a s2. a = a0 \<and> s1 = s2)"
end

definition state_rel_monad ::
  "('a, 'b, ('s,'a) StateRelMonad.M, ('s,'b) StateRelMonad.M) Monad" where
  "state_rel_monad = \<lparr>bind = StateRelMonad.bind, ret = StateRelMonad.ret\<rparr>"

type_synonym ('s,'a) program = "('s,'a) StateRelMonad.M"
type_synonym 'a MONAD = "(unit,'a) program"

context SetsFixedpoints_Operations
begin

definition Rec :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "Rec F = Lfix F"

end

abbreviation program_Rec ::
  "((('s,'a) program) \<Rightarrow> ('s,'a) program) \<Rightarrow> ('s,'a) program" where
  "program_Rec F \<equiv> SetsFixedpoints_Operations.Rec
    Orderings.bot (\<lambda>T. SUP n. T n) F"

abbreviation function_Rec ::
  "(('i \<Rightarrow> ('s,'a) program) \<Rightarrow> 'i \<Rightarrow> ('s,'a) program)
    \<Rightarrow> 'i \<Rightarrow> ('s,'a) program" where
  "function_Rec F \<equiv> SetsFixedpoints_Operations.Rec
    Orderings.bot (\<lambda>T. SUP n. T n) F"

lemmas [monad_unfold] = StateRelMonad.bind_def StateRelMonad.ret_def state_rel_monad_def

lemma dictionary_bind_evaluation: "Monad.bind state_rel_monad = StateRelMonad.bind"
  by (simp add: state_rel_monad_def)

lemma dictionary_ret_evaluation:
  "Monad.ret (state_rel_monad :: ('a,'a,('s,'a) program,('s,'a) program) Monad) = StateRelMonad.ret"
  by (simp add: state_rel_monad_def)

definition test :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,unit) program" where
  "test P = (\<lambda>s1 _ s2. P s1 \<and> s1 = s2)"

definition test' :: "bool \<Rightarrow> ('s,unit) program" where
  "test' P = (\<lambda>s1 _ s2. P \<and> s1 = s2)"

definition choice :: "('s,'a) program \<Rightarrow> ('s,'a) program \<Rightarrow> ('s,'a) program" where
  "choice f g = (\<lambda>s a t. f s a t \<or> g s a t)"

definition any :: "'a itself \<Rightarrow> ('s,'a) program" where
  "any A = (\<lambda>s1 _ s2. s1 = s2)"

definition get :: "('s \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('s,'a) program" where
  "get P = (\<lambda>s1 a s2. P s1 a \<and> s1 = s2)"

definition get' :: "('s \<Rightarrow> 'a) \<Rightarrow> ('s,'a) program" where
  "get' f = get (\<lambda>s a. a = f s)"

definition update :: "('s \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> ('s,unit) program" where
  "update P = (\<lambda>s1 _ s2. P s1 s2)"

definition update' :: "('s \<Rightarrow> 's) \<Rightarrow> ('s,unit) program" where
  "update' f = update (\<lambda>s s'. s' = f s)"

definition If :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program" where
  "If cond c = choice (StateRelMonad.bind (test cond) (\<lambda>_. c)) (test (\<lambda>s. \<not> cond s))"

definition if_else :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,'a) program \<Rightarrow> ('s,'a) program \<Rightarrow> ('s,'a) program" where
  "if_else cond c1 c2 = choice (StateRelMonad.bind (test cond) (\<lambda>_. c1))
    (StateRelMonad.bind (test (\<lambda>s. \<not> cond s)) (\<lambda>_. c2))"

definition while_f :: "('s,bool) program \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program" where
  "while_f cond body W = StateRelMonad.bind cond
    (\<lambda>x. if x then StateRelMonad.bind body (\<lambda>_. W) else StateRelMonad.ret ())"

definition while where "while cond body = program_Rec (while_f cond body)"

definition whileret_f :: "('a \<Rightarrow> ('s,bool) program) \<Rightarrow> ('a \<Rightarrow> ('s,'a) program)
  \<Rightarrow> ('a \<Rightarrow> ('s,'a) program) \<Rightarrow> 'a \<Rightarrow> ('s,'a) program" where
  "whileret_f cond body W = (\<lambda>a. StateRelMonad.bind (cond a)
    (\<lambda>x. if x then StateRelMonad.bind (body a) W else StateRelMonad.ret a))"

definition whileret where "whileret cond body = function_Rec (whileret_f cond body)"

definition whileP_f :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program" where
  "whileP_f cond body W = choice
    (StateRelMonad.bind (test cond) (\<lambda>_. StateRelMonad.bind body (\<lambda>_. W)))
    (StateRelMonad.bind (test (\<lambda>s. \<not> cond s)) (\<lambda>_. StateRelMonad.ret ()))"

definition whileP where "whileP cond body = program_Rec (whileP_f cond body)"

definition whileretP_f :: "('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> ('s,'a) program)
  \<Rightarrow> ('a \<Rightarrow> ('s,'a) program) \<Rightarrow> 'a \<Rightarrow> ('s,'a) program" where
  "whileretP_f cond body W = (\<lambda>a. choice
    (StateRelMonad.bind (test (cond a)) (\<lambda>_. StateRelMonad.bind (body a) W))
    (StateRelMonad.bind (test (\<lambda>s. \<not> cond a s)) (\<lambda>_. StateRelMonad.ret a)))"

definition whileretP where "whileretP cond body = function_Rec (whileretP_f cond body)"

definition Repeat_f :: "('s,unit) program \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) program" where
  "Repeat_f body W = StateRelMonad.bind body (\<lambda>_. W)"

definition Repeat where "Repeat body = program_Rec (Repeat_f body)"

definition repeat_break_f :: "('a \<Rightarrow> ('s,('a,'b) CntOrBrk) program)
  \<Rightarrow> ('a \<Rightarrow> ('s,'b) program) \<Rightarrow> 'a \<Rightarrow> ('s,'b) program" where
  "repeat_break_f body W a = StateRelMonad.bind (body a)
    (\<lambda>x. case x of by_continue a' \<Rightarrow> W a' | by_break b \<Rightarrow> StateRelMonad.ret b)"

definition repeat_break where "repeat_break body = function_Rec (repeat_break_f body)"

definition repeat_break_f_noinput :: "('s,(unit,'b) CntOrBrk) program
  \<Rightarrow> ('s,'b) program \<Rightarrow> ('s,'b) program" where
  "repeat_break_f_noinput body W = StateRelMonad.bind body
    (\<lambda>x. case x of by_continue _ \<Rightarrow> W | by_break b \<Rightarrow> StateRelMonad.ret b)"

definition repeat_break_noin where "repeat_break_noin body = program_Rec (repeat_break_f_noinput body)"

definition continue :: "'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program" where
  "continue a = StateRelMonad.ret (by_continue a)"

definition break :: "'b \<Rightarrow> ('s,('a,'b) CntOrBrk) program" where
  "break b = StateRelMonad.ret (by_break b)"

definition range_iter_f :: "int \<Rightarrow> (int \<Rightarrow> 'a \<Rightarrow> ('s,'a) program)
  \<Rightarrow> (int \<times> 'a \<Rightarrow> ('s,'a) program) \<Rightarrow> int \<times> 'a \<Rightarrow> ('s,'a) program" where
  "range_iter_f hi body W = (\<lambda>(lo,a0). choice
    (StateRelMonad.bind (test' (lo < hi)) (\<lambda>_. StateRelMonad.bind (body lo a0) (\<lambda>a1. W (lo+1,a1))))
    (StateRelMonad.bind (test' (lo \<ge> hi)) (\<lambda>_. StateRelMonad.ret a0)))"

definition range_iter where "range_iter lo hi body = (\<lambda>a. function_Rec (range_iter_f hi body) (lo,a))"

definition range_iter_break_f :: "int \<Rightarrow> (int \<Rightarrow> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program)
  \<Rightarrow> (int \<times> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program)
  \<Rightarrow> int \<times> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program" where
  "range_iter_break_f hi body W = (\<lambda>(lo,a0). choice
    (StateRelMonad.bind (test' (lo < hi)) (\<lambda>_. StateRelMonad.bind (body lo a0)
      (\<lambda>ab. case ab of by_continue a1 \<Rightarrow> W (lo+1,a1) | by_break b \<Rightarrow> break b)))
    (StateRelMonad.bind (test' (lo \<ge> hi)) (\<lambda>_. continue a0)))"

definition range_iter_break where
  "range_iter_break lo hi body = (\<lambda>a. function_Rec (range_iter_break_f hi body) (lo,a))"

definition forset_f :: "('a \<Rightarrow> ('s,unit) program) \<Rightarrow>
  (('a \<Rightarrow> bool) \<Rightarrow> ('s,unit) program) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('s,unit) program" where
  "forset_f body W universe = choice
    (StateRelMonad.bind (get (\<lambda>_ a. universe a)) (\<lambda>a.
      StateRelMonad.bind (body a) (\<lambda>_. W (\<lambda>x. universe x \<and> x \<noteq> a))))
    (StateRelMonad.bind (test' (universe = (\<lambda>_. False))) (\<lambda>_. StateRelMonad.ret ()))"

definition forset where "forset universe body = function_Rec (forset_f body) universe"

primrec list_iter :: "('a \<Rightarrow> 'b \<Rightarrow> ('s,'b) program) \<Rightarrow> 'a list \<Rightarrow> 'b \<Rightarrow> ('s,'b) program" where
  "list_iter body [] b = StateRelMonad.ret b"
| "list_iter body (a#xs) b = StateRelMonad.bind (body a b) (list_iter body xs)"

lemma bind_equiv:
  "c1 = c1' \<Longrightarrow> c2 = c2' \<Longrightarrow> StateRelMonad.bind c1 c2 = StateRelMonad.bind c1' c2'"
  by simp

lemma bindpat_equiv:
  "c1 = c1' \<Longrightarrow> c2 = c2' \<Longrightarrow> StateRelMonad.bind c1 (\<lambda>pat. c2 pat) = StateRelMonad.bind c1' (\<lambda>pat. c2' pat)"
  by simp

lemma bind_ret_left: "StateRelMonad.bind (StateRelMonad.ret x) m = m x"
  by (auto simp: StateRelMonad.bind_def StateRelMonad.ret_def fun_eq_iff)

lemma bind_ret_right: "StateRelMonad.bind m StateRelMonad.ret = m"
  by (auto simp: StateRelMonad.bind_def StateRelMonad.ret_def fun_eq_iff)

lemma bind_assoc:
  "StateRelMonad.bind (StateRelMonad.bind c0 c1) c2 = StateRelMonad.bind c0 (\<lambda>x. StateRelMonad.bind (c1 x) c2)"
  by (auto simp: StateRelMonad.bind_def fun_eq_iff)

lemma bind_fun_seq_equiv:
  "(\<lambda>d. StateRelMonad.bind (StateRelMonad.bind (c0 d) (\<lambda>_. c1)) c2) =
   (\<lambda>d. StateRelMonad.bind (c0 d) (\<lambda>_. StateRelMonad.bind c1 c2))"
  by (simp add: bind_assoc)

lemma bind_choice_equiv:
  "StateRelMonad.bind (choice c0 c1) c2 = choice (StateRelMonad.bind c0 c2) (StateRelMonad.bind c1 c2)"
  by (auto simp: choice_def StateRelMonad.bind_def fun_eq_iff)

lemma choice_case_equiv: "c0 = c2 \<Longrightarrow> c1 = c3 \<Longrightarrow> choice c0 c1 = choice c2 c3"
  by simp

lemma choice_comm: "choice c0 c1 = choice c1 c0"
  by (auto simp: choice_def fun_eq_iff)

lemma ret_equiv: "StateRelMonad.bind (StateRelMonad.ret a) c = c a"
  by (rule bind_ret_left)

lemma ret_equiv':
  "(\<lambda>k. StateRelMonad.bind (StateRelMonad.ret (f k)) (c k)) = (\<lambda>k. c k (f k))"
  by (simp add: bind_ret_left)

lemma common_step_equiv:
  "(\<And>a. c1 a = c2 a) \<Longrightarrow> StateRelMonad.bind c0 c1 = StateRelMonad.bind c0 c2"
  by (auto simp: StateRelMonad.bind_def fun_eq_iff)

lemma choice_l_equiv: "c1 = (\<lambda>_ _ _. False) \<Longrightarrow> choice c0 c1 = c0"
  by (auto simp: choice_def fun_eq_iff)

lemma choice_r_equiv: "c0 = (\<lambda>_ _ _. False) \<Longrightarrow> choice c0 c1 = c1"
  by (auto simp: choice_def fun_eq_iff)

lemma choice_idem_equiv: "choice c c = c"
  by (auto simp: choice_def fun_eq_iff)

context
  fixes input_state :: "'s1 itself" and output_state :: "'s2 itself"
begin

definition programcall :: "('s1 \<Rightarrow> 's2) \<Rightarrow> ('s2 \<Rightarrow> 's1) \<Rightarrow> ('s2,'a) program \<Rightarrow> ('s1,'a) program" where
  "programcall f g c = (\<lambda>s1 a s2. \<exists>s0. c (f s1) a s0 \<and> s2 = g s0)"
end

lemma bind_congr:
  "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (=))) StateRelMonad.bind"
  by (auto simp: Proper_def respectful_def ; blast)

lemma programbindpat_Proper:
  "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (=))) (\<lambda>c1 c2. StateRelMonad.bind c1 (\<lambda>pat. c2 pat))"
  by (auto simp: Proper_def respectful_def ; blast)

lemma programbind_included_Proper:
  "Proper ((\<le>) \<Rightarrow>\<^sub>r ((\<le>) \<Rightarrow>\<^sub>r (\<le>))) StateRelMonad.bind"
  by (auto simp: Proper_def respectful_def StateRelMonad.bind_def le_fun_def le_bool_def; blast)

lemma choice_equiv_Proper:
  "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (=))) choice"
  by (auto simp: Proper_def respectful_def ; blast)

definition ATrue :: "'s \<Rightarrow> bool" where "ATrue = (\<lambda>_. True)"


lemma prog_nf_dictionary_assoc:
  "Monad.bind state_rel_monad (Monad.bind state_rel_monad c f) g =
    Monad.bind state_rel_monad c (\<lambda>a. Monad.bind state_rel_monad (f a) g)"
  by (simp add: state_rel_monad_def bind_assoc)

lemma prog_nf_dictionary_choice:
  "Monad.bind state_rel_monad (choice c d) f =
    choice (Monad.bind state_rel_monad c f) (Monad.bind state_rel_monad d f)"
  by (simp add: state_rel_monad_def bind_choice_equiv)

lemma prog_nf_dictionary_ret:
  "Monad.bind state_rel_monad (Monad.ret state_rel_monad a) f = f a"
  by (simp add: state_rel_monad_def bind_ret_left)

lemma prog_nf_dictionary_ret_fun:
  "(\<lambda>k. Monad.bind state_rel_monad (Monad.ret state_rel_monad (f k)) (c k)) = (\<lambda>k. c k (f k))"
  by (simp add: prog_nf_dictionary_ret)

lemmas prog_nf_equations = prog_nf_dictionary_assoc prog_nf_dictionary_choice
  prog_nf_dictionary_ret prog_nf_dictionary_ret_fun

method_setup prog_nf = \<open>
  Scan.optional (Scan.lift (Args.$$$ "in" |-- Args.name) >> SOME) NONE >>
    Monad_Methods.rewrite_method (K @{thms prog_nf_dictionary_assoc prog_nf_dictionary_choice prog_nf_dictionary_ret prog_nf_dictionary_ret_fun})
\<close> "Normalize StateRel programs using the source rule order"

method_setup prog_nf_in = \<open>
  Scan.lift Args.name >> (fn name => Monad_Methods.rewrite_method
    (K @{thms prog_nf_dictionary_assoc prog_nf_dictionary_choice prog_nf_dictionary_ret prog_nf_dictionary_ret_fun}) (SOME name))
\<close> "Normalize one named StateRel program fact"

lemma Rec_native_equation:
  fixes F :: "'x::complete_boolean_algebra \<Rightarrow> 'x"
  shows "SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) F = (SUP n. (F ^^ n) Orderings.bot)"
  by (simp add: SetsFixedpoints_Operations.Rec_def hol_sets_model.source_Lfix)

lemma program_Rec_iff:
  "program_Rec F s a t \<longleftrightarrow> (\<exists>n. ((F ^^ n) (\<lambda>_ _ _. False)) s a t)"
  by (subst Rec_native_equation) (simp add: SUP_apply bot_fun_def)

lemma function_Rec_iff:
  "function_Rec F i s a t \<longleftrightarrow> (\<exists>n. ((F ^^ n) (\<lambda>_ _ _ _. False)) i s a t)"
  by (subst Rec_native_equation) (simp add: SUP_apply bot_fun_def)

lemma program_Rec_native_iff:
  "program_Rec F s a t \<longleftrightarrow> (\<exists>n. ((F ^^ n) Orderings.bot) s a t)"
  by (subst Rec_native_equation) (simp add: SUP_apply)

lemma function_Rec_native_iff:
  "function_Rec F i s a t \<longleftrightarrow> (\<exists>n. ((F ^^ n) Orderings.bot) i s a t)"
  by (subst Rec_native_equation) (simp add: SUP_apply)

bundle monad_syntax
begin
syntax
  "_state_rel_do_bind" :: "pttrn \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c"
    ("(_ <- _;;/ _)" [0,61,60] 60)
  "_state_rel_do_seq" :: "'a \<Rightarrow> 'b \<Rightarrow> 'c" ("(_;;/ _)" [61,60] 60)
  "_state_rel_return" :: "'a \<Rightarrow> 'b" ("return _" [61] 61)
  "_monad_infix_bind" :: "'a \<Rightarrow> 'b \<Rightarrow> 'c" ("(_ >>= _)" [61,60] 60)
  "_monad_left_section" :: "'a \<Rightarrow> 'b" ("'( _ >>=.')" [0] 1000)
  "_monad_right_section" :: "'a \<Rightarrow> 'b" ("'(.>>= _')" [0] 1000)
  "_monad_operator" :: "'a" ("'(>>=')" 1000)

translations
  "x <- c;; d" == "CONST Monad.bind CONST StateRelBasic.state_rel_monad c (\<lambda>x. d)"
  "c;; d" == "CONST Monad.bind CONST StateRelBasic.state_rel_monad c (\<lambda>_. d)"
  "return x" == "CONST Monad.ret CONST StateRelBasic.state_rel_monad x"
  "m >>= f" == "CONST Monad.bind CONST StateRelBasic.state_rel_monad m f"
  "(m >>=.)" == "CONST Monad.source_bind_left CONST StateRelBasic.state_rel_monad m"
  "(.>>= f)" == "CONST Monad.bind CONST StateRelBasic.state_rel_monad f"
  "(>>=)" == "CONST Monad.source_bind_operator CONST StateRelBasic.state_rel_monad"

end


bundle prog_syntax
begin
syntax
  "_state_prog_update" :: "id \<Rightarrow> 'a \<Rightarrow> 'b" ("UPDATE _ := _" [0,61] 61)
  "_state_prog_if" :: "id \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd" ("IF _, _ THEN _ ELSE _ FI" [0,0,0,0] 1000)
  "_state_prog_when" :: "id \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" ("WHEN _, _ THEN _ END" [0,0,0] 1000)
  "_state_prog_while" :: "id \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" ("WHILE _, _ DO _ END" [0,0,0] 1000)
  "_state_prog_for" :: "id \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd" ("FOR _ FROM _ TO _ DO _ END" [0,0,0,0] 1000)
  "_state_prog_loop" :: "'a \<Rightarrow> 'b" ("LOOP _ END" [0] 1000)
  "_state_prog_repeat" :: "pttrn \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" ("REPEAT '' _ FROM _ DO _ END" [0,0,0] 1000)
  "_state_prog_break" :: "'a \<Rightarrow> 'b" ("BREAK _" [61] 61)
  "_state_prog_next" :: "'a \<Rightarrow> 'b" ("NEXT _" [61] 61)
  "_state_prog_continue" :: "'a" ("CONTINUE" 1000)
  "_state_prog_choose2" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ }" [31,31] 1000)
  "_state_prog_choose3" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ | _ }" [31,31,31] 1000)
  "_state_prog_choose4" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ | _ | _ }" [31,31,31,31] 1000)
  "_state_prog_choose5" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ | _ | _ | _ }" [31,31,31,31,31] 1000)
  "_state_prog_choose6" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE { _ | _ | _ | _ | _ | _ }" [31,31,31,31,31,31] 1000)
translations
  "UPDATE s := e" == "CONST StateRelBasic.update' (\<lambda>s. e)"
  "IF s, b THEN c ELSE d FI" == "CONST StateRelBasic.if_else (\<lambda>s. b) c d"
  "WHEN s, b THEN c END" == "CONST StateRelBasic.If (\<lambda>s. b) c"
  "WHILE s, b DO c END" == "CONST StateRelBasic.whileP (\<lambda>s. b) c"
  "FOR i FROM lo TO hi DO c END" == "CONST StateRelBasic.range_iter lo hi (\<lambda>i _. c) ()"
  "LOOP c END" == "CONST StateRelBasic.repeat_break_noin c"
  "REPEAT ' p FROM a DO c END" == "CONST StateRelBasic.repeat_break (\<lambda>p. c) a"
  "BREAK a" == "CONST StateRelBasic.break a"
  "NEXT a" == "CONST StateRelBasic.continue a"
  "CONTINUE" == "CONST StateRelBasic.continue ()"
  "CHOOSE { c1 | c2 }" == "CONST StateRelBasic.choice c1 (c2)"
  "CHOOSE { c1 | c2 | c3 }" == "CONST StateRelBasic.choice c1 (CONST StateRelBasic.choice c2 (c3))"
  "CHOOSE { c1 | c2 | c3 | c4 }" == "CONST StateRelBasic.choice c1 (CONST StateRelBasic.choice c2 (CONST StateRelBasic.choice c3 (c4)))"
  "CHOOSE { c1 | c2 | c3 | c4 | c5 }" == "CONST StateRelBasic.choice c1 (CONST StateRelBasic.choice c2 (CONST StateRelBasic.choice c3 (CONST StateRelBasic.choice c4 (c5))))"
  "CHOOSE { c1 | c2 | c3 | c4 | c5 | c6 }" == "CONST StateRelBasic.choice c1 (CONST StateRelBasic.choice c2 (CONST StateRelBasic.choice c3 (CONST StateRelBasic.choice c4 (CONST StateRelBasic.choice c5 (c6)))))"
end

local_setup \<open>Monad_Methods.register_methods "StateRel"
  [("prog_nf", "StateRelBasic.prog_nf"),
   ("prog_nf_in", "StateRelBasic.prog_nf_in")]\<close>

unbundle no proper_relation_syntax

end
