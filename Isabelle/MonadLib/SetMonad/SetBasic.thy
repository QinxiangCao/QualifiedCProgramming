theory SetBasic
  imports MonadLib.FixpointLib
begin

locale SetMonad
begin
type_synonym 'a M = "'a \<Rightarrow> bool"
definition bind :: "'a M \<Rightarrow> ('a \<Rightarrow> 'b M) \<Rightarrow> 'b M" where
  "bind f g = (\<lambda>b. \<exists>a. f a \<and> g a b)"
definition ret :: "'a \<Rightarrow> 'a M" where "ret a = (\<lambda>b. b = a)"
end

definition set_monad :: "('a,'b,'a SetMonad.M,'b SetMonad.M) Monad" where
  "set_monad = \<lparr>bind=SetMonad.bind, ret=SetMonad.ret\<rparr>"

type_synonym 'a program = "'a SetMonad.M"

text \<open>Rec is the shared, unrestricted SETS operation
  SetsFixedpoints_Operations.Rec. The Set and StateRel source definitions
  have the same Lfix body; no second implementation or extra law is needed.\<close>

abbreviation program_Rec :: "('a program \<Rightarrow> 'a program) \<Rightarrow> 'a program" where
  "program_Rec F \<equiv> SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) F"
abbreviation function_Rec :: "(('i \<Rightarrow> 'a program) \<Rightarrow> 'i \<Rightarrow> 'a program) \<Rightarrow> 'i \<Rightarrow> 'a program" where
  "function_Rec F \<equiv> SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) F"

lemmas [monad_unfold] = SetMonad.bind_def SetMonad.ret_def set_monad_def

definition choice :: "'a program \<Rightarrow> 'a program \<Rightarrow> 'a program" where
  "choice f g = (\<lambda>x. f x \<or> g x)"
definition test :: "bool \<Rightarrow> unit program" where "test P = (\<lambda>_. P)"
definition any :: "'a itself \<Rightarrow> 'a program" where "any A = (\<lambda>_. True)"

locale SetMonadExamples
begin
definition arbitrary_even :: "int program" where
  "arbitrary_even = SetMonad.bind (any TYPE(int)) (\<lambda>x. SetMonad.ret (2*x))"
definition compute_abs :: "int \<Rightarrow> int program" where
  "compute_abs z = choice (SetMonad.bind (test (0 \<le> z)) (\<lambda>_. SetMonad.ret z))
    (SetMonad.bind (test (z \<le> 0)) (\<lambda>_. SetMonad.ret (-z)))"
definition any_prime :: "nat program" where
  "any_prime = SetMonad.bind (any TYPE(nat)) (\<lambda>x. SetMonad.bind
    (test (\<not> (\<exists>m n. 1 < m \<and> 1 < n \<and> x = m*n))) (\<lambda>_. SetMonad.ret x))"
end

lemma bind_union_distr_l:
  "SetMonad.bind f (\<lambda>a b. g1 a b \<or> g2 a b) = (\<lambda>b. SetMonad.bind f g1 b \<or> SetMonad.bind f g2 b)"
  by (auto simp: SetMonad.bind_def fun_eq_iff)
lemma bind_union_distr_r:
  "SetMonad.bind (\<lambda>a. f1 a \<or> f2 a) g = (\<lambda>b. SetMonad.bind f1 g b \<or> SetMonad.bind f2 g b)"
  by (auto simp: SetMonad.bind_def fun_eq_iff)
lemma bind_choice_equiv:
  "SetMonad.bind (choice c0 c1) c2 = choice (SetMonad.bind c0 c2) (SetMonad.bind c1 c2)"
  by (auto simp: choice_def SetMonad.bind_def fun_eq_iff)
lemma bind_indexed_union_distr_l:
  "SetMonad.bind f (\<lambda>a b. \<exists>i. g i a b) = (\<lambda>b. \<exists>i. SetMonad.bind f (g i) b)"
  by (auto simp: SetMonad.bind_def fun_eq_iff)
lemma bind_indexed_union_distr_r:
  "SetMonad.bind (\<lambda>a. \<exists>i. f i a) g = (\<lambda>b. \<exists>i. SetMonad.bind (f i) g b)"
  by (auto simp: SetMonad.bind_def fun_eq_iff)
lemma bind_assoc:
  "SetMonad.bind (SetMonad.bind f g) h = SetMonad.bind f (\<lambda>a. SetMonad.bind (g a) h)"
  by (auto simp: SetMonad.bind_def fun_eq_iff)
lemma bind_ret_l: "SetMonad.bind (SetMonad.ret a) f = f a"
  by (auto simp: SetMonad.bind_def SetMonad.ret_def fun_eq_iff)
lemma bind_ret_r: "SetMonad.bind f SetMonad.ret = f"
  by (auto simp: SetMonad.bind_def SetMonad.ret_def fun_eq_iff)

unbundle proper_relation_syntax
lemma bind_mono: "Proper ((\<le>) \<Rightarrow>\<^sub>r (\<le>) \<Rightarrow>\<^sub>r (\<le>)) SetMonad.bind"
  by (auto simp: Proper_def respectful_def SetMonad.bind_def le_fun_def)
lemma bind_congr: "Proper ((=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=)) SetMonad.bind"
  by (simp add: Proper_def respectful_def)
lemma choice_equiv_Proper: "Proper ((=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=)) choice"
  by (simp add: Proper_def respectful_def)

definition repeat_break_f :: "('a \<Rightarrow> ('a,'b) CntOrBrk program) \<Rightarrow> ('a \<Rightarrow> 'b program) \<Rightarrow> 'a \<Rightarrow> 'b program" where
  "repeat_break_f body W a = SetMonad.bind (body a) (\<lambda>x. case x of by_continue a' \<Rightarrow> W a' | by_break b \<Rightarrow> SetMonad.ret b)"
definition repeat_break :: "('a \<Rightarrow> ('a,'b) CntOrBrk program) \<Rightarrow> 'a \<Rightarrow> 'b program" where
  "repeat_break body = function_Rec (repeat_break_f body)"
definition continue :: "'a \<Rightarrow> ('a,'b) CntOrBrk program" where "continue a = SetMonad.ret (by_continue a)"
definition break :: "'b \<Rightarrow> ('a,'b) CntOrBrk program" where "break b = SetMonad.ret (by_break b)"
definition range_iter_f :: "nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'a program) \<Rightarrow> (nat \<times> 'a \<Rightarrow> 'a program) \<Rightarrow> nat \<times> 'a \<Rightarrow> 'a program" where
  "range_iter_f hi body W = (\<lambda>(i,a). choice
    (SetMonad.bind (test (i < hi)) (\<lambda>_. SetMonad.bind (body i a) (\<lambda>a'. W (i+1,a'))))
    (SetMonad.bind (test (hi \<le> i)) (\<lambda>_. SetMonad.ret a)))"
definition range_iter :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'a program) \<Rightarrow> 'a \<Rightarrow> 'a program" where
  "range_iter lo hi body a = function_Rec (range_iter_f hi body) (lo,a)"
definition range_iter_break_f :: "nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> ('a,'b) CntOrBrk program) \<Rightarrow>
    (nat \<times> 'a \<Rightarrow> ('a,'b) CntOrBrk program) \<Rightarrow> nat \<times> 'a \<Rightarrow> ('a,'b) CntOrBrk program" where
  "range_iter_break_f hi body W = (\<lambda>(i,a). choice
    (SetMonad.bind (test (i < hi)) (\<lambda>_. SetMonad.bind (body i a) (\<lambda>res. case res of
      by_continue a' \<Rightarrow> W (i+1,a') | by_break b \<Rightarrow> break b)))
    (SetMonad.bind (test (hi \<le> i)) (\<lambda>_. continue a)))"
definition range_iter_break :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> ('a,'b) CntOrBrk program) \<Rightarrow> 'a \<Rightarrow> ('a,'b) CntOrBrk program" where
  "range_iter_break lo hi body a = function_Rec (range_iter_break_f hi body) (lo,a)"
fun list_iter :: "('a \<Rightarrow> 'b \<Rightarrow> 'b program) \<Rightarrow> 'a list \<Rightarrow> 'b \<Rightarrow> 'b program" where
  "list_iter body [] d = SetMonad.ret d"
| "list_iter body (a#l) d = SetMonad.bind (body a d) (list_iter body l)"

locale SetMonadExamples'
begin
definition body_3x1 :: "int \<Rightarrow> (int,int) CntOrBrk program" where
  "body_3x1 x = choice (SetMonad.bind (test (x \<le> 1)) (\<lambda>_. break x))
    (SetMonad.bind (test (1 < x)) (\<lambda>_. choice
      (SetMonad.bind (test (\<exists>k. x=2*k)) (\<lambda>_. continue (x div 2)))
      (SetMonad.bind (test (\<exists>k. x=2*k+1)) (\<lambda>_. continue (3*x+1)))))"
definition run_3x1 :: "int \<Rightarrow> int program" where "run_3x1 = repeat_break body_3x1"
definition body_binary_search :: "(int \<Rightarrow> bool) \<Rightarrow> int \<times> int \<Rightarrow> (int \<times> int,int) CntOrBrk program" where
  "body_binary_search P = (\<lambda>(lo,hi). choice
    (SetMonad.bind (test (lo+1=hi)) (\<lambda>_. break lo))
    (SetMonad.bind (test (lo+1<hi)) (\<lambda>_. let mid=(lo+hi) div 2 in choice
      (SetMonad.bind (test (P mid)) (\<lambda>_. continue (mid,hi)))
      (SetMonad.bind (test (\<not> P mid)) (\<lambda>_. continue (lo,mid))))))"
definition binary_search :: "(int \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int program" where
  "binary_search P lo hi = repeat_break (body_binary_search P) (lo,hi)"
end

bundle setprog_scope
begin
syntax
  "_set_assume" :: "bool \<Rightarrow> 'a" ("assume _" [61] 61)
  "_set_bind" :: "pttrn \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" ("(_ <- _;;/ _)" [0,61,60] 60)
  "_set_sequence" :: "'a \<Rightarrow> 'b \<Rightarrow> 'c" ("(_ ;;/ _)" [61,60] 60)
  "_set_return" :: "'a \<Rightarrow> 'b" ("return _" [61] 61)
  "_set_choose2" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE {_ | _}" [31,31] 1000)
  "_set_choose3" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE {_ | _ | _}" [31,31,31] 1000)
  "_set_choose4" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE {_ | _ | _ | _}" [31,31,31,31] 1000)
  "_set_choose5" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE {_ | _ | _ | _ | _}" [31,31,31,31,31] 1000)
  "_set_choose6" :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" ("CHOOSE {_ | _ | _ | _ | _ | _}" [31,31,31,31,31,31] 1000)
  "_set_repeat" :: "pttrn \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" ("REPEAT _ FROM _ DO _ END" [0,0,0] 1000)
  "_set_for" :: "pttrn \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> pttrn \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd"
    ("FOR _ FROM _ TO _ WITH _ := _ DO _ END" [0,0,0,0,0,0] 1000)
  "_set_break" :: "'a \<Rightarrow> 'b" ("BREAK _" [61] 61)
  "_set_next" :: "'a \<Rightarrow> 'b" ("NEXT _" [61] 61)
  "_set_continue" :: 'a ("CONTINUE")
translations
  "assume P" == "CONST SetBasic.test P"
  "x <- c;; d" == "CONST SetMonad.bind c (\<lambda>x. d)"
  "c ;; d" == "CONST SetMonad.bind c (\<lambda>_. d)"
  "return x" == "CONST SetMonad.ret x"
  "CHOOSE {a | b}" == "CONST SetBasic.choice a b"
  "CHOOSE {a | b | c}" == "CONST SetBasic.choice a (CONST SetBasic.choice b c)"
  "CHOOSE {a | b | c | d}" == "CONST SetBasic.choice a (CONST SetBasic.choice b (CONST SetBasic.choice c d))"
  "CHOOSE {a | b | c | d | e}" == "CONST SetBasic.choice a (CONST SetBasic.choice b (CONST SetBasic.choice c (CONST SetBasic.choice d e)))"
  "CHOOSE {a | b | c | d | e | f}" == "CONST SetBasic.choice a (CONST SetBasic.choice b (CONST SetBasic.choice c (CONST SetBasic.choice d (CONST SetBasic.choice e f))))"
  "REPEAT p FROM a DO c END" == "CONST SetBasic.repeat_break (\<lambda>p. c) a"
  "FOR i FROM lo TO hi WITH p := a DO c END" == "CONST SetBasic.range_iter lo hi (\<lambda>i p. c) a"
  "BREAK b" == "CONST SetBasic.break b"
  "NEXT a" == "CONST SetBasic.continue a"
  "CONTINUE" == "CONST SetBasic.continue ()"
end

unbundle no proper_relation_syntax

end
