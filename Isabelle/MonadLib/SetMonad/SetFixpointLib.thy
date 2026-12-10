theory SetFixpointLib
  imports SetBasic
begin

text \<open>The five SETS operations Rec, increasing, mono, continuous and
  mono_cont share their existing general definitions. They do not mention
  StateRel programs or assume state-carrier laws.\<close>

lemmas Lfix_fixpoint' = SetsFixedpoints_Context.Lfix_fixpoint'
lemmas increasing_mono_increasing = FixpointLib.increasing_mono_increasing

lemma increasing_program_plus:
  fixes c :: "nat \<Rightarrow> 'a \<Rightarrow> 'b program"
  assumes "SetsFixedpoints_Operations.increasing (\<le>) c"
  shows "c n \<le> c (n+m)"
proof (induction m)
  case 0 show ?case by simp
next
  case (Suc m)
  have "c (n+m) \<le> c (Suc (n+m))" using assms
    by (simp add: SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def)
  with Suc.IH show ?case by (auto intro: order_trans)
qed
lemma increasing_program_le:
  fixes c :: "nat \<Rightarrow> 'a \<Rightarrow> 'b program"
  assumes "n \<le> m" "SetsFixedpoints_Operations.increasing (\<le>) c"
  shows "c n \<le> c m"
  using increasing_program_plus[OF assms(2), of n "m-n"] assms(1) by simp
lemma increasing_program_plus':
  fixes c :: "nat \<Rightarrow> 'b program"
  assumes "SetsFixedpoints_Operations.increasing (\<le>) c"
  shows "c n \<le> c (n+m)"
proof (induction m)
  case 0 show ?case by simp
next
  case (Suc m)
  have "c (n+m) \<le> c (Suc (n+m))" using assms
    by (simp add: SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def)
  with Suc.IH show ?case by (auto intro: order_trans)
qed
lemma increasing_program_le':
  fixes c :: "nat \<Rightarrow> 'b program"
  assumes "n \<le> m" "SetsFixedpoints_Operations.increasing (\<le>) c"
  shows "c n \<le> c m"
  using increasing_program_plus'[OF assms(2), of n "m-n"] assms(1) by simp

lemmas mono_intro = FixpointLib.mono_intro
lemma mono_bind:
  "Set_Fixpoint_Operations.mono RX (\<le>) c1 \<Longrightarrow>
    (\<And>d. Set_Fixpoint_Operations.mono RX (\<le>) (\<lambda>x. c2 x d)) \<Longrightarrow>
    Set_Fixpoint_Operations.mono RX (\<le>) (\<lambda>x. SetMonad.bind (c1 x) (c2 x))"
  unfolding Set_Fixpoint_Operations.mono_def Proper_def respectful_def SetMonad.bind_def le_fun_def le_bool_def by blast
lemma mono_bind':
  fixes c1 :: "'b program \<Rightarrow> 'd program" and c2 :: "'b program \<Rightarrow> 'd \<Rightarrow> 'b program"
  shows "Set_Fixpoint_Operations.mono (\<le>) (\<le>) c1 \<Longrightarrow>
    (\<And>d. Set_Fixpoint_Operations.mono (\<le>) (\<le>) (\<lambda>x. c2 x d)) \<Longrightarrow>
    Set_Fixpoint_Operations.mono (\<le>) (\<le>) (\<lambda>x. SetMonad.bind (c1 x) (c2 x))"
  by (rule mono_bind)
lemma mono_choice:
  "Set_Fixpoint_Operations.mono RX (\<le>) c1 \<Longrightarrow> Set_Fixpoint_Operations.mono RX (\<le>) c2 \<Longrightarrow>
    Set_Fixpoint_Operations.mono RX (\<le>) (\<lambda>x. choice (c1 x) (c2 x))"
  unfolding Set_Fixpoint_Operations.mono_def Proper_def respectful_def choice_def le_fun_def le_bool_def by blast
lemma mono_choice':
  fixes c1 c2 :: "'b program \<Rightarrow> 'd program"
  shows "Set_Fixpoint_Operations.mono (\<le>) (\<le>) c1 \<Longrightarrow> Set_Fixpoint_Operations.mono (\<le>) (\<le>) c2 \<Longrightarrow>
    Set_Fixpoint_Operations.mono (\<le>) (\<le>) (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule mono_choice)

lemmas continuous_intro = FixpointLib.continuous_intro
lemmas continuous_const = SetsFixedpoints_Context.continuous_const
lemma continuous_const':
  fixes f :: "'c program"
  shows "Set_Fixpoint_Operations.continuous (\<lambda>T::nat \<Rightarrow> 'b program. SUP n. T n) (\<le>)
    (\<lambda>T. SUP n. T n) (=) (\<lambda>_. f)"
  by (simp add: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)

context SetsFixedpoints_Context
begin
lemma set_continuous_bind:
  fixes c1 :: "'a \<Rightarrow> 'd program" and c2 :: "'a \<Rightarrow> 'd \<Rightarrow> 'c program"
  assumes m1: "Set_Fixpoint_Operations.mono included (\<le>) c1"
    and c1: "Set_Fixpoint_Operations.continuous indexed_union included (\<lambda>T. SUP n. T n) (=) c1"
    and m2: "\<And>d. Set_Fixpoint_Operations.mono included (\<le>) (\<lambda>x. c2 x d)"
    and c2: "\<And>d. Set_Fixpoint_Operations.continuous indexed_union included (\<lambda>T. SUP n. T n) (=) (\<lambda>x. c2 x d)"
  shows "Set_Fixpoint_Operations.continuous indexed_union included (\<lambda>T. SUP n. T n) (=)
    (\<lambda>x. SetMonad.bind (c1 x) (c2 x))"
  unfolding Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def
proof (intro allI impI)
  fix T assume inc: "SetsFixedpoints_Operations.sseq_mono included T"
  have E1: "c1 (indexed_union T) = (SUP n. c1 (T n))"
    using c1 inc by (simp add: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)
  have E2: "c2 (indexed_union T) d = (SUP n. c2 (T n) d)" for d
    using c2[of d] inc by (simp add: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)
  show "SetMonad.bind (c1 (indexed_union T)) (c2 (indexed_union T)) =
    (SUP n. SetMonad.bind (c1 (T n)) (c2 (T n)))"
  proof (intro ext iffI)
    fix b assume run: "SetMonad.bind (c1 (indexed_union T)) (c2 (indexed_union T)) b"
    obtain d i j where ci: "c1 (T i) d" and cj: "c2 (T j) d b"
      using run by (auto simp: SetMonad.bind_def E1 E2 SUP_apply)
    have ti: "included (T i) (T (max i j))" by (rule sseq_mono_nat_le[OF inc]) simp
    have tj: "included (T j) (T (max i j))" by (rule sseq_mono_nat_le[OF inc]) simp
    have ci': "c1 (T (max i j)) d" using m1 ti ci
      unfolding Set_Fixpoint_Operations.mono_def Proper_def respectful_def le_fun_def le_bool_def by blast
    have cj': "c2 (T (max i j)) d b" using m2[of d] tj cj
      unfolding Set_Fixpoint_Operations.mono_def Proper_def respectful_def le_fun_def le_bool_def by blast
    show "(SUP n. SetMonad.bind (c1 (T n)) (c2 (T n))) b"
      using ci' cj' by (auto simp: SUP_apply SetMonad.bind_def)
  next
    fix b assume "(SUP n. SetMonad.bind (c1 (T n)) (c2 (T n))) b"
    then show "SetMonad.bind (c1 (indexed_union T)) (c2 (indexed_union T)) b"
      by (auto simp: SetMonad.bind_def E1 E2 SUP_apply)
  qed
qed
end

lemmas continuous_bind = SetsFixedpoints_Context.set_continuous_bind
lemma continuous_bind':
  fixes c1 :: "'b program \<Rightarrow> 'd program" and c2 :: "'b program \<Rightarrow> 'd \<Rightarrow> 'b program"
  shows "Set_Fixpoint_Operations.mono (\<le>) (\<le>) c1 \<Longrightarrow>
    Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) c1 \<Longrightarrow>
    (\<And>d. Set_Fixpoint_Operations.mono (\<le>) (\<le>) (\<lambda>x. c2 x d)) \<Longrightarrow>
    (\<And>d. Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<lambda>x. c2 x d)) \<Longrightarrow>
    Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=)
      (\<lambda>x. SetMonad.bind (c1 x) (c2 x))"
  by (rule continuous_bind[OF hol_sets_model.model_axioms]; assumption)
lemma continuous_choice:
  "Set_Fixpoint_Operations.continuous UX RX (\<lambda>T. SUP n. T n) (=) c1 \<Longrightarrow>
    Set_Fixpoint_Operations.continuous UX RX (\<lambda>T. SUP n. T n) (=) c2 \<Longrightarrow>
    Set_Fixpoint_Operations.continuous UX RX (\<lambda>T. SUP n. T n) (=) (\<lambda>x. choice (c1 x) (c2 x))"
  by (auto simp: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def
      choice_def fun_eq_iff SUP_apply)
lemma continuous_choice':
  fixes c1 c2 :: "'b program \<Rightarrow> 'd program"
  shows "Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) c1 \<Longrightarrow>
    Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) c2 \<Longrightarrow>
    Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule continuous_choice)

lemmas mono_cont_pointwise = FixpointLib.mono_cont_pointwise
lemmas mono_cont_at = FixpointLib.mono_cont_at
lemmas mono_cont_id = SetsFixedpoints_Context.mono_cont_id
lemma mono_cont_intro:
  fixes f :: "('a \<Rightarrow> 'b program) \<Rightarrow> 'a \<Rightarrow> 'b program"
  shows "(\<And>a. native_cont (\<lambda>W. f W a)) \<Longrightarrow> native_cont f"
  by (rule native_pointwise)
lemmas mono_cont_const = SetsFixedpoints_Context.mono_cont_const
lemma mono_cont_const':
  fixes f :: "'c program"
  shows "native_cont (\<lambda>W::'b program. f)" by (rule native_const)

context SetsFixedpoints_Context
begin
lemma set_mono_cont_bind:
  "Set_Fixpoint_Operations.mono_cont indexed_union included (\<lambda>T. SUP n. T n) (=) (\<le>) c1 \<Longrightarrow>
    (\<And>d. Set_Fixpoint_Operations.mono_cont indexed_union included (\<lambda>T. SUP n. T n) (=) (\<le>) (\<lambda>x. c2 x d)) \<Longrightarrow>
    Set_Fixpoint_Operations.mono_cont indexed_union included (\<lambda>T. SUP n. T n) (=) (\<le>)
      (\<lambda>x. SetMonad.bind (c1 x) (c2 x))"
  unfolding Set_Fixpoint_Operations.mono_cont_def
  by (blast intro: SetFixpointLib.mono_bind set_continuous_bind)
end
lemmas mono_cont_bind = SetsFixedpoints_Context.set_mono_cont_bind
lemma mono_cont_bind':
  fixes c1 :: "'b program \<Rightarrow> 'd program" and c2 :: "'b program \<Rightarrow> 'd \<Rightarrow> 'b program"
  shows "native_cont c1 \<Longrightarrow> (\<And>d. native_cont (\<lambda>x. c2 x d)) \<Longrightarrow>
    native_cont (\<lambda>x. SetMonad.bind (c1 x) (c2 x))"
  by (rule mono_cont_bind[OF hol_sets_model.model_axioms]; assumption)
lemma mono_cont_choice:
  "Set_Fixpoint_Operations.mono_cont UX RX (\<lambda>T. SUP n. T n) (=) (\<le>) c1 \<Longrightarrow>
    Set_Fixpoint_Operations.mono_cont UX RX (\<lambda>T. SUP n. T n) (=) (\<le>) c2 \<Longrightarrow>
    Set_Fixpoint_Operations.mono_cont UX RX (\<lambda>T. SUP n. T n) (=) (\<le>) (\<lambda>x. choice (c1 x) (c2 x))"
  unfolding Set_Fixpoint_Operations.mono_cont_def by (blast intro: mono_choice continuous_choice)
lemma mono_cont_choice':
  fixes c1 c2 :: "'b program \<Rightarrow> 'd program"
  shows "native_cont c1 \<Longrightarrow> native_cont c2 \<Longrightarrow> native_cont (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule mono_cont_choice)
lemmas mono_Lfix = state_rel_two_sets.mono_Lfix
lemmas Lfix_seq_cont_general = state_rel_two_sets.Lfix_seq_cont_general
lemmas mono_cont_Lfix = state_rel_two_sets.mono_cont_Lfix
lemmas Rec_unfold = SetsFixedpoints_Context.Rec_unfold
lemmas Rec_mono = state_rel_two_sets.Rec_mono
lemmas Rec_continuous = state_rel_two_sets.Rec_continuous
lemmas mono_cont_Rec = state_rel_two_sets.mono_cont_Rec

lemma set_native_bind:
  "native_cont (c1::'a::complete_boolean_algebra \<Rightarrow> 'd program) \<Longrightarrow>
    (\<And>d. native_cont (\<lambda>x. c2 x d)) \<Longrightarrow> native_cont (\<lambda>x. SetMonad.bind (c1 x) (c2 x))"
  by (rule mono_cont_bind[OF hol_sets_model.model_axioms]; assumption)

method set_cont_solver =
  (assumption | rule FixpointLib.native_const | rule FixpointLib.native_id | rule FixpointLib.native_at |
    (rule set_native_bind; set_cont_solver) | (rule mono_cont_choice; set_cont_solver) |
    (rule FixpointLib.native_CntOrBrk; set_cont_solver) | (rule FixpointLib.native_if; set_cont_solver) |
    (rule FixpointLib.native_prod; set_cont_solver) | (rule FixpointLib.native_pointwise; set_cont_solver))

named_theorems set_mc_id
named_theorems set_mc_pointwise
named_theorems set_mc_bind
named_theorems set_mc_choice
named_theorems set_mc_rec
named_theorems set_mc_fix
named_theorems set_mc_const
named_theorems set_mc_at
named_theorems set_rec_left
named_theorems set_rec_right
lemmas [set_mc_id] = FixpointLib.native_id
lemmas [set_mc_pointwise] = mono_cont_pointwise FixpointLib.native_pointwise
lemmas [set_mc_bind] = set_native_bind
lemmas [set_mc_choice] = mono_cont_choice
lemmas [set_mc_rec] = FixpointLib.native_nested_Rec
lemmas [set_mc_fix] = FixpointLib.native_nested_Rec[unfolded SetsFixedpoints_Operations.Rec_def]
lemmas [set_mc_const] = FixpointLib.native_const
lemmas [set_mc_at] = mono_cont_at FixpointLib.native_at FixpointLib.native_application
lemmas [set_rec_left] = FixpointLib.native_source_Rec_left
lemmas [set_rec_right] = FixpointLib.native_source_Rec_right

context SetsFixedpoints_Context
begin
lemmas [set_mc_id] = mono_cont_id
lemmas [set_mc_const] = mono_cont_const
lemmas [set_mc_bind] = set_mono_cont_bind
lemmas [set_rec_left] = source_Rec_left
lemmas [set_rec_right] = source_Rec_right
end
context state_rel_two_sets
begin
lemmas [set_mc_rec] = mono_cont_Rec
lemmas [set_mc_fix] = mono_cont_Lfix
end

ML \<open>
structure Set_Fixpoint_Methods =
struct
val operations = [("bind", [@{const_name Monad.bind}, @{const_name SetMonad.bind}]),
  ("choice", [@{const_name SetBasic.choice}]),
  ("rec", [@{const_name SetsFixedpoints_Operations.Rec}]),
  ("fix", [@{const_name SetsFixedpoints_Operations.Lfix}])];
val groups = [("id", @{named_theorems set_mc_id}), ("pointwise", @{named_theorems set_mc_pointwise}),
  ("bind", @{named_theorems set_mc_bind}), ("choice", @{named_theorems set_mc_choice}),
  ("rec", @{named_theorems set_mc_rec}), ("fix", @{named_theorems set_mc_fix}),
  ("const", @{named_theorems set_mc_const}), ("at", @{named_theorems set_mc_at})];
val solve = Monad_Methods.mono_cont_method @{const_name Set_Fixpoint_Operations.mono_cont} operations groups;
fun unfold_rec selected = Monad_Methods.rec_method [(@{const_name SetsFixedpoints_Operations.Rec}, 3)]
  @{named_theorems set_rec_left} @{named_theorems set_rec_right} solve selected;
end;
\<close>
method_setup mono_cont_auto = \<open>Scan.succeed Set_Fixpoint_Methods.solve\<close>
  "Source-shaped Set monotonicity and continuity search"
method_setup unfold_rec = \<open>
  Scan.optional (Scan.lift (Args.$$$ "in" |-- Args.name) >> SOME) NONE
    >> Set_Fixpoint_Methods.unfold_rec
\<close> "Unfold a top-level Set Rec after proving its continuity premise"
method_setup unfold_rec_in = \<open>
  Scan.lift Args.name >> (Set_Fixpoint_Methods.unfold_rec o SOME)
\<close> "Unfold a top-level Set Rec in a selected fact"

lemma repeat_break_unfold:
  "repeat_break body = (\<lambda>a. SetMonad.bind (body a) (\<lambda>x. case x of
    by_continue a' \<Rightarrow> repeat_break body a' | by_break b \<Rightarrow> SetMonad.ret b))"
  unfolding repeat_break_def
  apply (subst FixpointLib.native_Rec_unfold)
   apply (unfold repeat_break_f_def; set_cont_solver)
  by (simp add: SetBasic.repeat_break_f_def fun_eq_iff)
lemma range_iter_unfold_aux:
  "(\<lambda>(lo,a). range_iter lo hi body a) = (\<lambda>(lo,a). choice
    (SetMonad.bind (test (lo < hi)) (\<lambda>_. SetMonad.bind (body lo a) (\<lambda>a'. range_iter (lo+1) hi body a')))
    (SetMonad.bind (test (hi \<le> lo)) (\<lambda>_. SetMonad.ret a)))"
  unfolding range_iter_def
  apply (subst FixpointLib.native_Rec_unfold)
   apply (unfold range_iter_f_def; set_cont_solver)
  by (simp add: SetBasic.range_iter_f_def fun_eq_iff)
lemma range_iter_unfold:
  "range_iter lo hi body = (\<lambda>a. choice
    (SetMonad.bind (test (lo < hi)) (\<lambda>_. SetMonad.bind (body lo a) (\<lambda>a'. range_iter (lo+1) hi body a')))
    (SetMonad.bind (test (hi \<le> lo)) (\<lambda>_. SetMonad.ret a)))"
proof (rule ext)
  fix a
  show "range_iter lo hi body a = choice
    (SetMonad.bind (test (lo < hi)) (\<lambda>_. SetMonad.bind (body lo a) (\<lambda>a'. range_iter (lo+1) hi body a')))
    (SetMonad.bind (test (hi \<le> lo)) (\<lambda>_. SetMonad.ret a))"
    using fun_cong[OF range_iter_unfold_aux[where hi=hi and body=body], where x="(lo,a)"] by simp
qed
lemma range_iter_break_unfold_aux:
  "(\<lambda>(i,a). range_iter_break i hi body a) = (\<lambda>(i,a). choice
    (SetMonad.bind (test (i < hi)) (\<lambda>_. SetMonad.bind (body i a) (\<lambda>res. case res of
      by_continue a' \<Rightarrow> range_iter_break (i+1) hi body a' | by_break b \<Rightarrow> break b)))
    (SetMonad.bind (test (hi \<le> i)) (\<lambda>_. continue a)))"
  unfolding range_iter_break_def
  apply (subst FixpointLib.native_Rec_unfold)
   apply (unfold range_iter_break_f_def; set_cont_solver)
  by (simp add: SetBasic.range_iter_break_f_def fun_eq_iff)
lemma range_iter_break_unfold:
  "(\<lambda>a. range_iter_break lo hi body a) = (\<lambda>a. choice
    (SetMonad.bind (test (lo < hi)) (\<lambda>_. SetMonad.bind (body lo a) (\<lambda>res. case res of
      by_continue a' \<Rightarrow> range_iter_break (lo+1) hi body a' | by_break b \<Rightarrow> break b)))
    (SetMonad.bind (test (hi \<le> lo)) (\<lambda>_. continue a)))"
  unfolding SetBasic.range_iter_break_def
  apply (subst FixpointLib.native_Rec_unfold)
   apply (unfold SetBasic.range_iter_break_f_def; set_cont_solver)
  by (simp add: SetBasic.range_iter_break_f_def fun_eq_iff)

end
