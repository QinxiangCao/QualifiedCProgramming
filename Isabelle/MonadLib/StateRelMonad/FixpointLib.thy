theory FixpointLib
  imports "./StateRelBasic"
begin

unbundle proper_relation_syntax


named_theorems state_rec_left
named_theorems state_rec_right

named_theorems state_mc_id
named_theorems state_mc_pointwise
named_theorems state_mc_bind
named_theorems state_mc_choice
named_theorems state_mc_rec
named_theorems state_mc_fix
named_theorems state_mc_const
named_theorems state_mc_at

text \<open>
  The four source wrappers below unfold their transparent source definitions.
  Operation dictionaries remain independent, even without SETS_Properties.
  In lawful SETS contexts their equations are proved against the FP exports.
\<close>

context SetsFixedpoints_Operations
begin

definition increasing :: "(nat \<Rightarrow> 'a) \<Rightarrow> bool" where
  "increasing T \<longleftrightarrow> sseq_mono T"

end


locale Set_Fixpoint_Operations =
  SSeq_Continuous_Operations A_full A_empty A_prop_inj A_complement A_intersect A_union
    A_indexed_intersect A_indexed_union A_equiv A_included A_Qaux A_Paux A_conj_aux
    A_imply_aux A_forall_aux A_exists_aux A_inj_aux A_derives_aux
    B_full B_empty B_prop_inj B_complement B_intersect B_union
    B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux
    B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux
  for A_full A_empty A_prop_inj A_complement A_intersect A_union A_indexed_intersect
    A_indexed_union A_equiv A_included A_Qaux A_Paux A_conj_aux A_imply_aux A_forall_aux
    A_exists_aux A_inj_aux A_derives_aux B_full B_empty B_prop_inj B_complement B_intersect
    B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux
    B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux
begin

definition mono where
  "mono f \<longleftrightarrow>
    Proper (A_included \<Rightarrow>\<^sub>r B_included) f"

definition continuous where
  "continuous f \<longleftrightarrow> sseq_continuous f"

definition mono_cont where
  "mono_cont f \<longleftrightarrow> mono f \<and> continuous f"

end

context SetsFixedpoints_Context
begin

lemma increasing_source_equation:
  "SetsFixedpoints_Operations.increasing included T \<longleftrightarrow> sseq_mono T"
  by (simp add: SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def sseq_mono_def)

lemma Lfix_fixpoint':
  "Set_Fixpoint_Operations.mono_cont indexed_union included indexed_union equiv included f \<Longrightarrow>
   equiv (Lfix f) (f (Lfix f))"
proof -
  assume mc: "Set_Fixpoint_Operations.mono_cont
    indexed_union included indexed_union equiv included f"
  have mono: "\<And>x y. included x y \<Longrightarrow> included (f x) (f y)"
    using mc by (auto simp: Set_Fixpoint_Operations.mono_cont_def
        Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def])
  have cont: "sseq_continuous f"
    using mc by (auto simp: Set_Fixpoint_Operations.mono_cont_def
        Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)
  show ?thesis by (rule Lfix_fixpoint[proper_rule_full, OF mono cont])
qed

end

locale state_rel_two_sets =
  A: SetsFixedpoints_Context A_full A_empty A_prop_inj A_complement A_intersect A_union
    A_indexed_intersect A_indexed_union A_equiv A_included A_Qaux A_Paux A_conj_aux
    A_imply_aux A_forall_aux A_exists_aux A_inj_aux A_derives_aux +
  B: SetsFixedpoints_Context B_full B_empty B_prop_inj B_complement B_intersect B_union
    B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux
    B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux
  for A_full A_empty A_prop_inj A_complement A_intersect A_union A_indexed_intersect A_indexed_union A_equiv A_included A_Qaux A_Paux A_conj_aux A_imply_aux A_forall_aux A_exists_aux A_inj_aux A_derives_aux B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux
begin

interpretation AB: Set_Fixpoint_Operations A_full A_empty A_prop_inj A_complement A_intersect A_union A_indexed_intersect A_indexed_union A_equiv A_included A_Qaux A_Paux A_conj_aux A_imply_aux A_forall_aux A_exists_aux A_inj_aux A_derives_aux B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux .
interpretation BB: Set_Fixpoint_Operations B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux .

lemma mono_Lfix:
  assumes fm: "\<And>a. BB.mono (f a)"
    and am: "\<And>b. AB.mono (\<lambda>a. f a b)"
  shows "AB.mono (\<lambda>a. B.Lfix (f a))"
  unfolding Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def]
proof (intro allI impI)
  fix a a'
  assume aa: "A_included a a'"
  show "B_included (B.Lfix (f a)) (B.Lfix (f a'))"
    apply (rule B.Lfix_mono[proper_rule_full])
    using fm am aa by (auto simp: Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def])
qed

lemma Lfix_seq_cont_general:
  assumes fm: "Proper (A_included \<Rightarrow>\<^sub>r (B_included \<Rightarrow>\<^sub>r B_included)) f"
    and fc: "\<And>a. BB.continuous (f a)"
    and ac: "\<And>b. AB.continuous (\<lambda>a. f a b)"
  shows "AB.continuous (\<lambda>a. B.Lfix (f a))"
proof -
  note fm = fm[proper_rule_full]
  have fmono: "BB.mono (f a)" for a
    using fm A.Sets_included_refl by (auto simp: Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def])
  have amono: "AB.mono (\<lambda>a. f a b)" for b
    using fm B.Sets_included_refl by (auto simp: Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def])
  have lm: "B_included (B.Lfix (f a)) (B.Lfix (f a'))" if "A_included a a'" for a a'
    using mono_Lfix[OF fmono amono] that unfolding Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] by blast
  have fixeq: "B_equiv (B.Lfix (f a)) (f a (B.Lfix (f a)))" for a
    by (rule B.Lfix_fixpoint[proper_rule_full])
       (use fmono[of a] fc[of a] in \<open>auto simp: Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def]
          Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def\<close>)
  show ?thesis
    unfolding Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def
  proof (intro allI impI)
    fix T
    assume inc: "SetsFixedpoints_Operations.sseq_mono A_included T"
    have incA: "SetsFixedpoints_Operations.sseq_mono A_included T"
      using inc by assumption
    have Tle: "A_included (T n) (T m)" if "n \<le> m" for n m
      by (rule A.sseq_mono_nat_le[OF incA that])
    let ?L = "\<lambda>n. B.Lfix (f (T n))"
    let ?V = "B_indexed_union ?L"
    have incL: "SetsFixedpoints_Operations.increasing B_included ?L"
      unfolding SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def
      by (intro allI; rule lm; rule Tle; simp)
    have expandA: "B_equiv (f (A_indexed_union T) ?V) (B_indexed_union (\<lambda>n. f (T n) ?V))"
      using ac[of ?V] inc by (auto simp: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def
         
          SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def)
    have expandB: "B_equiv (f (T n) ?V) (B_indexed_union (\<lambda>m. f (T n) (?L m)))" for n
      using fc[of "T n"] incL by (auto simp: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def
         
          SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def)
    have cells: "B_included (f (T n) (?L m)) ?V" for n m
    proof -
      let ?k = "max n m"
      have step: "B_included (f (T n) (?L m)) (f (T ?k) (?L ?k))"
        by (rule fm[OF Tle lm[OF Tle]]) simp_all
      have fixed: "B_included (f (T ?k) (?L ?k)) (?L ?k)"
        using fixeq[of "T ?k"] by (simp add: B.Sets_equiv_Sets_included)
      have "B_included (f (T n) (?L m)) (?L ?k)"
        by (rule B.Sets_included_trans[OF step fixed])
      then show ?thesis
        by (rule B.Sets_included_trans[OF _ B.Sets_included_indexed_union])
    qed
    have rows: "B_included (f (T n) ?V) ?V" for n
    proof -
      have eqle: "B_included (f (T n) ?V) (B_indexed_union (\<lambda>m. f (T n) (?L m)))"
        using expandB[of n] by (simp add: B.Sets_equiv_Sets_included)
      have upper: "B_included (B_indexed_union (\<lambda>m. f (T n) (?L m))) ?V"
        by (rule B.Sets_indexed_union_included) (rule cells)
      show ?thesis by (rule B.Sets_included_trans[OF eqle upper])
    qed
    have closed: "B_included (f (A_indexed_union T) ?V) ?V"
    proof -
      have eqle: "B_included (f (A_indexed_union T) ?V) (B_indexed_union (\<lambda>n. f (T n) ?V))"
        using expandA by (simp add: B.Sets_equiv_Sets_included)
      have upper: "B_included (B_indexed_union (\<lambda>n. f (T n) ?V)) ?V"
        by (rule B.Sets_indexed_union_included) (rule rows)
      show ?thesis by (rule B.Sets_included_trans[OF eqle upper])
    qed
    have finite: "B_included ((f (A_indexed_union T) ^^ n) B_empty) ?V" for n
    proof (induction n)
      case 0 show ?case by (simp add: B.Sets_empty_included)
    next
      case (Suc n)
      have step: "B_included (f (A_indexed_union T) ((f (A_indexed_union T) ^^ n) B_empty))
          (f (A_indexed_union T) ?V)"
        by (rule fm[OF A.Sets_included_refl Suc.IH])
      show ?case using B.Sets_included_trans[OF step closed] by simp
    qed
    have left: "B_included (B.Lfix (f (A_indexed_union T))) ?V"
      by (subst B.Lfix_def; rule B.Sets_indexed_union_included; rule finite)
    have right: "B_included ?V (B.Lfix (f (A_indexed_union T)))"
      by (rule B.Sets_indexed_union_included; rule lm; rule A.Sets_included_indexed_union)
    show "B_equiv (B.Lfix (f (A_indexed_union T))) ?V"
      using left right by (simp add: B.Sets_equiv_Sets_included)
  qed
qed

end

lemma increasing_mono_increasing:
  "SetsFixedpoints_Operations.increasing RA T \<Longrightarrow> Set_Fixpoint_Operations.mono RA RB f \<Longrightarrow> SetsFixedpoints_Operations.increasing RB (\<lambda>n. f (T n))"
  by (auto simp: SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def
      SetsFixedpoints_Operations.sseq_mono_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def])

lemma increasing_program_plus:
  fixes c :: "nat \<Rightarrow> 'a \<Rightarrow> ('s,'b) program"
  assumes "SetsFixedpoints_Operations.increasing (\<le>) c"
  shows "c n \<le> c (n + m)"
proof (induction m)
  case 0 show ?case by simp
next
  case (Suc m)
  have "c (n+m) \<le> c (Suc (n+m))" using assms by (simp add: SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def)
  with Suc.IH show ?case by (auto intro: order_trans)
qed

lemma increasing_program_le:
  fixes c :: "nat \<Rightarrow> 'a \<Rightarrow> ('s,'b) program"
  assumes "n \<le> m" "SetsFixedpoints_Operations.increasing (\<le>) c"
  shows "c n \<le> c m"
  using increasing_program_plus[OF assms(2), of n "m-n"] assms(1) by simp

lemma increasing_program_plus':
  fixes c :: "nat \<Rightarrow> ('s,'b) program"
  assumes "SetsFixedpoints_Operations.increasing (\<le>) c"
  shows "c n \<le> c (n+m)"
proof (induction m)
  case 0 show ?case by simp
next
  case (Suc m)
  have "c (n+m) \<le> c (Suc (n+m))" using assms by (simp add: SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def)
  with Suc.IH show ?case by (auto intro: order_trans)
qed

lemma increasing_program_le':
  fixes c :: "nat \<Rightarrow> ('s,'b) program"
  assumes "n \<le> m" "SetsFixedpoints_Operations.increasing (\<le>) c"
  shows "c n \<le> c m"
  using increasing_program_plus'[OF assms(2), of n "m-n"] assms(1) by simp

lemma mono_intro:
  "(\<And>i. Set_Fixpoint_Operations.mono RX RY (\<lambda>x. f x i)) \<Longrightarrow>
   Set_Fixpoint_Operations.mono RX (\<lambda>p q. \<forall>i. RY (p i) (q i)) f"
  by (auto simp: Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def])

lemma mono_bind:
  "Set_Fixpoint_Operations.mono RX (\<le>) c1 \<Longrightarrow> (\<And>d. Set_Fixpoint_Operations.mono RX (\<le>) (\<lambda>x. c2 x d)) \<Longrightarrow>
   Set_Fixpoint_Operations.mono RX (\<le>) (\<lambda>x. StateRelMonad.bind (c1 x) (c2 x))"
  unfolding Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] le_fun_def le_bool_def StateRelMonad.bind_def by blast

lemma mono_bind':
  fixes c1 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
    and c2 :: "('s,'b) program \<Rightarrow> 'd \<Rightarrow> ('s,'c) program"
  shows "Set_Fixpoint_Operations.mono (\<le>) (\<le>) c1 \<Longrightarrow> (\<And>d. Set_Fixpoint_Operations.mono (\<le>) (\<le>) (\<lambda>x. c2 x d)) \<Longrightarrow>
   Set_Fixpoint_Operations.mono (\<le>) (\<le>) (\<lambda>x. StateRelMonad.bind (c1 x) (c2 x))"
  by (rule mono_bind)

lemma mono_choice:
  "Set_Fixpoint_Operations.mono RX (\<le>) c1 \<Longrightarrow> Set_Fixpoint_Operations.mono RX (\<le>) c2 \<Longrightarrow>
   Set_Fixpoint_Operations.mono RX (\<le>) (\<lambda>x. choice (c1 x) (c2 x))"
  unfolding Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] le_fun_def le_bool_def choice_def by blast

lemma mono_choice':
  fixes c1 c2 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
  shows "Set_Fixpoint_Operations.mono (\<le>) (\<le>) c1 \<Longrightarrow> Set_Fixpoint_Operations.mono (\<le>) (\<le>) c2 \<Longrightarrow>
   Set_Fixpoint_Operations.mono (\<le>) (\<le>) (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule mono_choice)

lemma continuous_intro:
  "(\<And>i. Set_Fixpoint_Operations.continuous UX RX UY EY (\<lambda>x. f x i)) \<Longrightarrow>
   Set_Fixpoint_Operations.continuous UX RX (\<lambda>T i. UY (\<lambda>n. T n i)) (\<lambda>p q. \<forall>i. EY (p i) (q i)) f"
  by (auto simp: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)


context SetsFixedpoints_Context
begin

lemma continuous_const:
  "Set_Fixpoint_Operations.continuous UX RX indexed_union equiv (\<lambda>_. y)"
  unfolding Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def
proof (intro allI impI)
  fix T
  assume "SetsFixedpoints_Operations.sseq_mono RX T"
  have left: "included y (indexed_union (\<lambda>n::nat. y))"
    by (rule Sets_included_indexed_union[where i=0])
  have right: "included (indexed_union (\<lambda>n::nat. y)) y"
    by (rule Sets_indexed_union_included; rule Sets_included_refl)
  show "equiv ((\<lambda>_. y) (UX T)) (indexed_union (\<lambda>n. (\<lambda>_. y) (T n)))"
    using left right by (simp add: Sets_equiv_Sets_included)
qed

end

lemma continuous_const':
  fixes c :: "('s,'c) program"
  shows "Set_Fixpoint_Operations.continuous (\<lambda>T::nat \<Rightarrow> ('s,'b) program. SUP n. T n) (\<le>)
    (\<lambda>T. SUP n. T n) (=) (\<lambda>_. c)"
  by (simp add: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)

context SetsFixedpoints_Context
begin

lemma continuous_bind:
  fixes c1 :: "'a \<Rightarrow> ('s,'d) program"
    and c2 :: "'a \<Rightarrow> 'd \<Rightarrow> ('s,'c) program"
  assumes m1: "Set_Fixpoint_Operations.mono included (\<le>) c1"
    and c1: "Set_Fixpoint_Operations.continuous indexed_union included (\<lambda>T. SUP n. T n) (=) c1"
    and m2: "\<And>d. Set_Fixpoint_Operations.mono included (\<le>) (\<lambda>x. c2 x d)"
    and c2: "\<And>d. Set_Fixpoint_Operations.continuous indexed_union included (\<lambda>T. SUP n. T n) (=) (\<lambda>x. c2 x d)"
  shows "Set_Fixpoint_Operations.continuous indexed_union included (\<lambda>T. SUP n. T n) (=)
    (\<lambda>x. StateRelMonad.bind (c1 x) (c2 x))"
  unfolding Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def
proof (intro allI impI)
  fix T
  assume inc: "SetsFixedpoints_Operations.sseq_mono included T"
  have seq: "sseq_mono T" using inc by assumption
  have E1: "c1 (indexed_union T) = (SUP n. c1 (T n))"
    using c1 inc by (simp add: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)
  have E2: "c2 (indexed_union T) d = (SUP n. c2 (T n) d)" for d
    using c2[of d] inc by (simp add: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)
  show "StateRelMonad.bind (c1 (indexed_union T)) (c2 (indexed_union T)) =
      (SUP n. StateRelMonad.bind (c1 (T n)) (c2 (T n)))"
  proof (intro ext iffI)
    fix s b t
    assume run: "StateRelMonad.bind (c1 (indexed_union T)) (c2 (indexed_union T)) s b t"
    obtain d mid i j where ci: "c1 (T i) s d mid" and cj: "c2 (T j) d mid b t"
      using run by (auto simp: StateRelMonad.bind_def E1 E2 SUP_apply)
    have ti: "included (T i) (T (max i j))"
      by (rule sseq_mono_nat_le[OF seq]) simp
    have tj: "included (T j) (T (max i j))"
      by (rule sseq_mono_nat_le[OF seq]) simp
    have ci': "c1 (T (max i j)) s d mid"
      using m1 ti ci unfolding Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] le_fun_def le_bool_def by blast
    have cj': "c2 (T (max i j)) d mid b t"
      using m2[of d] tj cj unfolding Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] le_fun_def le_bool_def by blast
    have runmax: "StateRelMonad.bind (c1 (T (max i j))) (c2 (T (max i j))) s b t"
      using ci' cj' unfolding StateRelMonad.bind_def by blast
    show "(SUP n. StateRelMonad.bind (c1 (T n)) (c2 (T n))) s b t"
      using runmax by (auto simp: SUP_apply)
  next
    fix s b t
    assume run: "(SUP n. StateRelMonad.bind (c1 (T n)) (c2 (T n))) s b t"
    show "StateRelMonad.bind (c1 (indexed_union T)) (c2 (indexed_union T)) s b t"
      using run by (auto simp: StateRelMonad.bind_def E1 E2 SUP_apply)
  qed
qed

end

lemma continuous_bind':
  fixes c1 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
    and c2 :: "('s,'b) program \<Rightarrow> 'd \<Rightarrow> ('s,'c) program"
  assumes "Set_Fixpoint_Operations.mono (\<le>) (\<le>) c1"
    "Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) c1"
    "\<And>d. Set_Fixpoint_Operations.mono (\<le>) (\<le>) (\<lambda>x. c2 x d)"
    "\<And>d. Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<lambda>x. c2 x d)"
  shows "Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=)
    (\<lambda>x. StateRelMonad.bind (c1 x) (c2 x))"
  by (rule SetsFixedpoints_Context.continuous_bind[OF
        hol_sets_model.model_axioms]; fact)

lemma continuous_choice:
  assumes c1: "Set_Fixpoint_Operations.continuous UX RX (\<lambda>T. SUP n. T n) (=) c1"
    and c2: "Set_Fixpoint_Operations.continuous UX RX (\<lambda>T. SUP n. T n) (=) c2"
  shows "Set_Fixpoint_Operations.continuous UX RX (\<lambda>T. SUP n. T n) (=) (\<lambda>x. choice (c1 x) (c2 x))"
  unfolding Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def
proof (intro allI impI)
  fix T
  assume inc: "SetsFixedpoints_Operations.sseq_mono RX T"
  have E1: "c1 (UX T) = (SUP n. c1 (T n))" using c1 inc by (simp add: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)
  have E2: "c2 (UX T) = (SUP n. c2 (T n))" using c2 inc by (simp add: Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)
  show "choice (c1 (UX T)) (c2 (UX T)) = (SUP n. choice (c1 (T n)) (c2 (T n)))"
    by (auto simp: E1 E2 choice_def fun_eq_iff SUP_apply)
qed

lemma continuous_choice':
  fixes c1 c2 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
  shows "Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) c1 \<Longrightarrow>
    Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) c2 \<Longrightarrow>
    Set_Fixpoint_Operations.continuous (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule continuous_choice)

lemma mono_cont_pointwise [state_mc_pointwise]:
  "(\<And>i. Set_Fixpoint_Operations.mono_cont UX RX UY EY RY (\<lambda>x. f x i)) \<Longrightarrow>
    Set_Fixpoint_Operations.mono_cont UX RX (\<lambda>T i. UY (\<lambda>n. T n i))
      (\<lambda>p q. \<forall>i. EY (p i) (q i)) (\<lambda>p q. \<forall>i. RY (p i) (q i)) f"
  by (auto simp: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)

lemma mono_cont_at [state_mc_at]:
  "Set_Fixpoint_Operations.mono_cont UX RX (\<lambda>T i. UY (\<lambda>n. T n i))
      (\<lambda>p q. \<forall>i. EY (p i) (q i)) (\<lambda>p q. \<forall>i. RY (p i) (q i)) f \<Longrightarrow>
   Set_Fixpoint_Operations.mono_cont UX RX UY EY RY (\<lambda>x. f x i)"
  by (auto simp: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)

context SetsFixedpoints_Context
begin
lemma mono_cont_id [state_mc_id]:
  "Set_Fixpoint_Operations.mono_cont indexed_union included indexed_union equiv included (\<lambda>x. x)"
  by (simp add: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def Sets_equiv_refl)
end

lemma mono_cont_intro:
  fixes f :: "('a \<Rightarrow> ('s,'b) program) \<Rightarrow> 'a \<Rightarrow> ('s,'b) program"
  assumes "\<And>a. Set_Fixpoint_Operations.mono_cont (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<le>) (\<lambda>W. f W a)"
  shows "Set_Fixpoint_Operations.mono_cont (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<le>) f"
  using assms by (auto simp: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def le_fun_def fun_eq_iff SUP_apply)

context SetsFixedpoints_Context
begin
lemma mono_cont_const [state_mc_const]:
  "Set_Fixpoint_Operations.mono_cont UX RX indexed_union equiv included (\<lambda>_. y)"
  by (simp add: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Sets_included_refl continuous_const)
end

lemma mono_cont_const':
  fixes c :: "('s,'c) program"
  shows "Set_Fixpoint_Operations.mono_cont (\<lambda>T::nat \<Rightarrow> ('s,'b) program. SUP n. T n) (\<le>)
    (\<lambda>T. SUP n. T n) (=) (\<le>) (\<lambda>_. c)"
  by (simp add: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] continuous_const')

context SetsFixedpoints_Context
begin
lemma mono_cont_bind [state_mc_bind]:
  assumes "Set_Fixpoint_Operations.mono_cont indexed_union included (\<lambda>T. SUP n. T n) (=) (\<le>) c1"
    "\<And>d. Set_Fixpoint_Operations.mono_cont indexed_union included (\<lambda>T. SUP n. T n) (=) (\<le>) (\<lambda>x. c2 x d)"
  shows "Set_Fixpoint_Operations.mono_cont indexed_union included (\<lambda>T. SUP n. T n) (=) (\<le>)
    (\<lambda>x. StateRelMonad.bind (c1 x) (c2 x))"
  using assms by (auto simp: Set_Fixpoint_Operations.mono_cont_def intro: mono_bind continuous_bind)
end

lemma mono_cont_bind':
  fixes c1 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
    and c2 :: "('s,'b) program \<Rightarrow> 'd \<Rightarrow> ('s,'c) program"
  assumes "Set_Fixpoint_Operations.mono_cont (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<le>) c1"
    "\<And>d. Set_Fixpoint_Operations.mono_cont (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<le>) (\<lambda>x. c2 x d)"
  shows "Set_Fixpoint_Operations.mono_cont (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<le>)
    (\<lambda>x. StateRelMonad.bind (c1 x) (c2 x))"
  using assms by (auto simp: Set_Fixpoint_Operations.mono_cont_def intro: mono_bind continuous_bind')

lemma mono_cont_choice [state_mc_choice]:
  "Set_Fixpoint_Operations.mono_cont UX RX (\<lambda>T. SUP n. T n) (=) (\<le>) c1 \<Longrightarrow>
   Set_Fixpoint_Operations.mono_cont UX RX (\<lambda>T. SUP n. T n) (=) (\<le>) c2 \<Longrightarrow>
   Set_Fixpoint_Operations.mono_cont UX RX (\<lambda>T. SUP n. T n) (=) (\<le>) (\<lambda>x. choice (c1 x) (c2 x))"
  by (auto simp: Set_Fixpoint_Operations.mono_cont_def intro: mono_choice continuous_choice)

lemma mono_cont_choice':
  fixes c1 c2 :: "('s,'b) program \<Rightarrow> ('s,'d) program"
  shows "Set_Fixpoint_Operations.mono_cont (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<le>) c1 \<Longrightarrow>
    Set_Fixpoint_Operations.mono_cont (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<le>) c2 \<Longrightarrow>
    Set_Fixpoint_Operations.mono_cont (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<le>) (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule mono_cont_choice)


context state_rel_two_sets
begin

interpretation AB: Set_Fixpoint_Operations A_full A_empty A_prop_inj A_complement A_intersect A_union A_indexed_intersect A_indexed_union A_equiv A_included A_Qaux A_Paux A_conj_aux A_imply_aux A_forall_aux A_exists_aux A_inj_aux A_derives_aux B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux .
interpretation BB: Set_Fixpoint_Operations B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux .
lemma mono_cont_Lfix [state_mc_fix]:
  assumes fa: "\<And>a. BB.mono_cont (f a)"
    and fb: "\<And>b. AB.mono_cont (\<lambda>a. f a b)"
  shows "AB.mono_cont (\<lambda>a. B.Lfix (f a))"
proof -
  have joint: "B_included (f a b) (f a' b')" if "A_included a a'" "B_included b b'" for a a' b b'
  proof -
    have first: "B_included (f a b) (f a b')"
      using fa[of a] that(2) by (auto simp: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def])
    have second: "B_included (f a b') (f a' b')"
      using fb[of b'] that(1) by (auto simp: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def])
    show ?thesis by (rule B.Sets_included_trans[OF first second])
  qed
  show ?thesis
    unfolding Set_Fixpoint_Operations.mono_cont_def
    apply (intro conjI)
     apply (rule mono_Lfix)
    using fa fb apply (auto simp: Set_Fixpoint_Operations.mono_cont_def)[2]
    apply (rule Lfix_seq_cont_general[proper_rule_full, OF joint])
    using fa fb by (auto simp: Set_Fixpoint_Operations.mono_cont_def)
qed
end

context SetsFixedpoints_Context
begin
lemma Rec_unfold:
  "Set_Fixpoint_Operations.mono_cont indexed_union included indexed_union equiv included f \<Longrightarrow>
   equiv (SetsFixedpoints_Operations.Rec empty indexed_union f) (f (SetsFixedpoints_Operations.Rec empty indexed_union f))"
  unfolding SetsFixedpoints_Operations.Rec_def by (rule Lfix_fixpoint')
end

context state_rel_two_sets
begin

interpretation AB: Set_Fixpoint_Operations A_full A_empty A_prop_inj A_complement A_intersect A_union A_indexed_intersect A_indexed_union A_equiv A_included A_Qaux A_Paux A_conj_aux A_imply_aux A_forall_aux A_exists_aux A_inj_aux A_derives_aux B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux .
interpretation BB: Set_Fixpoint_Operations B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux B_full B_empty B_prop_inj B_complement B_intersect B_union B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux .
lemma Rec_mono:
  "(\<And>a. BB.mono (f a)) \<Longrightarrow>
   (\<And>b. AB.mono (\<lambda>a. f a b)) \<Longrightarrow>
   AB.mono (\<lambda>a. SetsFixedpoints_Operations.Rec B_empty B_indexed_union (f a))"
  unfolding SetsFixedpoints_Operations.Rec_def by (rule mono_Lfix)

lemma Rec_continuous:
  "(\<And>a. BB.mono_cont (f a)) \<Longrightarrow>
   (\<And>b. AB.mono_cont (\<lambda>a. f a b)) \<Longrightarrow>
   AB.continuous (\<lambda>a. SetsFixedpoints_Operations.Rec B_empty B_indexed_union (f a))"
  unfolding SetsFixedpoints_Operations.Rec_def using mono_cont_Lfix by (auto simp: Set_Fixpoint_Operations.mono_cont_def)

lemma mono_cont_Rec [state_mc_rec]:
  "(\<And>a. BB.mono_cont (f a)) \<Longrightarrow>
   (\<And>b. AB.mono_cont (\<lambda>a. f a b)) \<Longrightarrow>
   AB.mono_cont (\<lambda>a. SetsFixedpoints_Operations.Rec B_empty B_indexed_union (f a))"
  unfolding SetsFixedpoints_Operations.Rec_def by (rule mono_cont_Lfix)
end

text \<open>Isabelle-only instances used to discharge concrete loop premises.\<close>

abbreviation native_cont :: "('x::complete_boolean_algebra \<Rightarrow> 'y::complete_lattice) \<Rightarrow> bool" where
  "native_cont f \<equiv> Set_Fixpoint_Operations.mono_cont (\<lambda>T. SUP n. T n) (\<le>) (\<lambda>T. SUP n. T n) (=) (\<le>) f"

lemma native_const [state_mc_const]: "native_cont (\<lambda>_. c)"
  by (simp add: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)

lemma native_id [state_mc_id]: "native_cont (\<lambda>x. x)"
  by (simp add: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def)

lemma native_at: "native_cont (\<lambda>W. W a)"
  by (auto simp: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def le_fun_def SUP_apply image_image)

lemma native_pointwise [state_mc_pointwise]:
  "(\<And>a. native_cont (\<lambda>W. f W a)) \<Longrightarrow> native_cont f"
  by (auto simp: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def le_fun_def fun_eq_iff SUP_apply image_image)

context hol_sets_model
begin
lemma native_bind_model:
  assumes "native_cont (c1 :: 'a \<Rightarrow> ('s,'d) program)"
    "\<And>d. native_cont (\<lambda>x. c2 x d)"
  shows "native_cont (\<lambda>x. StateRelMonad.bind (c1 x) (c2 x))"
  apply (rule SetsFixedpoints_Context.mono_cont_bind[OF model_axioms])
  using assms by auto
end

lemma native_bind:
  "native_cont c1 \<Longrightarrow> (\<And>d. native_cont (\<lambda>x. c2 x d)) \<Longrightarrow>
   native_cont (\<lambda>x. StateRelMonad.bind (c1 x) (c2 x))"
  by (rule hol_sets_model.native_bind_model)

lemma native_choice [state_mc_choice]:
  "native_cont c1 \<Longrightarrow> native_cont c2 \<Longrightarrow> native_cont (\<lambda>x. choice (c1 x) (c2 x))"
  by (rule mono_cont_choice)

lemma native_if:
  "native_cont f \<Longrightarrow> native_cont g \<Longrightarrow> native_cont (\<lambda>x. if P then f x else g x)"
  by (cases P) simp_all

lemma native_CntOrBrk:
  "(\<And>a. native_cont (\<lambda>x. f x a)) \<Longrightarrow> (\<And>b. native_cont (\<lambda>x. g x b)) \<Longrightarrow>
   native_cont (\<lambda>x. case r of by_continue a \<Rightarrow> f x a | by_break b \<Rightarrow> g x b)"
  by (cases r) simp_all

lemma native_Rec_unfold:
  fixes f :: "'x::complete_boolean_algebra \<Rightarrow> 'x"
  assumes "native_cont f"
  shows "SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) f = f (SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) f)"
  unfolding SetsFixedpoints_Operations.Rec_def
  apply (rule SetsFixedpoints_Context.Lfix_fixpoint[proper_rule_full, OF hol_sets_model.model_axioms])
  using assms by (auto simp: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def SetsFixedpoints_Operations.increasing_def SetsFixedpoints_Operations.sseq_mono_def hol_sets_model.source_continuous)

lemma native_prod:
  "(\<And>a b. native_cont (\<lambda>x. f x a b)) \<Longrightarrow>
   native_cont (\<lambda>x. case p of (a,b) \<Rightarrow> f x a b)"
  by (cases p) simp_all

method native_cont_solver =
  (rule native_const | rule native_id | rule native_at |
   (rule native_bind; native_cont_solver) |
   (rule native_choice; native_cont_solver) |
   (rule native_if; native_cont_solver) |
   (rule native_CntOrBrk; native_cont_solver) |
   (rule native_prod; native_cont_solver) |
   (rule native_pointwise; native_cont_solver))

method_setup mono_cont_auto = \<open>
  Scan.succeed (Monad_Methods.mono_cont_method @{const_name Set_Fixpoint_Operations.mono_cont}
    [("bind", [@{const_name Monad.bind}, @{const_name StateRelMonad.bind}]),
     ("choice", [@{const_name choice}]), ("rec", [@{const_name SetsFixedpoints_Operations.Rec}]),
     ("fix", [@{const_name SetsFixedpoints_Operations.Lfix}])]
    [("id", @{named_theorems state_mc_id}),
      ("pointwise", @{named_theorems state_mc_pointwise}),
      ("bind", @{named_theorems state_mc_bind}),
      ("choice", @{named_theorems state_mc_choice}),
      ("rec", @{named_theorems state_mc_rec}),
      ("fix", @{named_theorems state_mc_fix}),
      ("const", @{named_theorems state_mc_const}),
      ("at", @{named_theorems state_mc_at})])
\<close> "Source-shaped monotonicity and continuity proof search over active dictionaries"
method_setup unfold_rec = \<open>
  Scan.optional (Scan.lift (Args.$$$ "in" |-- Args.name) >> SOME) NONE >>
    Monad_Methods.rec_method [(@{const_name SetsFixedpoints_Operations.Rec}, 3)]
      @{named_theorems state_rec_left} @{named_theorems state_rec_right}
      (Monad_Methods.mono_cont_method @{const_name Set_Fixpoint_Operations.mono_cont}
    [("bind", [@{const_name Monad.bind}, @{const_name StateRelMonad.bind}]),
     ("choice", [@{const_name choice}]), ("rec", [@{const_name SetsFixedpoints_Operations.Rec}]),
     ("fix", [@{const_name SetsFixedpoints_Operations.Lfix}])]
    [("id", @{named_theorems state_mc_id}),
      ("pointwise", @{named_theorems state_mc_pointwise}),
      ("bind", @{named_theorems state_mc_bind}),
      ("choice", @{named_theorems state_mc_choice}),
      ("rec", @{named_theorems state_mc_rec}),
      ("fix", @{named_theorems state_mc_fix}),
      ("const", @{named_theorems state_mc_const}),
      ("at", @{named_theorems state_mc_at})])
\<close> "Unfold exactly a top-level SetsFixedpoints_Operations.Rec side after proving its source continuity premise"
method_setup unfold_rec_in = \<open>
  Scan.lift Args.name >> (fn name =>
    Monad_Methods.rec_method [(@{const_name SetsFixedpoints_Operations.Rec}, 3)]
      @{named_theorems state_rec_left} @{named_theorems state_rec_right}
      (Monad_Methods.mono_cont_method @{const_name Set_Fixpoint_Operations.mono_cont}
    [("bind", [@{const_name Monad.bind}, @{const_name StateRelMonad.bind}]),
     ("choice", [@{const_name choice}]), ("rec", [@{const_name SetsFixedpoints_Operations.Rec}]),
     ("fix", [@{const_name SetsFixedpoints_Operations.Lfix}])]
    [("id", @{named_theorems state_mc_id}),
      ("pointwise", @{named_theorems state_mc_pointwise}),
      ("bind", @{named_theorems state_mc_bind}),
      ("choice", @{named_theorems state_mc_choice}),
      ("rec", @{named_theorems state_mc_rec}),
      ("fix", @{named_theorems state_mc_fix}),
      ("const", @{named_theorems state_mc_const}),
      ("at", @{named_theorems state_mc_at})]) (SOME name))
\<close> "Unfold a top-level SetsFixedpoints_Operations.Rec side in the selected fact"

lemma whileb_unfold:
  "while cond body = while_f cond body (while cond body)"
proof -
  have cont: "native_cont (while_f cond body)"
    unfolding while_f_def by native_cont_solver
  show ?thesis unfolding while_def by (rule native_Rec_unfold[OF cont])
qed

lemma whileretb_unfold:
  "whileret cond body = whileret_f cond body (whileret cond body)"
proof -
  have cont: "native_cont (whileret_f cond body)"
    unfolding whileret_f_def by native_cont_solver
  show ?thesis unfolding whileret_def by (rule native_Rec_unfold[OF cont])
qed

lemma while_unfold:
  "whileP cond body = whileP_f cond body (whileP cond body)"
proof -
  have cont: "native_cont (whileP_f cond body)"
    unfolding whileP_f_def by native_cont_solver
  show ?thesis unfolding whileP_def by (rule native_Rec_unfold[OF cont])
qed

lemma whileret_unfold:
  "whileretP cond body = whileretP_f cond body (whileretP cond body)"
proof -
  have cont: "native_cont (whileretP_f cond body)"
    unfolding whileretP_f_def by native_cont_solver
  show ?thesis unfolding whileretP_def by (rule native_Rec_unfold[OF cont])
qed

lemma Repeat_unfold:
  "Repeat body = Repeat_f body (Repeat body)"
proof -
  have cont: "native_cont (Repeat_f body)"
    unfolding Repeat_f_def by native_cont_solver
  show ?thesis unfolding Repeat_def by (rule native_Rec_unfold[OF cont])
qed

lemma repeat_break_unfold:
  "repeat_break body = repeat_break_f body (repeat_break body)"
proof -
  have cont: "native_cont (repeat_break_f body)"
    unfolding repeat_break_f_def by native_cont_solver
  show ?thesis unfolding repeat_break_def by (rule native_Rec_unfold[OF cont])
qed

lemma repeat_break_noin_unfold:
  "repeat_break_noin body = repeat_break_f_noinput body (repeat_break_noin body)"
proof -
  have cont: "native_cont (repeat_break_f_noinput body)"
    unfolding repeat_break_f_noinput_def by native_cont_solver
  show ?thesis unfolding repeat_break_noin_def by (rule native_Rec_unfold[OF cont])
qed

lemma range_iter_unfold_aux:
  "(\<lambda>(lo,a). range_iter lo hi body a) =
    range_iter_f hi body (\<lambda>(lo,a). range_iter lo hi body a)"
proof -
  have cont: "native_cont (range_iter_f hi body)"
    unfolding range_iter_f_def by native_cont_solver
  show ?thesis unfolding range_iter_def by (simp only: case_prod_eta; rule native_Rec_unfold[OF cont])
qed

lemma range_iter_unfold:
  "range_iter lo hi body a = choice
    (StateRelMonad.bind (test' (lo < hi)) (\<lambda>_. StateRelMonad.bind (body lo a)
      (\<lambda>b. range_iter (lo+1) hi body b)))
    (StateRelMonad.bind (test' (lo \<ge> hi)) (\<lambda>_. StateRelMonad.ret a))"
  using fun_cong[OF range_iter_unfold_aux[of hi body], of "(lo,a)"]
  by (simp add: range_iter_f_def)

lemma range_iter_break_unfold_aux:
  "(\<lambda>(lo,a). range_iter_break lo hi body a) =
    range_iter_break_f hi body (\<lambda>(lo,a). range_iter_break lo hi body a)"
proof -
  have cont: "native_cont (range_iter_break_f hi body)"
    unfolding range_iter_break_f_def by native_cont_solver
  show ?thesis unfolding range_iter_break_def by (simp only: case_prod_eta; rule native_Rec_unfold[OF cont])
qed

lemma range_iter_break_unfold:
  "range_iter_break lo hi body a = choice
    (StateRelMonad.bind (test' (lo < hi)) (\<lambda>_. StateRelMonad.bind (body lo a)
      (\<lambda>ab. case ab of by_continue a' \<Rightarrow> range_iter_break (lo+1) hi body a' | by_break b \<Rightarrow> break b)))
    (StateRelMonad.bind (test' (lo \<ge> hi)) (\<lambda>_. continue a))"
  using fun_cong[OF range_iter_break_unfold_aux[of hi body], of "(lo,a)"]
  by (simp add: range_iter_break_f_def)

lemma forset_unfold_aux:
  "function_Rec (forset_f body) = forset_f body (\<lambda>universe. forset universe body)"
proof -
  have cont: "native_cont (forset_f body)"
    unfolding forset_f_def by native_cont_solver
  show ?thesis unfolding forset_def by (rule native_Rec_unfold[OF cont])
qed

lemma forset_unfold:
  "forset universe body = choice
    (StateRelMonad.bind (get (\<lambda>_ a. universe a)) (\<lambda>a.
      StateRelMonad.bind (body a) (\<lambda>_. forset (\<lambda>x. universe x \<and> x \<noteq> a) body)))
    (StateRelMonad.bind (test' (universe = (\<lambda>_. False))) (\<lambda>_. StateRelMonad.ret ()))"
  using fun_cong[OF forset_unfold_aux[of body], of universe]
  by (simp add: forset_def forset_f_def)

lemmas source_loop_equations =
  whileb_unfold[unfolded while_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  whileretb_unfold[unfolded whileret_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  while_unfold[unfolded whileP_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  fun_cong[OF whileret_unfold, unfolded whileretP_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  Repeat_unfold[unfolded Repeat_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  fun_cong[OF repeat_break_unfold, unfolded repeat_break_f_def, folded dictionary_bind_evaluation dictionary_ret_evaluation]
  forset_unfold[folded dictionary_bind_evaluation dictionary_ret_evaluation]

method_setup unfold_loop = \<open>
  Scan.optional (Scan.lift (Args.$$$ "in" |-- Args.name) >> SOME) NONE >>
    Monad_Methods.loop_method @{thms source_loop_equations}
\<close> "Expand the first instance of each source loop rule in source order"

method_setup unfold_loop_in = \<open>
  Scan.lift Args.name >> (fn name => Monad_Methods.loop_method @{thms source_loop_equations} (SOME name))
\<close> "Expand source loop instances in one selected StateRel fact"

lemma native_application [state_mc_at]:
  "native_cont f \<Longrightarrow> native_cont (\<lambda>x. f x i)"
  by (auto simp: Set_Fixpoint_Operations.mono_cont_def Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] Set_Fixpoint_Operations.continuous_def SSeq_Continuous_Operations.sseq_continuous_def le_fun_def fun_eq_iff SUP_apply SUP_image comp_def)
lemmas [state_mc_bind] = native_bind[folded dictionary_bind_evaluation]
context SetsFixedpoints_Context
begin
lemmas [state_mc_bind] = mono_cont_bind[folded dictionary_bind_evaluation]

lemma source_Rec_left [state_rec_left]:
  "Set_Fixpoint_Operations.mono_cont indexed_union included indexed_union equiv included f \<Longrightarrow>
   (equiv (SetsFixedpoints_Operations.Rec empty indexed_union f) rhs \<longleftrightarrow> equiv (f (SetsFixedpoints_Operations.Rec empty indexed_union f)) rhs)"
  by (meson Rec_unfold Sets_equiv_sym Sets_equiv_trans)
lemma source_Rec_right [state_rec_right]:
  "Set_Fixpoint_Operations.mono_cont indexed_union included indexed_union equiv included f \<Longrightarrow>
   (equiv lhs (SetsFixedpoints_Operations.Rec empty indexed_union f) \<longleftrightarrow> equiv lhs (f (SetsFixedpoints_Operations.Rec empty indexed_union f)))"
  by (meson Rec_unfold Sets_equiv_sym Sets_equiv_trans)
end

lemma native_source_Rec_left [state_rec_left]:
  "native_cont f \<Longrightarrow>
   (SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) f = rhs \<longleftrightarrow>
    f (SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) f) = rhs)"
  by (metis native_Rec_unfold)
lemma native_source_Rec_right [state_rec_right]:
  "native_cont f \<Longrightarrow>
   (lhs = SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) f \<longleftrightarrow>
    lhs = f (SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) f))"
  by (metis native_Rec_unfold)

lemma native_nested_Rec [state_mc_rec]:
  fixes f :: "'x::complete_boolean_algebra \<Rightarrow> 'y::complete_boolean_algebra \<Rightarrow> 'y"
  assumes first: "\<And>x. native_cont (f x)" and second: "\<And>y. native_cont (\<lambda>x. f x y)"
  shows "native_cont (\<lambda>x. SetsFixedpoints_Operations.Rec Orderings.bot (\<lambda>T. SUP n. T n) (f x))"
  apply (rule state_rel_two_sets.mono_cont_Rec)
    apply (unfold state_rel_two_sets_def; intro conjI; rule hol_sets_model.model_axioms)
   apply (rule first)
  by (rule second)
lemmas [state_mc_fix] = native_nested_Rec[unfolded SetsFixedpoints_Operations.Rec_def]

local_setup \<open>Monad_Methods.register_methods "StateRel"
  [("unfold_loop", "FixpointLib.unfold_loop"),
   ("unfold_loop_in", "FixpointLib.unfold_loop_in"),
   ("mono_cont_auto", "FixpointLib.mono_cont_auto"),
   ("unfold_rec", "FixpointLib.unfold_rec"),
   ("unfold_rec_in", "FixpointLib.unfold_rec_in")]\<close>

unbundle no proper_relation_syntax

end
