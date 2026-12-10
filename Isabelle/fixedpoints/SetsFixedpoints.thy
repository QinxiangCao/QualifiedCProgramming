theory SetsFixedpoints
  imports "./AllFramework"
begin

unbundle proper_relation_syntax


locale SetsFixedpoints_Operations = Sets full empty prop_inj complement
    intersect union equiv included indexed_intersect indexed_union Qaux Paux conj_aux
    imply_aux forall_aux exists_aux inj_aux derives_aux
  for full :: 'a and empty :: 'a and prop_inj :: "bool \<Rightarrow> 'a"
    and complement :: "'a \<Rightarrow> 'a" and intersect :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and union :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and indexed_intersect :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a"
    and indexed_union :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a"
    and equiv :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and included :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and Qaux :: "('a \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('a \<Rightarrow> 'a) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 'a" and exists_aux :: "'aux \<Rightarrow> 'a"
    and inj_aux :: "'a \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'a \<Rightarrow> bool"
begin

definition lower_than_fx :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "lower_than_fx F x \<longleftrightarrow> included x (F x)"

definition sseq_mono :: "(nat \<Rightarrow> 'a) \<Rightarrow> bool" where
  "sseq_mono T \<longleftrightarrow> (\<forall>n. included (T n) (T (Suc n)))"

definition sfixpoint :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "sfixpoint f x0 \<longleftrightarrow> equiv x0 (f x0)"

end

locale SSeq_Continuous_Operations =
    SetsFixedpoints_Operations A_full A_empty A_prop_inj A_complement A_intersect A_union
      A_indexed_intersect A_indexed_union A_equiv A_included A_Qaux A_Paux A_conj_aux
      A_imply_aux A_forall_aux A_exists_aux A_inj_aux A_derives_aux +
    B: SetsFixedpoints_Operations B_full B_empty B_prop_inj B_complement B_intersect B_union
      B_indexed_intersect B_indexed_union B_equiv B_included B_Qaux B_Paux B_conj_aux
      B_imply_aux B_forall_aux B_exists_aux B_inj_aux B_derives_aux
  for A_full :: 'a and A_empty :: 'a and A_prop_inj :: "bool \<Rightarrow> 'a"
    and A_complement :: "'a \<Rightarrow> 'a"
    and A_intersect :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and A_union :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and A_indexed_intersect :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a"
    and A_indexed_union :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a"
    and A_equiv :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and A_included :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and A_Qaux :: "('a \<Rightarrow> bool) \<Rightarrow> 'aux"
    and A_Paux :: "('a \<Rightarrow> 'a) \<Rightarrow> 'aux"
    and A_conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and A_imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and A_forall_aux :: "'aux \<Rightarrow> 'a" and A_exists_aux :: "'aux \<Rightarrow> 'a"
    and A_inj_aux :: "'a \<Rightarrow> 'aux"
    and A_derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'a \<Rightarrow> bool"
    and B_full :: 'b and B_empty :: 'b and B_prop_inj :: "bool \<Rightarrow> 'b"
    and B_complement :: "'b \<Rightarrow> 'b"
    and B_intersect :: "'b \<Rightarrow> 'b \<Rightarrow> 'b"
    and B_union :: "'b \<Rightarrow> 'b \<Rightarrow> 'b"
    and B_indexed_intersect :: "(nat \<Rightarrow> 'b) \<Rightarrow> 'b"
    and B_indexed_union :: "(nat \<Rightarrow> 'b) \<Rightarrow> 'b"
    and B_equiv :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and B_included :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and B_Qaux :: "('b \<Rightarrow> bool) \<Rightarrow> 'baux"
    and B_Paux :: "('b \<Rightarrow> 'b) \<Rightarrow> 'baux"
    and B_conj_aux :: "'baux \<Rightarrow> 'baux \<Rightarrow> 'baux"
    and B_imply_aux :: "'baux \<Rightarrow> 'baux \<Rightarrow> 'baux"
    and B_forall_aux :: "'baux \<Rightarrow> 'b" and B_exists_aux :: "'baux \<Rightarrow> 'b"
    and B_inj_aux :: "'b \<Rightarrow> 'baux"
    and B_derives_aux :: "'baux \<Rightarrow> 'baux \<Rightarrow> 'b \<Rightarrow> bool"


locale SetsFixedpoints_Context =
    SetsFixedpoints_Operations full empty prop_inj complement intersect union
      indexed_intersect indexed_union equiv included Qaux Paux conj_aux imply_aux
      forall_aux exists_aux inj_aux derives_aux +
    SETS_General_Properties full empty prop_inj complement intersect union
      indexed_intersect indexed_union equiv included Qaux Paux conj_aux imply_aux
      forall_aux exists_aux inj_aux derives_aux
  for full :: 'a and empty :: 'a and prop_inj :: "bool \<Rightarrow> 'a"
    and complement :: "'a \<Rightarrow> 'a" and intersect :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and union :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
    and indexed_intersect :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a"
    and indexed_union :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a"
    and equiv :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and included :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and Qaux :: "('a \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('a \<Rightarrow> 'a) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 'a" and exists_aux :: "'aux \<Rightarrow> 'a"
    and inj_aux :: "'a \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'a \<Rightarrow> bool"
begin

lemma sseq_mono_nat_le:
  assumes mono: "sseq_mono T" and nm: "n \<le> m"
  shows "included (T n) (T m)"
  using nm
proof (induction rule: inc_induct)
  case base
  show ?case by (rule Sets_included_refl)
next
  case (step k)
  from mono have step_rel: "included (T k) (T (Suc k))"
    by (simp add: sseq_mono_def)
  show ?case by (rule Sets_included_trans[OF step_rel step.IH])
qed

end

sublocale SetsFixedpoints_Context < SSeq_Continuous_Operations
  full empty prop_inj complement intersect union indexed_intersect indexed_union equiv included
  Qaux Paux conj_aux imply_aux forall_aux exists_aux inj_aux derives_aux
  full empty prop_inj complement intersect union indexed_intersect indexed_union equiv included
  Qaux Paux conj_aux imply_aux forall_aux exists_aux inj_aux derives_aux
  by unfold_locales

context SSeq_Continuous_Operations
begin

definition sseq_continuous :: "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "sseq_continuous f \<longleftrightarrow>
    (\<forall>T. sseq_mono T \<longrightarrow>
      B_equiv (f (A_indexed_union T)) (B_indexed_union (\<lambda>n. f (T n))))"

end


context SetsFixedpoints_Operations
begin

definition Lfix :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "Lfix f = indexed_union (\<lambda>n. (f ^^ n) empty)"

end

context SetsFixedpoints_Context
begin

lemma iter_empty_mono:
  assumes mono: "Proper ((included) \<Rightarrow>\<^sub>r (included)) f"
  shows "sseq_mono (\<lambda>n. (f ^^ n) empty)"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  unfolding sseq_mono_def
  proof
    fix n show "included ((f ^^ n) empty) ((f ^^ Suc n) empty)"
    proof (induction n)
      case 0 show ?case by (simp add: Sets_empty_included)
    next
      case (Suc n) then show ?case by (simp add: mono)
    qed
  qed
qed

lemma indexed_union_tail:
  assumes mono: "sseq_mono T"
  shows "equiv (indexed_union T) (indexed_union (\<lambda>n. T (Suc n)))"
  unfolding Sets_equiv_Sets_included
proof (intro conjI)
  show "included (indexed_union T) (indexed_union (\<lambda>n. T (Suc n)))"
  proof (rule Sets_indexed_union_included)
    fix n show "included (T n) (indexed_union (\<lambda>n. T (Suc n)))"
    proof (cases n)
      case 0
      have first: "included (T 0) (T 1)" using mono by (simp add: sseq_mono_def)
      have second: "included (T 1) (indexed_union (\<lambda>n. T (Suc n)))"
        using Sets_included_indexed_union[of "\<lambda>n. T (Suc n)" "0::nat"] by simp
      show ?thesis unfolding 0 by (rule Sets_included_trans[OF first second])
    next
      case (Suc m)
      show ?thesis unfolding Suc
        using Sets_included_indexed_union[of "\<lambda>n. T (Suc n)" m] by simp
    qed
  qed
  show "included (indexed_union (\<lambda>n. T (Suc n))) (indexed_union T)"
    by (rule Sets_indexed_union_included; rule Sets_included_indexed_union)
qed

theorem Lfix_fixpoint:
  assumes mono: "Proper ((included) \<Rightarrow>\<^sub>r (included)) f"
    and cont: "sseq_continuous f"
  shows "equiv (Lfix f) (f (Lfix f))"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof -
    let ?T = "\<lambda>n. (f ^^ n) empty"
    have mT: "sseq_mono ?T" by (rule iter_empty_mono[proper_rule_full, OF mono])
    have tail: "equiv (indexed_union ?T) (indexed_union (\<lambda>n. ?T (Suc n)))"
      by (rule indexed_union_tail[OF mT])
    have c: "equiv (f (indexed_union ?T)) (indexed_union (\<lambda>n. f (?T n)))"
      using cont mT by (simp add: sseq_continuous_def)
    have tail': "equiv (indexed_union ?T) (indexed_union (\<lambda>n. f (?T n)))"
      using tail by (simp add: funpow_Suc_right)
    have c_sym: "equiv (indexed_union (\<lambda>n. f (?T n))) (f (indexed_union ?T))"
      by (rule Sets_equiv_sym[OF c])
    show ?thesis unfolding Lfix_def
      by (rule Sets_equiv_trans[OF tail' c_sym])
  qed
qed

theorem Lfix_least_fixpoint:
  assumes mono: "Proper ((included) \<Rightarrow>\<^sub>r (included)) f"
    and cont: "sseq_continuous f" and fixed: "sfixpoint f x0"
  shows "included (Lfix f) x0"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  unfolding Lfix_def
  proof (rule Sets_indexed_union_included)
    fix n show "included ((f ^^ n) empty) x0"
    proof (induction n)
      case 0 show ?case by (simp add: Sets_empty_included)
    next
      case (Suc n)
      have fx: "included (f ((f ^^ n) empty)) (f x0)" by (rule mono[OF Suc.IH])
      have "included (f x0) x0"
        using fixed by (simp add: sfixpoint_def Sets_equiv_Sets_included)
      with fx show ?case by (simp add: Sets_included_trans)
    qed
  qed
qed

theorem Lfix_fixpoint_relax:
  assumes mf: "Proper ((included) \<Rightarrow>\<^sub>r (included)) f"
    and mg: "Proper ((included) \<Rightarrow>\<^sub>r (included)) g"
    and cf: "sseq_continuous f" and cg: "sseq_continuous g"
    and step: "\<And>a b. included a b \<Longrightarrow> included a (f a) \<Longrightarrow> included (f a) (g b)"
    and closed: "\<And>b. (\<And>a. included a b \<Longrightarrow> included (f a) b) \<Longrightarrow>
      (\<And>a. included a b \<Longrightarrow> included (g a) b)"
  shows "equiv (Lfix f) (Lfix g)"
proof -
  note mf = mf[proper_rule_full]
  note mg = mg[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof (simp add: Sets_equiv_Sets_included; intro conjI)
    show "included (Lfix f) (Lfix g)"
      unfolding Lfix_def
    proof (rule Sets_indexed_union_mono[proper_rule]; intro allI)
      fix n show "included ((f ^^ n) empty) ((g ^^ n) empty)"
      proof (induction n)
        case 0
        show ?case by (simp add: Sets_included_refl)
      next
        case (Suc n)
        have seqf: "sseq_mono (\<lambda>m. (f ^^ m) empty)"
          by (rule iter_empty_mono[proper_rule_full, OF mf])
        have grows: "included ((f ^^ n) empty) ((f ^^ Suc n) empty)"
          using seqf unfolding sseq_mono_def by blast
        have grows': "included ((f ^^ n) empty) (f ((f ^^ n) empty))"
          using grows by (simp add: funpow_Suc_right)
        have step_result: "included (f ((f ^^ n) empty)) (g ((g ^^ n) empty))"
          by (rule step[OF Suc.IH grows'])
        show ?case using step_result by simp
      qed
    qed
    show "included (Lfix g) (Lfix f)"
      unfolding Lfix_def
    proof (rule Sets_indexed_union_included)
      fix n show "included ((g ^^ n) empty) (indexed_union (\<lambda>n. (f ^^ n) empty))"
      proof (induction n)
        case 0 show ?case by (simp add: Sets_empty_included)
      next
        case (Suc n)
        have fixf: "equiv (Lfix f) (f (Lfix f))" by (rule Lfix_fixpoint[proper_rule_full, OF mf cf])
        have fclosed: "\<And>a. included a (Lfix f) \<Longrightarrow> included (f a) (Lfix f)"
        proof -
          fix a
          assume a_le: "included a (Lfix f)"
          have fa_le: "included (f a) (f (Lfix f))" by (rule mf[OF a_le])
          have f_fix_le: "included (f (Lfix f)) (Lfix f)"
            using fixf by (simp add: Sets_equiv_Sets_included)
          show "included (f a) (Lfix f)"
            by (rule Sets_included_trans[OF fa_le f_fix_le])
        qed
        have gclosed: "\<And>a. included a (Lfix f) \<Longrightarrow> included (g a) (Lfix f)"
          by (rule closed[OF fclosed])
        have ih: "included ((g ^^ n) empty) (Lfix f)"
          using Suc.IH by (simp only: Lfix_def)
        have step_g: "included (g ((g ^^ n) empty)) (Lfix f)"
          by (rule gclosed[OF ih])
        show ?case using step_g by (simp add: Lfix_def)
      qed
    qed
  qed
qed

end

context SetsFixedpoints_Operations
begin

definition Gfix :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "Gfix f = general_union (lower_than_fx f)"

end


context SetsFixedpoints_Context
begin

lemma Gfix_fixpoint_theorem_g:
  assumes mono: "Proper ((included) \<Rightarrow>\<^sub>r (included)) f"
  shows "equiv (Gfix f) (f (Gfix f))"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof -
    have pre: "included (Gfix f) (f (Gfix f))"
      unfolding Gfix_def
    proof (rule Sets_general_union_included)
      fix x assume x: "lower_than_fx f x"
      have x_fx: "included x (f x)" using x by (simp add: lower_than_fx_def)
      have x_union: "included x (general_union (lower_than_fx f))"
        by (rule Sets_included_general_union[where X="lower_than_fx f" and x=x, OF x])
      have fx_union: "included (f x) (f (general_union (lower_than_fx f)))"
        by (rule mono[OF x_union])
      show "included x (f (general_union (lower_than_fx f)))"
        by (rule Sets_included_trans[OF x_fx fx_union])
    qed
    have pre_unfolded:
      "included (general_union (lower_than_fx f))
        (f (general_union (lower_than_fx f)))"
      using pre unfolding Gfix_def .
    have post: "included (f (Gfix f)) (Gfix f)"
      unfolding Gfix_def
    proof (rule Sets_included_general_union)
      show "lower_than_fx f (f (general_union (lower_than_fx f)))"
        unfolding lower_than_fx_def
        by (rule mono[OF pre_unfolded[unfolded lower_than_fx_def]])
    qed
    show ?thesis using pre post by (simp add: Sets_equiv_Sets_included)
  qed
qed

lemma Gfix_greatest_fixpoint:
  assumes mono: "Proper ((included) \<Rightarrow>\<^sub>r (included)) f"
    and fixed: "equiv x (f x)"
  shows "included x (Gfix f)"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  unfolding Gfix_def by (rule Sets_included_general_union; use fixed in \<open>simp add: lower_than_fx_def Sets_equiv_Sets_included\<close>)
qed

end

definition rconcat ::
  "('a \<Rightarrow> 't list \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow>
   ('v \<Rightarrow> 'b \<Rightarrow> 't list \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow>
   'v \<Rightarrow> 'a \<Rightarrow> 't list \<Rightarrow> 'c \<Rightarrow> bool" where
  "rconcat X Y v a trace c \<longleftrightarrow>
    (\<exists>b t2 t1. t1 @ t2 = trace \<and> X a t1 b \<and> Y v b t2 c)"

notation rconcat (infixr "\<bullet>\<^sub>R" 12)

lemma rconcat_mono:
  "Proper ((\<le>) \<Rightarrow>\<^sub>r ((\<le>) \<Rightarrow>\<^sub>r (\<le>))) rconcat"
  unfolding Proper_def respectful_def le_fun_def le_bool_def rconcat_def by blast


context SetsFixedpoints_Context
begin

lemma Lfix_mono:
  fixes F G :: "'a \<Rightarrow> 'a"
  assumes mono: "Proper ((included) \<Rightarrow>\<^sub>r (included)) F"
    and FG: "\<And>a. included (F a) (G a)"
  shows "included (Lfix F) (Lfix G)"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  unfolding Lfix_def
  proof (rule Sets_indexed_union_mono[proper_rule]; intro allI)
    fix n show "included ((F ^^ n) empty) ((G ^^ n) empty)"
    proof (induction n)
      case 0
      show ?case by (simp add: Sets_included_refl)
    next
      case (Suc n)
      have first: "included (F ((F ^^ n) empty)) (F ((G ^^ n) empty))"
        by (rule mono[OF Suc.IH])
      have second: "included (F ((G ^^ n) empty)) (G ((G ^^ n) empty))"
        by (rule FG)
      show ?case by (simp, rule Sets_included_trans[OF first second])
    qed
  qed
qed

lemma Lfix_congr:
  fixes F G :: "'a \<Rightarrow> 'a"
  assumes proper: "Proper ((equiv) \<Rightarrow>\<^sub>r (equiv)) F"
    and FG: "\<And>a. equiv (F a) (G a)"
  shows "equiv (Lfix F) (Lfix G)"
proof -
  note proper = proper[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  unfolding Lfix_def
  proof (rule Sets_indexed_union_congr[proper_rule]; intro allI)
    fix n show "equiv ((F ^^ n) empty) ((G ^^ n) empty)"
    proof (induction n)
      case 0
      show ?case by (simp add: Sets_equiv_refl)
    next
      case (Suc n)
      have first: "equiv (F ((F ^^ n) empty)) (F ((G ^^ n) empty))"
        by (rule proper[OF Suc.IH])
      have second: "equiv (F ((G ^^ n) empty)) (G ((G ^^ n) empty))"
        by (rule FG)
      show ?case by (simp, rule Sets_equiv_trans[OF first second])
    qed
  qed
qed

lemma Lfix_mono_weak:
  fixes F G :: "'a \<Rightarrow> 'a"
  assumes mono: "Proper ((included) \<Rightarrow>\<^sub>r (included)) F"
    and FG: "\<And>a b. included a b \<Longrightarrow> included (F a) (G b)"
  shows "included (Lfix F) (Lfix G)"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof (rule Lfix_mono[proper_rule_full, OF mono])
    fix a
    show "included (F a) (G a)" by (rule FG[OF Sets_included_refl])
  qed
qed

lemma Lfix_congr_weak:
  fixes F G :: "'a \<Rightarrow> 'a"
  assumes FG: "\<And>a b. equiv a b \<Longrightarrow> equiv (F a) (G b)"
  shows "equiv (Lfix F) (Lfix G)"
  unfolding Lfix_def
proof (rule Sets_indexed_union_congr[proper_rule]; intro allI)
  fix n
  show "equiv ((F ^^ n) empty) ((G ^^ n) empty)"
  proof (induction n)
    case 0
    show ?case by (simp add: Sets_equiv_refl)
  next
    case (Suc n)
    show ?case by (simp, rule FG[OF Suc.IH])
  qed
qed

lemma Gfix_mono:
  fixes F G :: "'a \<Rightarrow> 'a"
  assumes FG: "\<And>x. included (F x) (G x)"
  shows "included (Gfix F) (Gfix G)"
  unfolding Gfix_def
proof (rule Sets_general_union_included)
  fix x
  assume lowerF: "lower_than_fx F x"
  have x_Fx: "included x (F x)" using lowerF by (simp add: lower_than_fx_def)
  have x_Gx: "included x (G x)"
    by (rule Sets_included_trans[OF x_Fx FG])
  have lowerG: "lower_than_fx G x" using x_Gx by (simp add: lower_than_fx_def)
  show "included x (general_union (lower_than_fx G))"
    by (rule Sets_included_general_union[where X="lower_than_fx G" and x=x, OF lowerG])
qed

lemma Gfix_congr:
  fixes F G :: "'a \<Rightarrow> 'a"
  assumes FG: "\<And>x. equiv (F x) (G x)"
  shows "equiv (Gfix F) (Gfix G)"
  unfolding Gfix_def
proof (rule Sets_general_union_congr)
  fix x
  have self: "equiv x x" by (rule Sets_equiv_refl)
  have "included x (F x) \<longleftrightarrow> included x (G x)"
    by (rule Sets_included_congr[proper_rule, OF self FG])
  then show "lower_than_fx F x \<longleftrightarrow> lower_than_fx G x"
    by (simp add: lower_than_fx_def)
qed

end
unbundle no proper_relation_syntax

end
