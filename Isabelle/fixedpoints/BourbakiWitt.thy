theory BourbakiWitt
  imports "./PartialOrder_Setoid"
begin

unbundle order_scope


unbundle proper_relation_syntax


named_theorems fp_order_rules

context Order_Operations
begin

definition seq_upper_bound :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "seq_upper_bound T bnd \<longleftrightarrow> (\<forall>n. (RA : (T n) \<preceq>\<^sub>F bnd))"

definition seq_least_upper_bound ::
  "(nat \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "seq_least_upper_bound T bnd \<longleftrightarrow>
    seq_upper_bound T bnd \<and>
    (\<forall>bnd'. seq_upper_bound T bnd' \<longrightarrow> (RA : bnd \<preceq>\<^sub>F bnd'))"

definition least_element :: "'a \<Rightarrow> bool" where
  "least_element b0 \<longleftrightarrow> (\<forall>a. (RA : b0 \<preceq>\<^sub>F a))"

definition seq_mono :: "(nat \<Rightarrow> 'a) \<Rightarrow> bool" where
  "seq_mono T \<longleftrightarrow> (\<forall>n. (RA : (T n) \<preceq>\<^sub>F (T (Suc n))))"

end

record 'a OmegaLub = omega_lub :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a"
record 'a Bot = bot :: 'a

locale OmegaFix_Operations =
  fixes OA :: "'a OmegaLub" and BA :: "'a Bot"

locale CompletePartialOrder_Setoid =
  PartialOrder_Setoid RA EA + OmegaFix_Operations OA BA
  for RA :: "'a Order" and EA :: "'a Equiv"
    and OA :: "'a OmegaLub" and BA :: "'a Bot" +
  assumes CPO_SeqCont:
    "seq_mono T \<Longrightarrow> seq_least_upper_bound T (omega_lub OA T)"
    and CPO_least: "least_element (bot BA)"

context CompletePartialOrder_Setoid
begin
lemma CPO_PartialOrder: "PartialOrder_Setoid RA EA" by unfold_locales
end

locale CompletePartialOrder_Strong_Setoid =
  CompletePartialOrder_Setoid RA EA OA BA
  for RA :: "'a Order" and EA :: "'a Equiv"
    and OA :: "'a OmegaLub" and BA :: "'a Bot" +
  assumes CPOs_SeqCont: "seq_least_upper_bound T (omega_lub OA T)"

context CompletePartialOrder_Strong_Setoid
begin
lemma CPOs_CompletePartialOrder: "CompletePartialOrder_Setoid RA EA OA BA"
  by unfold_locales
end

context Equiv_Operations
begin

definition limit_congr :: "'a OmegaLub \<Rightarrow> bool" where
  "limit_congr OA \<longleftrightarrow>
    (\<forall>T1 T2. (\<forall>n. (EA : (T1 n) \<approx>\<^sub>F (T2 n))) \<longrightarrow>
      (EA : (omega_lub OA T1) \<approx>\<^sub>F (omega_lub OA T2)))"

end


locale SeqContinuous_Operations =
  source_order: Order_Operations RA + target_equiv: Equiv_Operations EB
  for RA :: "'a Order" and OA :: "'a OmegaLub"
    and EB :: "'b Equiv" and OB :: "'b OmegaLub"

context SeqContinuous_Operations
begin

definition seq_continuous ::
  "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "seq_continuous f \<longleftrightarrow>
    (\<forall>T. Order_Operations.seq_mono RA T \<longrightarrow>
      (EB : (f (omega_lub OA T)) \<approx>\<^sub>F (omega_lub OB (\<lambda>n. f (T n)))))"

end


context OmegaFix_Operations
begin

definition BW_fix :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "BW_fix f = omega_lub OA (\<lambda>n. (f ^^ n) (bot BA))"

end

context CompletePartialOrder_Setoid
begin

lemma limit_smaller_iff:
  assumes mono: "seq_mono xs"
  shows "(RA : (omega_lub OA xs) \<preceq>\<^sub>F y) \<longleftrightarrow>
    (\<forall>n. (RA : (xs n) \<preceq>\<^sub>F y))"
proof -
  from CPO_SeqCont[OF mono] obtain ub least
    where ub: "seq_upper_bound xs (omega_lub OA xs)"
      and least: "\<And>b. seq_upper_bound xs b \<Longrightarrow> (RA : (omega_lub OA xs) \<preceq>\<^sub>F b)"
    by (auto simp: seq_least_upper_bound_def)
  show ?thesis
  proof
    assume lim: "RA : (omega_lub OA xs) \<preceq>\<^sub>F y"
    show "\<forall>n. (RA : (xs n) \<preceq>\<^sub>F y)"
      by (intro allI; rule PO_Transitive[OF _ lim]; use ub in \<open>simp add: seq_upper_bound_def\<close>)
  next
    assume all: "\<forall>n. (RA : (xs n) \<preceq>\<^sub>F y)"
    have "seq_upper_bound xs y" using all by (simp add: seq_upper_bound_def)
    then show "RA : (omega_lub OA xs) \<preceq>\<^sub>F y" by (rule least)
  qed
qed

lemma limit_greater:
  assumes mono: "seq_mono xs" and witness: "\<exists>n. (RA : y \<preceq>\<^sub>F (xs n))"
  shows "RA : y \<preceq>\<^sub>F (omega_lub OA xs)"
proof -
  from witness obtain n where yn: "RA : y \<preceq>\<^sub>F (xs n)" by blast
  from CPO_SeqCont[OF mono] have "RA : (xs n) \<preceq>\<^sub>F (omega_lub OA xs)"
    by (simp add: seq_least_upper_bound_def seq_upper_bound_def)
  with yn show ?thesis by (rule PO_Transitive)
qed

lemma limit_mono:
  assumes eqv: "equivp (equiv EA)"
    and m1: "seq_mono T1" and m2: "seq_mono T2"
    and point: "lift_rel2 (order_rel RA) T1 T2"
  shows "RA : (omega_lub OA T1) \<preceq>\<^sub>F (omega_lub OA T2)"
  unfolding limit_smaller_iff[OF m1]
  by (intro allI; rule limit_greater[OF m2]; use point in \<open>auto simp: lift_rel2_def\<close>)

lemmas [fp_order_rules] = CPO_least[unfolded least_element_def]
  PO_Reflexive_Setoid limit_mono

lemma solve_order_equiv_reverse_rule [fp_order_rules]:
  assumes eqv: "equivp (equiv EA)" and reverse: "EA : y \<approx>\<^sub>F x"
  shows "RA : x \<preceq>\<^sub>F y"
  by (rule PO_Reflexive_Setoid, use assms in \<open>auto simp: equivp_def symp_def\<close>)

lemma solve_order_limit_left_rule [fp_order_rules]:
  assumes mono: "seq_mono xs" and bound: "\<And>n. (RA : (xs n) \<preceq>\<^sub>F y)"
  shows "RA : (omega_lub OA xs) \<preceq>\<^sub>F y"
  using bound by (simp add: limit_smaller_iff[OF mono])

end

context CompletePartialOrder_Strong_Setoid
begin

lemma CPOs_limit_congr:
  fixes T1 T2 :: "nat \<Rightarrow> 'a"
  assumes eqv: "equivp (equiv EA)"
    and same: "\<And>n. (EA : (T1 n) \<approx>\<^sub>F (T2 n))"
  shows "EA : (omega_lub OA T1) \<approx>\<^sub>F (omega_lub OA T2)"
proof (rule antisymmetricity_setoid)
  show "RA : (omega_lub OA T1) \<preceq>\<^sub>F (omega_lub OA T2)"
  proof -
    have upper2: "seq_upper_bound T2 (omega_lub OA T2)"
      using CPOs_SeqCont[of T2] by (simp add: seq_least_upper_bound_def)
    have upper1: "seq_upper_bound T1 (omega_lub OA T2)"
    proof (unfold seq_upper_bound_def, intro allI)
      fix n
      have step: "RA : (T1 n) \<preceq>\<^sub>F (T2 n)"
        by (rule PO_Reflexive_Setoid[OF same])
      have bound: "RA : (T2 n) \<preceq>\<^sub>F (omega_lub OA T2)"
        using upper2 by (simp add: seq_upper_bound_def)
      show "RA : (T1 n) \<preceq>\<^sub>F (omega_lub OA T2)"
        by (rule PO_Transitive[OF step bound])
    qed
    show ?thesis using CPOs_SeqCont[of T1] upper1
      by (simp add: seq_least_upper_bound_def)
  qed
  show "RA : (omega_lub OA T2) \<preceq>\<^sub>F (omega_lub OA T1)"
  proof -
    have upper1: "seq_upper_bound T1 (omega_lub OA T1)"
      using CPOs_SeqCont[of T1] by (simp add: seq_least_upper_bound_def)
    have upper2: "seq_upper_bound T2 (omega_lub OA T1)"
    proof (unfold seq_upper_bound_def, intro allI)
      fix n
      have rev: "EA : (T2 n) \<approx>\<^sub>F (T1 n)"
        using eqv same[of n] by (auto simp: equivp_def symp_def)
      have step: "RA : (T2 n) \<preceq>\<^sub>F (T1 n)"
        by (rule PO_Reflexive_Setoid[OF rev])
      have bound: "RA : (T1 n) \<preceq>\<^sub>F (omega_lub OA T1)"
        using upper1 by (simp add: seq_upper_bound_def)
      show "RA : (T2 n) \<preceq>\<^sub>F (omega_lub OA T1)"
        by (rule PO_Transitive[OF step bound])
    qed
    show ?thesis using CPOs_SeqCont[of T2] upper2
      by (simp add: seq_least_upper_bound_def)
  qed
qed

end

lemma solve_order_assumption_rule:
  assumes "R x y"
  shows "R x y"
  by (rule assms)

lemma solve_seq_mono_assumption_rule:
  assumes relation: "R = order_rel RA" and source: "Order_Operations.seq_mono RA T"
  shows "Order_Operations.seq_mono RA T"
  by (rule source)

lemma solve_seq_upper_bound_assumption_rule:
  assumes relation: "R = order_rel RA" and source: "Order_Operations.seq_upper_bound RA T b"
  shows "Order_Operations.seq_upper_bound RA T b"
  by (rule source)

lemma solve_order_seq_mono_step_rule [fp_order_rules]:
  "Order_Operations.seq_mono RA T \<Longrightarrow> (RA : (T n) \<preceq>\<^sub>F (T (Suc n)))"
  by (simp add: Order_Operations.seq_mono_def)

lemma solve_order_seq_upper_bound_rule [fp_order_rules]:
  "Order_Operations.seq_upper_bound RA T b \<Longrightarrow> (RA : (T n) \<preceq>\<^sub>F b)"
  by (simp add: Order_Operations.seq_upper_bound_def)

method fp_solve_seq_mono_core for R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" =
  (rule solve_seq_mono_assumption_rule[where R=R]; rule refl | assumption)

method fp_solve_seq_upper_bound_core for R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" =
  (rule solve_seq_upper_bound_assumption_rule[where R=R]; rule refl | assumption)

method fp_solve_order_ind_core for R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and n :: nat =
  ((rule solve_order_assumption_rule[of R]; assumption) |
   (rule PartialOrder_Setoid.PO_Transitive; assumption+) |
   (rule PartialOrder_Setoid.PO_Reflexive_Setoid; assumption))

method solve_order for R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" uses facts =
  (insert facts;
  ((rule solve_order_assumption_rule[of R]; assumption) |
   rule fp_order_rules |
   (auto simp: Proper_def respectful_def Order_Operations.least_element_def Order_Operations.seq_mono_def Order_Operations.seq_upper_bound_def
      equivp_def symp_def)))

method solve_order_ind for R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and n :: nat =
  (solve_order R |
   (induction n; simp?; solve_order R) |
   succeed)

method solve_seq_mono for R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" =
  (fp_solve_seq_mono_core R |
   (unfold Order_Operations.seq_mono_def; intro allI; solve_order R) |
   succeed)

method solve_seq_upper_bound for R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" =
  (fp_solve_seq_upper_bound_core R |
   (unfold Order_Operations.seq_upper_bound_def; intro allI; solve_order R) |
   succeed)

context CompletePartialOrder_Setoid
begin

interpretation Self_Continuous: SeqContinuous_Operations RA OA EA OA .

lemma const_limit:
  assumes eqv: "equivp (equiv EA)"
  shows "EA : (omega_lub OA (\<lambda>_. a)) \<approx>\<^sub>F a"
proof (rule antisymmetricity_setoid)
  show "RA : (omega_lub OA (\<lambda>_. a)) \<preceq>\<^sub>F a"
    by (rule iffD2[OF limit_smaller_iff]; use eqv in \<open>auto simp: seq_mono_def equivp_def reflp_def intro: PO_Reflexive_Setoid\<close>)
  show "RA : a \<preceq>\<^sub>F (omega_lub OA (\<lambda>_. a))"
    by (rule limit_greater; use eqv in \<open>auto simp: seq_mono_def equivp_def reflp_def intro: PO_Reflexive_Setoid\<close>)
qed

lemma seq_mono_nat_le:
  assumes eqv: "equivp (equiv EA)" and mono: "seq_mono T" and nm: "n \<le> m"
  shows "RA : (T n) \<preceq>\<^sub>F (T m)"
  using nm
proof (induction rule: inc_induct)
  case base
  show ?case by (rule PO_Reflexive_Setoid; use eqv in \<open>auto simp: equivp_def reflp_def\<close>)
next
  case (step k)
  from mono have step_rel: "RA : (T k) \<preceq>\<^sub>F (T (Suc k))" by (simp add: seq_mono_def)
  show ?case by (rule PO_Transitive[OF step_rel step.IH])
qed

lemma seq_least_upper_bound_unique:
  assumes one: "seq_least_upper_bound T b1"
    and two: "seq_least_upper_bound T b2"
  shows "EA : b1 \<approx>\<^sub>F b2"
  by (rule antisymmetricity_setoid;
      use one two in \<open>auto simp: seq_least_upper_bound_def\<close>)

lemma iter_bot_mono:
  assumes eqv: "equivp (equiv EA)"
    and mono: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
  shows "seq_mono (\<lambda>n. (f ^^ n) (bot BA))"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  unfolding seq_mono_def
  proof
    fix n show "RA : ((f ^^ n) (bot BA)) \<preceq>\<^sub>F ((f ^^ Suc n) (bot BA))"
    proof (induction n)
      case 0
      from CPO_least show ?case by (simp add: least_element_def)
    next
      case (Suc n)
      then show ?case by (simp add: mono)
    qed
  qed
qed

lemma seq_mono_without_0_seq_mono:
  assumes "seq_mono T"
  shows "seq_mono (\<lambda>n. T (Suc n))"
  using assms by (simp add: seq_mono_def)

lemma seq_mono_without_0_upper_bound:
  assumes "seq_mono T" "seq_upper_bound T bnd"
  shows "seq_upper_bound (\<lambda>n. T (Suc n)) bnd"
  using assms by (simp add: seq_upper_bound_def)

lemma seq_mono_without_0_upper_bound_inv:
  assumes mono: "seq_mono T" and bound: "seq_upper_bound (\<lambda>n. T (Suc n)) bnd"
  shows "seq_upper_bound T bnd"
  unfolding seq_upper_bound_def
proof
  fix n show "RA : (T n) \<preceq>\<^sub>F bnd"
  proof (cases n)
    case 0
    have first: "RA : (T 0) \<preceq>\<^sub>F (T 1)" using mono by (simp add: seq_mono_def)
    have second: "RA : (T 1) \<preceq>\<^sub>F bnd" using bound by (simp add: seq_upper_bound_def)
    show ?thesis unfolding 0 by (rule PO_Transitive[OF first second])
  next
    case (Suc m)
    then show ?thesis using bound by (simp add: seq_upper_bound_def)
  qed
qed

lemma seq_mono_without_0_least_upper_bound:
  assumes mono: "seq_mono T" and lub: "seq_least_upper_bound T bnd"
  shows "seq_least_upper_bound (\<lambda>n. T (Suc n)) bnd"
  using assms seq_mono_without_0_upper_bound seq_mono_without_0_upper_bound_inv
  by (auto simp: seq_least_upper_bound_def)

lemma seq_mono_without_0_limit:
  assumes eqv: "equivp (equiv EA)" and mono: "seq_mono T"
  shows "EA : (omega_lub OA T) \<approx>\<^sub>F (omega_lub OA (\<lambda>n. T (Suc n)))"
  by (rule seq_least_upper_bound_unique;
      use mono in \<open>auto intro: CPO_SeqCont seq_mono_without_0_least_upper_bound
        seq_mono_without_0_seq_mono\<close>)

lemma seq_mono_squeeze_limit:
  assumes eqv: "equivp (equiv EA)" and m1: "seq_mono T1" and m2: "seq_mono T2"
    and le: "\<And>n. (RA : (T1 n) \<preceq>\<^sub>F (T2 n))"
    and ub: "\<And>n. (RA : (T2 n) \<preceq>\<^sub>F (omega_lub OA T1))"
  shows "EA : (omega_lub OA T1) \<approx>\<^sub>F (omega_lub OA T2)"
proof (rule seq_least_upper_bound_unique)
  show "seq_least_upper_bound T2 (omega_lub OA T1)"
    unfolding seq_least_upper_bound_def
  proof (intro conjI)
    show "seq_upper_bound T2 (omega_lub OA T1)" by (simp add: seq_upper_bound_def ub)
    show "\<forall>b. seq_upper_bound T2 b \<longrightarrow> (RA : (omega_lub OA T1) \<preceq>\<^sub>F b)"
      by (intro allI impI; rule iffD2[OF limit_smaller_iff[OF m1]];
          auto simp: seq_upper_bound_def intro: PO_Transitive le)
  qed
  show "seq_least_upper_bound T2 (omega_lub OA T2)" by (rule CPO_SeqCont[OF m2])
qed

context
  assumes eqv: "equivp (equiv EA)"
begin

lemma BourbakiWitt_fixpoint:
  assumes mono: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and cont: "Self_Continuous.seq_continuous f"
  shows "EA : (BW_fix f) \<approx>\<^sub>F (f (BW_fix f))"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof -
    let ?T = "\<lambda>n. (f ^^ n) (bot BA)"
    have mt: "seq_mono ?T" by (rule iter_bot_mono[proper_rule_full, OF eqv mono])
    have tail: "EA : (omega_lub OA ?T) \<approx>\<^sub>F (omega_lub OA (\<lambda>n. ?T (Suc n)))"
      by (rule seq_mono_without_0_limit[OF eqv mt])
    have c: "EA : (f (omega_lub OA ?T)) \<approx>\<^sub>F (omega_lub OA (\<lambda>n. f (?T n)))"
      using cont mt by (simp add: Self_Continuous.seq_continuous_def)
    show ?thesis unfolding BW_fix_def
      using eqv tail c by (auto simp: equivp_def symp_def transp_def)
  qed
qed

lemma BourbakiWitt_least_fixpoint:
  assumes mono: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and cont: "Self_Continuous.seq_continuous f"
    and fixed: "fixpoint f p"
  shows "RA : (BW_fix f) \<preceq>\<^sub>F p"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof -
    have iter_mono: "seq_mono (\<lambda>n. (f ^^ n) (bot BA))"
      by (rule iter_bot_mono[proper_rule_full, OF eqv mono])
    have fp: "EA : (f p) \<approx>\<^sub>F p"
      using fixed eqv by (auto simp: fixpoint_def equivp_def symp_def)
    have iter_le: "\<And>n. (RA : ((f ^^ n) (bot BA)) \<preceq>\<^sub>F p)"
    proof -
      fix n show "RA : ((f ^^ n) (bot BA)) \<preceq>\<^sub>F p"
      proof (induction n)
        case 0 from CPO_least show ?case by (simp add: least_element_def)
      next
        case (Suc n)
        have first: "RA : (f ((f ^^ n) (bot BA))) \<preceq>\<^sub>F (f p)"
          by (rule mono[OF Suc.IH])
        have second: "RA : (f p) \<preceq>\<^sub>F p" by (rule PO_Reflexive_Setoid[OF fp])
        have step: "RA : (f ((f ^^ n) (bot BA))) \<preceq>\<^sub>F p"
          by (rule PO_Transitive[OF first second])
        show ?case using step by simp
      qed
    qed
    have result: "RA : (omega_lub OA (\<lambda>n. (f ^^ n) (bot BA))) \<preceq>\<^sub>F p"
      by (rule iffD2[OF limit_smaller_iff[OF iter_mono]], rule allI, rule iter_le)
    show ?thesis using result by (simp only: BW_fix_def)
  qed
qed

end

lemma BourbakiWitt_fixpoint_relax:
  assumes eqv: "equivp (equiv EA)"
    and mf: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and mg: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) g"
    and cf: "Self_Continuous.seq_continuous f"
    and cg: "Self_Continuous.seq_continuous g"
    and step: "\<And>a b. (RA : a \<preceq>\<^sub>F b) \<Longrightarrow> (RA : a \<preceq>\<^sub>F (f a)) \<Longrightarrow>
      (RA : (f a) \<preceq>\<^sub>F (g b))"
    and closed: "\<And>b. (\<And>a. (RA : a \<preceq>\<^sub>F b) \<Longrightarrow> (RA : (f a) \<preceq>\<^sub>F b)) \<Longrightarrow>
      (\<And>a. (RA : a \<preceq>\<^sub>F b) \<Longrightarrow> (RA : (g a) \<preceq>\<^sub>F b))"
  shows "EA : (BW_fix f) \<approx>\<^sub>F (BW_fix g)"
proof -
  note mf = mf[proper_rule_full]
  note mg = mg[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof -
    let ?F = "\<lambda>n. (f ^^ n) (bot BA)"
    let ?G = "\<lambda>n. (g ^^ n) (bot BA)"
    have mF: "seq_mono ?F" by (rule iter_bot_mono[proper_rule_full, OF eqv mf])
    have mG: "seq_mono ?G" by (rule iter_bot_mono[proper_rule_full, OF eqv mg])
    have FG: "\<And>n. (RA : (?F n) \<preceq>\<^sub>F (?G n))"
    proof -
      fix n show "RA : (?F n) \<preceq>\<^sub>F (?G n)"
      proof (induction n)
        case 0
        have bb: "EA : (bot BA) \<approx>\<^sub>F (bot BA)" using eqv
          by (auto simp: equivp_def reflp_def)
        show ?case by (simp; rule PO_Reflexive_Setoid[OF bb])
      next
        case (Suc n)
        have inc: "RA : (?F n) \<preceq>\<^sub>F (f (?F n))" using mF
          by (simp add: seq_mono_def)
        have "RA : (f (?F n)) \<preceq>\<^sub>F (g (?G n))" by (rule step[OF Suc.IH inc])
        then show ?case by simp
      qed
    qed
    have Gub: "\<And>n. (RA : (?G n) \<preceq>\<^sub>F (omega_lub OA ?F))"
    proof -
      fix n show "RA : (?G n) \<preceq>\<^sub>F (omega_lub OA ?F)"
      proof (induction n)
        case 0
        from CPO_least show ?case by (simp add: least_element_def)
      next
        case (Suc n)
        have fixf: "EA : (BW_fix f) \<approx>\<^sub>F (f (BW_fix f))"
          by (rule BourbakiWitt_fixpoint[proper_rule_full, OF eqv mf cf])
        have fixf_sym: "EA : (f (BW_fix f)) \<approx>\<^sub>F (BW_fix f)"
          using eqv fixf by (auto simp: equivp_def symp_def)
        have fclosed: "\<And>a. (RA : a \<preceq>\<^sub>F (BW_fix f)) \<Longrightarrow>
            (RA : (f a) \<preceq>\<^sub>F (BW_fix f))"
        proof -
          fix a assume aL: "RA : a \<preceq>\<^sub>F (BW_fix f)"
          have fa_fL: "RA : (f a) \<preceq>\<^sub>F (f (BW_fix f))" by (rule mf[OF aL])
          have fL_L: "RA : (f (BW_fix f)) \<preceq>\<^sub>F (BW_fix f)"
            by (rule PO_Reflexive_Setoid[OF fixf_sym])
          show "RA : (f a) \<preceq>\<^sub>F (BW_fix f)"
            by (rule PO_Transitive[OF fa_fL fL_L])
        qed
        have gclosed: "\<And>a. (RA : a \<preceq>\<^sub>F (BW_fix f)) \<Longrightarrow>
            (RA : (g a) \<preceq>\<^sub>F (BW_fix f))"
          by (rule closed[OF fclosed])
        have ih: "RA : (?G n) \<preceq>\<^sub>F (BW_fix f)"
          using Suc.IH by (simp only: BW_fix_def)
        have "RA : (g (?G n)) \<preceq>\<^sub>F (BW_fix f)" by (rule gclosed[OF ih])
        then show ?case unfolding BW_fix_def by simp
      qed
    qed
    show ?thesis unfolding BW_fix_def
      by (rule seq_mono_squeeze_limit[OF eqv mF mG FG Gub])
  qed
qed

lemma BourbakiWitt_fixpoint_monotonic:
  assumes eqv: "equivp (equiv EA)"
    and mf: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and mg: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) g"
    and fg: "\<And>a b. (RA : a \<preceq>\<^sub>F b) \<Longrightarrow> (RA : (f a) \<preceq>\<^sub>F (g b))"
  shows "RA : (BW_fix f) \<preceq>\<^sub>F (BW_fix g)"
proof -
  note mf = mf[proper_rule_full]
  note mg = mg[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  unfolding BW_fix_def
  proof (rule limit_mono[OF eqv iter_bot_mono[proper_rule_full, OF eqv mf] iter_bot_mono[proper_rule_full, OF eqv mg]])
    show "lift_rel2 (order_rel RA) (\<lambda>n. (f ^^ n) (bot BA)) (\<lambda>n. (g ^^ n) (bot BA))"
      unfolding lift_rel2_def
    proof
      fix n show "RA : ((f ^^ n) (bot BA)) \<preceq>\<^sub>F ((g ^^ n) (bot BA))"
      proof (induction n)
        case 0
        have bb: "EA : (bot BA) \<approx>\<^sub>F (bot BA)" using eqv
          by (auto simp: equivp_def reflp_def)
        show ?case by (simp; rule PO_Reflexive_Setoid[OF bb])
      next
        case (Suc n)
        have "RA : (f ((f ^^ n) (bot BA))) \<preceq>\<^sub>F (g ((g ^^ n) (bot BA)))"
          by (rule fg[OF Suc.IH])
        then show ?case by simp
      qed
    qed
  qed
qed

end



context CompletePartialOrder_Strong_Setoid
begin

lemma BourbakiWitt_fixpoint_mono:
  assumes eqv: "equivp (equiv EA)"
    and mf: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and fg: "\<And>a b. (RA : a \<preceq>\<^sub>F b) \<Longrightarrow> (RA : (f a) \<preceq>\<^sub>F (g b))"
  shows "RA : (BW_fix f) \<preceq>\<^sub>F (BW_fix g)"
proof -
  note mf = mf[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof -
    have all: "seq_least_upper_bound (\<lambda>n. (g ^^ n) (bot BA))
        (omega_lub OA (\<lambda>n. (g ^^ n) (bot BA)))" by (rule CPOs_SeqCont)
    have pointwise: "RA : ((f ^^ n) (bot BA)) \<preceq>\<^sub>F ((g ^^ n) (bot BA))" for n
    proof (induction n)
      case 0
      have self: "EA : (bot BA) \<approx>\<^sub>F (bot BA)"
        using eqv by (auto simp: equivp_def reflp_def)
      show ?case by (simp add: PO_Reflexive_Setoid self)
    next
      case (Suc n)
      show ?case by (simp, rule fg[OF Suc.IH])
    qed
    have upper: "seq_upper_bound (\<lambda>n. (f ^^ n) (bot BA))
        (omega_lub OA (\<lambda>n. (g ^^ n) (bot BA)))"
    proof (unfold seq_upper_bound_def, intro allI)
      fix n
      have bound: "RA : ((g ^^ n) (bot BA)) \<preceq>\<^sub>F (omega_lub OA (\<lambda>n. (g ^^ n) (bot BA)))"
        using all by (simp add: seq_least_upper_bound_def seq_upper_bound_def)
      show "RA : ((f ^^ n) (bot BA)) \<preceq>\<^sub>F (omega_lub OA (\<lambda>n. (g ^^ n) (bot BA)))"
        by (rule PO_Transitive[OF pointwise bound])
    qed
    have leastf: "seq_upper_bound (\<lambda>n. (f ^^ n) (bot BA)) b \<Longrightarrow>
        (RA : (omega_lub OA (\<lambda>n. (f ^^ n) (bot BA))) \<preceq>\<^sub>F b)" for b
      using CPOs_SeqCont[of "\<lambda>n. (f ^^ n) (bot BA)"]
      by (simp add: seq_least_upper_bound_def)
    from leastf[OF upper] show ?thesis
      by (simp only: BW_fix_def)
  qed
qed

lemma BourbakiWitt_fixpoint_mono':
  assumes eqv: "equivp (equiv EA)"
    and mf: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and fg: "\<And>a. (RA : (f a) \<preceq>\<^sub>F (g a))"
  shows "RA : (BW_fix f) \<preceq>\<^sub>F (BW_fix g)"
proof -
  note mf = mf[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof (rule BourbakiWitt_fixpoint_mono[proper_rule_full, OF eqv mf])
    fix a b
    assume ab: "RA : a \<preceq>\<^sub>F b"
    show "RA : (f a) \<preceq>\<^sub>F (g b)"
      by (rule PO_Transitive[OF mf[OF ab] fg])
  qed
qed

lemma BourbakiWitt_fixpoint_congr:
  assumes eqv: "equivp (equiv EA)"
    and fg: "\<And>a b. (EA : a \<approx>\<^sub>F b) \<Longrightarrow> (EA : (f a) \<approx>\<^sub>F (g b))"
  shows "EA : (BW_fix f) \<approx>\<^sub>F (BW_fix g)"
  unfolding BW_fix_def
proof (rule CPOs_limit_congr[OF eqv])
  fix n
  show "EA : ((f ^^ n) (bot BA)) \<approx>\<^sub>F ((g ^^ n) (bot BA))"
  proof (induction n)
    case 0
    show ?case using eqv by (auto simp: equivp_def reflp_def)
  next
    case (Suc n)
    show ?case by (simp, rule fg[OF Suc.IH])
  qed
qed

lemma BourbakiWitt_fixpoint_congr':
  assumes eqv: "equivp (equiv EA)"
    and proper: "Proper ((equiv EA) \<Rightarrow>\<^sub>r (equiv EA)) f"
    and fg: "\<And>a. (EA : (f a) \<approx>\<^sub>F (g a))"
  shows "EA : (BW_fix f) \<approx>\<^sub>F (BW_fix g)"
proof -
  note proper = proper[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof (rule BourbakiWitt_fixpoint_congr[OF eqv])
    fix a b
    assume ab: "EA : a \<approx>\<^sub>F b"
    have first: "EA : (f a) \<approx>\<^sub>F (f b)" by (rule proper[OF ab])
    have second: "EA : (f b) \<approx>\<^sub>F (g b)" by (rule fg)
    show "EA : (f a) \<approx>\<^sub>F (g b)"
      using eqv first second by (auto simp: equivp_def transp_def)
  qed
qed

end

text \<open>The source theorem @{text BourbakiWitt_fixpoint_relax} is proved
  below after the concrete CPO interpretations, so that its proof uses only
  the explicit source operations.\<close>

locale CPO_sets_Context = PO_sets_Context full empty prop_inj complement intersect union
    indexed_intersect indexed_union equivS included Qaux Paux conj_aux imply_aux
    forall_aux exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "(nat \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "(nat \<Rightarrow> 't) \<Rightarrow> 't"
    and equivS :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and Qaux :: "('t \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't" and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool"
begin

definition oLub_sets :: "'t OmegaLub" where
  "oLub_sets = \<lparr>omega_lub = indexed_union\<rparr>"
definition Bot_sets :: "'t Bot" where "Bot_sets = \<lparr>bot = empty\<rparr>"

method CPO_sets_unfold_CPO_defs =
  (simp add: R_sets_def Equiv_sets_def oLub_sets_def Bot_sets_def)

lemma sets_seq_lub:
  "Order_Operations.seq_least_upper_bound R_sets T (omega_lub oLub_sets T)"
proof (unfold Order_Operations.seq_least_upper_bound_def, intro conjI)
  show "Order_Operations.seq_upper_bound R_sets T (omega_lub oLub_sets T)"
    unfolding Order_Operations.seq_upper_bound_def
  proof (intro allI)
    fix n
    show "R_sets : (T n) \<preceq>\<^sub>F (omega_lub oLub_sets T)"
      by (simp only: R_sets_def oLub_sets_def Order.select_convs OmegaLub.select_convs;
          rule Sets_included_indexed_union)
  qed
  show "\<forall>b. Order_Operations.seq_upper_bound R_sets T b \<longrightarrow>
      (R_sets : (omega_lub oLub_sets T) \<preceq>\<^sub>F b)"
  proof (intro allI impI)
    fix b
    assume upper: "Order_Operations.seq_upper_bound R_sets T b"
    show "R_sets : (omega_lub oLub_sets T) \<preceq>\<^sub>F b"
    proof (simp only: R_sets_def oLub_sets_def Order.select_convs OmegaLub.select_convs;
        rule Sets_indexed_union_included)
      fix n
      show "included (T n) b"
        using upper by (simp add: Order_Operations.seq_upper_bound_def R_sets_def)
    qed
  qed
qed

interpretation CPO_sets:
  CompletePartialOrder_Setoid R_sets Equiv_sets oLub_sets Bot_sets
proof standard
  show "(Equiv_sets : a \<approx>\<^sub>F b) \<Longrightarrow> (R_sets : a \<preceq>\<^sub>F b)" for a b
    by (rule PO_sets_reflexive)
  show "(R_sets : a \<preceq>\<^sub>F b) \<Longrightarrow> (R_sets : b \<preceq>\<^sub>F c) \<Longrightarrow> (R_sets : a \<preceq>\<^sub>F c)" for a b c
    by (rule PO_sets_transitive)
  show "(R_sets : a \<preceq>\<^sub>F b) \<Longrightarrow> (R_sets : b \<preceq>\<^sub>F a) \<Longrightarrow> (Equiv_sets : a \<approx>\<^sub>F b)" for a b
    by (rule PO_sets_antisymmetric)
  show "Order_Operations.seq_mono R_sets T \<Longrightarrow> Order_Operations.seq_least_upper_bound R_sets T (omega_lub oLub_sets T)" for T
    by (rule sets_seq_lub)
  show "Order_Operations.least_element R_sets (bot Bot_sets)"
    by (simp add: Order_Operations.least_element_def R_sets_def Bot_sets_def Sets_empty_included)
qed

interpretation CPOs_sets:
  CompletePartialOrder_Strong_Setoid R_sets Equiv_sets oLub_sets Bot_sets
proof standard
  show "Order_Operations.seq_least_upper_bound R_sets T (omega_lub oLub_sets T)" for T
    by (rule sets_seq_lub)
qed

end

definition CPO_Prop_Context :: bool where "CPO_Prop_Context \<longleftrightarrow> True"

definition R_Prop :: "bool Order" where "R_Prop = \<lparr>order_rel = (\<longrightarrow>)\<rparr>"
definition Equiv_Prop :: "bool Equiv" where "Equiv_Prop = \<lparr>equiv = (\<longleftrightarrow>)\<rparr>"
definition oLub_Prop :: "bool OmegaLub" where "oLub_Prop = \<lparr>omega_lub = Ex\<rparr>"
definition Bot_Prop :: "bool Bot" where "Bot_Prop = \<lparr>bot = False\<rparr>"

method CPO_Prop_unfold_CPO_defs =
  (simp add: R_Prop_def Equiv_Prop_def oLub_Prop_def Bot_Prop_def)

interpretation PO_Prop: PartialOrder_Setoid R_Prop Equiv_Prop
  by standard (auto simp: R_Prop_def Equiv_Prop_def)
interpretation CPO_Prop: CompletePartialOrder_Setoid R_Prop Equiv_Prop oLub_Prop Bot_Prop
  by standard (auto simp: R_Prop_def Equiv_Prop_def oLub_Prop_def Bot_Prop_def
      Order_Operations.seq_mono_def Order_Operations.seq_least_upper_bound_def Order_Operations.seq_upper_bound_def Order_Operations.least_element_def)

definition CPO_Prop_flip_Context :: bool where "CPO_Prop_flip_Context \<longleftrightarrow> True"

definition R_Prop_flip :: "bool Order" where "R_Prop_flip = \<lparr>order_rel = (\<lambda>P Q. Q \<longrightarrow> P)\<rparr>"
definition Equiv_Prop_flip :: "bool Equiv" where "Equiv_Prop_flip = Equiv_Prop"
definition oLub_Prop_flip :: "bool OmegaLub" where "oLub_Prop_flip = \<lparr>omega_lub = All\<rparr>"
definition Bot_Prop_flip :: "bool Bot" where "Bot_Prop_flip = \<lparr>bot = True\<rparr>"

method CPO_Prop_flip_unfold_CPO_defs =
  (simp add: R_Prop_flip_def Equiv_Prop_flip_def Equiv_Prop_def
      oLub_Prop_flip_def Bot_Prop_flip_def)

interpretation PO_Prop_flip: PartialOrder_Setoid R_Prop_flip Equiv_Prop_flip
  by standard (auto simp: R_Prop_flip_def Equiv_Prop_flip_def Equiv_Prop_def)
interpretation CPO_Prop_flip:
  CompletePartialOrder_Setoid R_Prop_flip Equiv_Prop_flip oLub_Prop_flip Bot_Prop_flip
  by standard (auto simp: R_Prop_flip_def Equiv_Prop_flip_def Equiv_Prop_def
      oLub_Prop_flip_def Bot_Prop_flip_def Order_Operations.seq_mono_def Order_Operations.seq_least_upper_bound_def
      Order_Operations.seq_upper_bound_def Order_Operations.least_element_def)

locale CPO_lift_Context = CompletePartialOrder_Setoid RA EA OA BA
  for RA :: "'b Order" and EA :: "'b Equiv" and OA :: "'b OmegaLub" and BA :: "'b Bot"
begin

definition oLub_lift :: "('a \<Rightarrow> 'b) OmegaLub" where
  "oLub_lift = \<lparr>omega_lub = lift_binder (omega_lub OA)\<rparr>"
definition Bot_lift :: "('a \<Rightarrow> 'b) Bot" where
  "Bot_lift = \<lparr>bot = lift_fun0 (bot BA)\<rparr>"

method CPO_lift_unfold_CPO_defs =
  (simp add: oLub_lift_def Bot_lift_def lift_binder_def lift_fun0_def)

interpretation CPO_lift:
  CompletePartialOrder_Setoid "Order_Operations.R_lift RA" "Equiv_Operations.Equiv_lift EA" oLub_lift Bot_lift
proof standard
  show "(Equiv_Operations.Equiv_lift EA : x \<approx>\<^sub>F y) \<Longrightarrow> (Order_Operations.R_lift RA : x \<preceq>\<^sub>F y)" for x y
    by (rule PO_lift_reflexive[OF PO_Reflexive_Setoid])
  show "(Order_Operations.R_lift RA : x \<preceq>\<^sub>F y) \<Longrightarrow> (Order_Operations.R_lift RA : y \<preceq>\<^sub>F z) \<Longrightarrow> (Order_Operations.R_lift RA : x \<preceq>\<^sub>F z)" for x y z
    by (rule PO_lift_transitive[OF PO_Transitive])
  show "(Order_Operations.R_lift RA : x \<preceq>\<^sub>F y) \<Longrightarrow> (Order_Operations.R_lift RA : y \<preceq>\<^sub>F x) \<Longrightarrow> (Equiv_Operations.Equiv_lift EA : x \<approx>\<^sub>F y)" for x y
    by (rule PO_lift_antisymmetric[OF antisymmetricity_setoid])
  show "Order_Operations.seq_mono (Order_Operations.R_lift RA) T \<Longrightarrow> Order_Operations.seq_least_upper_bound (Order_Operations.R_lift RA) T (omega_lub oLub_lift T)" for T
  proof -
    assume mono: "Order_Operations.seq_mono (Order_Operations.R_lift RA) T"
    have point_mono: "Order_Operations.seq_mono RA (\<lambda>n. T n a)" for a
      using mono by (simp add: Order_Operations.seq_mono_def Order_Operations.R_lift_def lift_rel2_def)
    show "Order_Operations.seq_least_upper_bound (Order_Operations.R_lift RA) T (omega_lub oLub_lift T)"
    proof (unfold Order_Operations.seq_least_upper_bound_def, intro conjI)
      show "Order_Operations.seq_upper_bound (Order_Operations.R_lift RA) T (omega_lub oLub_lift T)"
        unfolding Order_Operations.seq_upper_bound_def
      proof (intro allI)
        fix n
        show "(Order_Operations.R_lift RA : T n \<preceq>\<^sub>F omega_lub oLub_lift T)"
        proof (simp only: Order_Operations.R_lift_def oLub_lift_def lift_rel2_def lift_binder_def
            Order.select_convs OmegaLub.select_convs; intro allI)
          fix a
          show "(RA : T n a \<preceq>\<^sub>F omega_lub OA (\<lambda>m. T m a))"
            using CPO_SeqCont[OF point_mono[of a]]
            by (simp add: Order_Operations.seq_least_upper_bound_def Order_Operations.seq_upper_bound_def)
        qed
      qed
      show "\<forall>b. Order_Operations.seq_upper_bound (Order_Operations.R_lift RA) T b \<longrightarrow>
          (Order_Operations.R_lift RA : omega_lub oLub_lift T \<preceq>\<^sub>F b)"
      proof (intro allI impI)
        fix b
        assume upper: "Order_Operations.seq_upper_bound (Order_Operations.R_lift RA) T b"
        show "(Order_Operations.R_lift RA : omega_lub oLub_lift T \<preceq>\<^sub>F b)"
        proof (simp only: Order_Operations.R_lift_def oLub_lift_def lift_rel2_def lift_binder_def
            Order.select_convs OmegaLub.select_convs; intro allI)
          fix a
          have point_upper: "Order_Operations.seq_upper_bound RA (\<lambda>n. T n a) (b a)"
            using upper by (simp add: Order_Operations.seq_upper_bound_def Order_Operations.R_lift_def lift_rel2_def)
          show "(RA : omega_lub OA (\<lambda>n. T n a) \<preceq>\<^sub>F b a)"
            using CPO_SeqCont[OF point_mono[of a]] point_upper
            by (simp add: Order_Operations.seq_least_upper_bound_def)
        qed
      qed
    qed
  qed
  show "Order_Operations.least_element (Order_Operations.R_lift RA) (bot Bot_lift)"
  proof (simp only: Order_Operations.least_element_def Order_Operations.R_lift_def Bot_lift_def lift_rel2_def lift_fun0_def
      Order.select_convs Bot.select_convs; intro allI allI)
    fix x a
    show "(RA : bot BA \<preceq>\<^sub>F x a)"
      using CPO_least by (simp add: Order_Operations.least_element_def)
  qed
qed

end

unbundle no order_scope

unbundle no proper_relation_syntax

end
