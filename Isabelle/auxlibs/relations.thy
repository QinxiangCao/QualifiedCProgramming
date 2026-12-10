theory relations
  imports FP.BourbakiWitt SetsClass.SetsClass
begin

unbundle order_scope


unbundle proper_relation_syntax


context Order_Operations
begin

definition is_lb :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "is_lb X a \<longleftrightarrow> (\<forall>a'. X a' \<longrightarrow> (RA : a \<preceq>\<^sub>F a'))"

definition is_ub :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "is_ub X a \<longleftrightarrow> (\<forall>a'. X a' \<longrightarrow> (RA : a' \<preceq>\<^sub>F a))"

definition is_omega_lb :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "is_omega_lb xs a \<longleftrightarrow> (\<forall>n. (RA : a \<preceq>\<^sub>F (xs n)))"

definition is_omega_ub :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "is_omega_ub xs a \<longleftrightarrow> (\<forall>n. (RA : (xs n) \<preceq>\<^sub>F a))"

definition is_omega_lub :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "is_omega_lub xs a \<longleftrightarrow>
    is_omega_ub xs a \<and> is_lb (is_omega_ub xs) a"

lemma is_omega_lub_sound:
  "is_omega_lub xs a \<Longrightarrow> is_omega_ub xs a"
  by (simp add: Order_Operations.is_omega_lub_def)

lemma is_omega_lub_tight:
  "is_omega_lub xs a \<Longrightarrow> is_lb (is_omega_ub xs) a"
  by (simp add: Order_Operations.is_omega_lub_def)

end

locale Reflexive_Setoid = Order_Equiv_Operations RA EA
  for RA :: "'a Order" and EA :: "'a Equiv" +
  assumes reflexivity_setoid:
    "(EA : a \<approx>\<^sub>F b) \<Longrightarrow> (RA : a \<preceq>\<^sub>F b)"

locale AntiSymmetric_Setoid = Order_Equiv_Operations RA EA
  for RA :: "'a Order" and EA :: "'a Equiv" +
  assumes antisymmetricity_setoid:
    "(RA : a \<preceq>\<^sub>F b) \<Longrightarrow> (RA : b \<preceq>\<^sub>F a) \<Longrightarrow> (EA : a \<approx>\<^sub>F b)"

locale AUX_PartialOrder_Setoid =
  PartialOrder_Setoid.PartialOrder_Setoid RA EA
  for RA :: "'a Order" and EA :: "'a Equiv"
begin

abbreviation le where "le \<equiv> order_rel RA"
abbreviation eqv where "eqv \<equiv> equiv EA"

lemmas PO_Reflexive_Setoid = PO_Reflexive_Setoid
lemmas PO_Transitive = PO_Transitive
lemmas PO_AntiSymmetric_Setoid = PO_AntiSymmetric_Setoid

lemma PartialOrder_Setoid_Proper:
  assumes eqv_equiv:
    "(\<forall>x. eqv x x) \<and>
     (\<forall>x y. eqv x y \<longrightarrow> eqv y x) \<and>
     (\<forall>x y z. eqv x y \<longrightarrow> eqv y z \<longrightarrow> eqv x z)"
  shows "Proper (eqv \<Rightarrow>\<^sub>r (eqv \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) le"
proof -
  have pointwise: "le x y \<longleftrightarrow> le x' y'"
    if xx: "eqv x x'" and yy: "eqv y y'" for x x' y y'
  proof -
    note assms = eqv_equiv xx yy
    show ?thesis
    
    proof
      assume "le x y"
      have sym_x: "eqv x' x" using eqv_equiv assms(2) by blast
      have first: "le x' x" by (rule PO_Reflexive_Setoid[OF sym_x])
      have second: "le x y" by fact
      have third: "le y y'" by (rule PO_Reflexive_Setoid[OF assms(3)])
      have "le x' y" by (rule PO_Transitive[OF first second])
      then show "le x' y'" by (rule PO_Transitive[OF _ third])
    next
      assume "le x' y'"
      have sym_y: "eqv y' y" using eqv_equiv assms(3) by blast
      have first: "le x x'" by (rule PO_Reflexive_Setoid[OF assms(2)])
      have second: "le x' y'" by fact
      have third: "le y' y" by (rule PO_Reflexive_Setoid[OF sym_y])
      have "le x y'" by (rule PO_Transitive[OF first second])
      then show "le x y" by (rule PO_Transitive[OF _ third])
    qed
    
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed
lemma same_omega_ub_same_omega_lub:
  assumes same: "\<And>x. is_omega_ub xs x \<longleftrightarrow> is_omega_ub ys x"
    and x_lub: "is_omega_lub xs x"
    and y_lub: "is_omega_lub ys y"
  shows "eqv x y"
proof (rule PO_AntiSymmetric_Setoid)
  have y_ub_y: "is_omega_ub ys y" by (rule is_omega_lub_sound[OF y_lub])
  have y_ub_x: "is_omega_ub xs y" using same[of y] y_ub_y by simp
  show "le x y"
    using is_omega_lub_tight[OF x_lub] y_ub_x by (simp add: Order_Operations.is_lb_def)
  have x_ub_x: "is_omega_ub xs x" by (rule is_omega_lub_sound[OF x_lub])
  have x_ub_y: "is_omega_ub ys x" using same[of x] x_ub_x by simp
  show "le y x"
    using is_omega_lub_tight[OF y_lub] x_ub_y by (simp add: Order_Operations.is_lb_def)
qed


end

record 'a OmegaLub = omega_lub :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a"
record 'a Bot = bot :: 'a

locale AUX_OmegaFix_Operations =
  fixes OA :: "'a relations.OmegaLub" and BA :: "'a relations.Bot"

definition to_FP_OmegaLub :: "'a relations.OmegaLub \<Rightarrow> 'a BourbakiWitt.OmegaLub" where
  "to_FP_OmegaLub OA =
    \<lparr>BourbakiWitt.OmegaLub.omega_lub = relations.omega_lub OA\<rparr>"

definition to_FP_Bot :: "'a relations.Bot \<Rightarrow> 'a BourbakiWitt.Bot" where
  "to_FP_Bot BA = \<lparr>BourbakiWitt.Bot.bot = relations.bot BA\<rparr>"


context Order_Operations
begin

definition increasing :: "(nat \<Rightarrow> 'a) \<Rightarrow> bool" where
  "increasing xs \<longleftrightarrow> (\<forall>n. (RA : (xs n) \<preceq>\<^sub>F (xs (Suc n))))"

definition is_least :: "'a \<Rightarrow> bool" where
  "is_least a \<longleftrightarrow> (\<forall>a'. (RA : a \<preceq>\<^sub>F a'))"

end


locale OmegaCompletePartialOrder_Setoid = AUX_PartialOrder_Setoid RA EA
  + AUX_OmegaFix_Operations OA BA
  for RA :: "'a Order" and EA :: "'a Equiv"
    and OA :: "'a relations.OmegaLub" and BA :: "'a relations.Bot" +
  assumes oCPO_completeness:
      "increasing xs \<Longrightarrow> is_omega_lub xs (relations.omega_lub OA xs)"
    and bot_is_least: "RA : (relations.bot BA) \<preceq>\<^sub>F a"
begin

abbreviation omega_lub where "omega_lub \<equiv> relations.omega_lub OA"
abbreviation bot where "bot \<equiv> relations.bot BA"

lemma oCPO_PartialOrder: "AUX_PartialOrder_Setoid RA EA"
  by unfold_locales

lemma same_omega_ub_same_omega_lub':
  assumes same: "\<And>x. is_omega_ub xs x \<longleftrightarrow> is_omega_ub ys x"
    and x_inc: "increasing xs" and y_inc: "increasing ys"
  shows "eqv (omega_lub xs) (omega_lub ys)"
  by (rule same_omega_ub_same_omega_lub[OF same
        oCPO_completeness[OF x_inc] oCPO_completeness[OF y_inc]])

end

locale Mono_Operations =
  source_order: Order_Operations RA + target_order: Order_Operations RB
  for RA :: "'a Order" and RB :: "'b Order"
begin

definition mono :: "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "mono f \<longleftrightarrow>
    (\<forall>x y. (RA : x \<preceq>\<^sub>F y) \<longrightarrow> (RB : (f x) \<preceq>\<^sub>F (f y)))"

end


locale Continuous_Operations =
  source_order: Order_Operations RA + target_equiv: Equiv_Operations EB
  for RA :: "'a Order" and OA :: "'a relations.OmegaLub"
    and EB :: "'b Equiv" and OB :: "'b relations.OmegaLub"
begin

definition continuous :: "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "continuous f \<longleftrightarrow>
    (\<forall>X. Order_Operations.increasing RA X \<longrightarrow>
      (EB : (f (relations.omega_lub OA X)) \<approx>\<^sub>F (relations.omega_lub OB (f \<circ> X))))"

end


context
  fixes RA :: "'a Order"
begin

interpretation M: Mono_Operations RA RA .

lemma id_mono: "M.mono id"
  by (simp add: Mono_Operations.mono_def)

end

context
  fixes RA :: "'a Order"
    and RB :: "'b Order"
    and RC :: "'c Order"
begin

interpretation AB: Mono_Operations RA RB .
interpretation BC: Mono_Operations RB RC .
interpretation AC: Mono_Operations RA RC .

lemma compose_mono:
  assumes "AB.mono f" "BC.mono g"
  shows "AC.mono (g \<circ> f)"
  using assms by (auto simp: Mono_Operations.mono_def)

end

context
  fixes RA :: "'a Order"
    and OA :: "'a relations.OmegaLub"
    and EA :: "'a Equiv"
begin

interpretation C: Continuous_Operations RA OA EA OA .

lemma id_continuous:
  assumes eq_refl: "\<And>x. (EA : x \<approx>\<^sub>F x)"
  shows "C.continuous id"
  using eq_refl by (simp add: Continuous_Operations.continuous_def)

end

context
  fixes RA :: "'a Order"
    and RB :: "'b Order"
begin

interpretation A: Order_Operations RA .
interpretation B: Order_Operations RB .
interpretation AB: Mono_Operations RA RB .

lemma increasing_mono_increasing:
  assumes "A.increasing xs" "AB.mono f"
  shows "B.increasing (f \<circ> xs)"
  using assms by (auto simp: Order_Operations.increasing_def Mono_Operations.mono_def)

lemma mono_equiv_congr:
  assumes mono: "AB.mono f"
    and source_reflexive: "\<And>a b. (EA : a \<approx>\<^sub>F b) \<Longrightarrow> (RA : a \<preceq>\<^sub>F b)"
    and source_symmetric: "\<And>a b. (EA : a \<approx>\<^sub>F b) \<Longrightarrow> (EA : b \<approx>\<^sub>F a)"
    and target_antisymmetric:
      "\<And>a b. (RB : a \<preceq>\<^sub>F b) \<Longrightarrow> (RB : b \<preceq>\<^sub>F a) \<Longrightarrow> (EB : a \<approx>\<^sub>F b)"
  shows "Proper ((equiv EA) \<Rightarrow>\<^sub>r (equiv EB)) f"
proof -
  have pointwise: "EB : (f x) \<approx>\<^sub>F (f y)" if equivalent: "EA : x \<approx>\<^sub>F y" for x y
  proof (rule target_antisymmetric)
  show "RB : (f x) \<preceq>\<^sub>F (f y)"
    using mono source_reflexive[OF equivalent]
    by (simp add: Mono_Operations.mono_def)
  show "RB : (f y) \<preceq>\<^sub>F (f x)"
    using mono source_reflexive[OF source_symmetric[OF equivalent]]
    by (simp add: Mono_Operations.mono_def)
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

end

context
  fixes RA :: "'a Order"
    and RB :: "'b Order"
    and RC :: "'c Order"
    and OA :: "'a relations.OmegaLub"
    and OB :: "'b relations.OmegaLub"
    and OC :: "'c relations.OmegaLub"
    and EB :: "'b Equiv"
    and EC :: "'c Equiv"
begin

interpretation A: Order_Operations RA .
interpretation B: Order_Operations RB .
interpretation M_AB: Mono_Operations RA RB .
interpretation M_BC: Mono_Operations RB RC .
interpretation C_AB: Continuous_Operations RA OA EB OB .
interpretation C_BC: Continuous_Operations RB OB EC OC .
interpretation C_AC: Continuous_Operations RA OA EC OC .

lemma compose_continuous:
  assumes f_mono: "M_AB.mono f"
    and g_mono: "M_BC.mono g"
    and f_cont: "C_AB.continuous f"
    and g_cont: "C_BC.continuous g"
    and refB: "\<And>x y. (EB : x \<approx>\<^sub>F y) \<Longrightarrow> (RB : x \<preceq>\<^sub>F y)"
    and symB: "\<And>x y. (EB : x \<approx>\<^sub>F y) \<Longrightarrow> (EB : y \<approx>\<^sub>F x)"
    and antiC: "\<And>x y. (RC : x \<preceq>\<^sub>F y) \<Longrightarrow> (RC : y \<preceq>\<^sub>F x) \<Longrightarrow> (EC : x \<approx>\<^sub>F y)"
    and transC: "\<And>x y z. (EC : x \<approx>\<^sub>F y) \<Longrightarrow> (EC : y \<approx>\<^sub>F z) \<Longrightarrow> (EC : x \<approx>\<^sub>F z)"
  shows "C_AC.continuous (g \<circ> f)"
  unfolding Continuous_Operations.continuous_def
proof (intro allI impI)
  fix X
  assume incX: "A.increasing X"
  have inc_fX: "B.increasing (f \<circ> X)"
    using incX f_mono by (rule increasing_mono_increasing)
  have f_eq: "EB : (f (relations.omega_lub OA X)) \<approx>\<^sub>F (relations.omega_lub OB (f \<circ> X))"
    using f_cont incX by (simp add: Continuous_Operations.continuous_def)
  have g_respects:
    "EC : (g (f (relations.omega_lub OA X))) \<approx>\<^sub>F (g (relations.omega_lub OB (f \<circ> X)))"
  proof (rule antiC)
    show "RC : (g (f (relations.omega_lub OA X))) \<preceq>\<^sub>F (g (relations.omega_lub OB (f \<circ> X)))"
      using g_mono refB[OF f_eq] by (simp add: Mono_Operations.mono_def)
    show "RC : (g (relations.omega_lub OB (f \<circ> X))) \<preceq>\<^sub>F (g (f (relations.omega_lub OA X)))"
      using g_mono refB[OF symB[OF f_eq]] by (simp add: Mono_Operations.mono_def)
  qed
  have g_eq:
    "EC : (g (relations.omega_lub OB (f \<circ> X))) \<approx>\<^sub>F (relations.omega_lub OC (g \<circ> (f \<circ> X)))"
    using g_cont inc_fX by (simp add: Continuous_Operations.continuous_def)
  have composed: "(g \<circ> f) \<circ> X = g \<circ> (f \<circ> X)"
    by (simp add: comp_assoc)
  show "EC : ((g \<circ> f) (relations.omega_lub OA X)) \<approx>\<^sub>F (relations.omega_lub OC ((g \<circ> f) \<circ> X))"
    using transC[OF g_respects g_eq] by (simp add: composed)
qed

end

fun iter :: "nat \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a" where
  "iter 0 f x = x"
| "iter (Suc n) f x = f (iter n f x)"

lemma iter_eq_funpow:
  "iter n f x = (f ^^ n) x"
  by (induction n; simp)

context OmegaCompletePartialOrder_Setoid
begin

interpretation Self_Mono: Mono_Operations RA RA .

lemma iter_bot_increasing:
  assumes "Self_Mono.mono f"
  shows "increasing (\<lambda>n. iter n f bot)"
  unfolding increasing_def
proof
  fix n
  show "le (iter n f bot) (iter (Suc n) f bot)"
    using assms
  proof (induction n)
    case 0
    then show ?case by (simp add: bot_is_least)
  next
    case (Suc n)
    then show ?case by (simp add: Mono_Operations.mono_def)
  qed
qed

lemma iter_S_bot_increasing:
  "Self_Mono.mono f \<Longrightarrow> increasing (\<lambda>n. f (iter n f bot))"
proof -
  assume mono_f: "Self_Mono.mono f"
  have inc: "increasing (\<lambda>n. iter n f bot)"
    by (rule iter_bot_increasing[OF mono_f])
  show "increasing (\<lambda>n. f (iter n f bot))"
    using inc mono_f by (auto simp: increasing_def Mono_Operations.mono_def)
qed

end


context AUX_OmegaFix_Operations
begin

definition BW_LFix :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "BW_LFix f = relations.omega_lub OA (\<lambda>n. iter n f (relations.bot BA))"

end


context OmegaCompletePartialOrder_Setoid
begin

interpretation Self_Mono: Mono_Operations RA RA .
interpretation Self_Continuous: Continuous_Operations RA OA EA OA .

lemma BW_LFix_FP_bridge:
  "BW_LFix f = OmegaFix_Operations.BW_fix (to_FP_OmegaLub OA) (to_FP_Bot BA) f"
proof -
  interpret FP: OmegaFix_Operations "to_FP_OmegaLub OA" "to_FP_Bot BA" .
  show ?thesis
    by (simp add: BW_LFix_def OmegaFix_Operations.BW_fix_def
        to_FP_OmegaLub_def to_FP_Bot_def iter_eq_funpow)
qed

context
  fixes f :: "'a \<Rightarrow> 'a"
  assumes mono_f: "Self_Mono.mono f"
begin

context
  assumes continuous_f: "Self_Continuous.continuous f"
begin

lemma BW_LFix_is_fix:
  assumes eqv_trans: "\<And>x y z. eqv x y \<Longrightarrow> eqv y z \<Longrightarrow> eqv x z"
  shows "eqv (f (BW_LFix f)) (BW_LFix f)"
proof -
  let ?xs = "\<lambda>n. iter n f bot"
  let ?ys = "\<lambda>n. f (iter n f bot)"
  have xs_inc: "increasing ?xs" by (rule iter_bot_increasing[OF mono_f])
  have ys_inc: "increasing ?ys" by (rule iter_S_bot_increasing[OF mono_f])
  have same_ub: "\<And>a. is_omega_ub ?xs a \<longleftrightarrow> is_omega_ub ?ys a"
  proof
    fix a
    assume ub: "is_omega_ub ?xs a"
    have ub_all: "\<forall>n. le (iter n f bot) a"
      using ub unfolding is_omega_ub_def by assumption
    show "is_omega_ub ?ys a"
      unfolding is_omega_ub_def
    proof
      fix n
      have "le (iter (Suc n) f bot) a"
        by (rule ub_all[rule_format])
      then show "le (f (iter n f bot)) a" by simp
    qed
  next
    fix a
    assume ub: "is_omega_ub ?ys a"
    have ub_all: "\<forall>n. le (f (iter n f bot)) a"
      using ub unfolding is_omega_ub_def by assumption
    show "is_omega_ub ?xs a"
      unfolding is_omega_ub_def
    proof
      fix n
      show "le (iter n f bot) a"
      proof (cases n)
        case 0
        then show ?thesis by (simp add: bot_is_least)
      next
        case (Suc m)
        then show ?thesis using ub_all[rule_format, of m] by simp
      qed
    qed
  qed
  have same_ub_rev: "\<And>a. is_omega_ub ?ys a \<longleftrightarrow> is_omega_ub ?xs a"
    using same_ub by blast
  have shifted: "eqv (omega_lub ?ys) (omega_lub ?xs)"
    by (rule same_omega_ub_same_omega_lub'[OF same_ub_rev ys_inc xs_inc])
  have first: "eqv (f (omega_lub ?xs)) (omega_lub ?ys)"
    using continuous_f xs_inc
    by (simp add: Continuous_Operations.continuous_def comp_def)
  show ?thesis
    unfolding BW_LFix_def using eqv_trans[OF first shifted] .
qed

end

lemma BW_LFix_is_least_fix:
  assumes fixed: "eqv (f a) a"
  shows "le (BW_LFix f) a"
proof -
  let ?xs = "\<lambda>n. iter n f bot"
  have inc: "increasing ?xs" by (rule iter_bot_increasing[OF mono_f])
  have lub: "is_omega_lub ?xs (omega_lub ?xs)"
    by (rule oCPO_completeness[OF inc])
  have ub: "is_omega_ub ?xs a"
    unfolding is_omega_ub_def
  proof
    fix n
    show "le (iter n f bot) a"
    proof (induction n)
      case 0
      then show ?case by (simp add: bot_is_least)
    next
      case (Suc n)
      have step: "le (f (iter n f bot)) (f a)"
        using mono_f Suc.IH by (simp add: Mono_Operations.mono_def)
      have fa_a: "le (f a) a" by (rule PO_Reflexive_Setoid[OF fixed])
      show ?case by (simp; rule PO_Transitive[OF step fa_a])
    qed
  qed
  have "le (omega_lub ?xs) a"
    using is_omega_lub_tight[OF lub] ub by (simp add: is_lb_def)
  then show ?thesis by (simp add: BW_LFix_def)
qed

end

end

text \<open>
  The Rocq interface above is an omega-complete partial order modulo an
  explicit setoid.  HOL's standard least fixed point is therefore not a
  replacement for the general locale.  For the equality-based complete
  lattices used by the concrete predicate instances below, however, the
  source iteration is exactly the standard HOL least fixed-point iteration.
\<close>

definition R_while_err :: "('a \<Rightarrow> bool) Order" where
  "R_while_err = \<lparr>order_rel = (\<lambda>P Q. \<forall>x. P x \<longrightarrow> Q x)\<rparr>"

definition Equiv_while_err :: "('a \<Rightarrow> bool) Equiv" where
  "Equiv_while_err = \<lparr>equiv = (\<lambda>P Q. \<forall>x. P x \<longleftrightarrow> Q x)\<rparr>"

interpretation PO_while_err: PartialOrder_Setoid.PartialOrder_Setoid
  "(R_while_err :: ('a \<Rightarrow> bool) Order)"
  "(Equiv_while_err :: ('a \<Rightarrow> bool) Equiv)"
  by standard (auto simp: R_while_err_def Equiv_while_err_def)

definition oLub_while_err :: "('a \<Rightarrow> bool) relations.OmegaLub" where
  "oLub_while_err = \<lparr>omega_lub = (\<lambda>X x. \<exists>n. X n x)\<rparr>"

lemma oLub_while_err_SUP:
  "omega_lub oLub_while_err X = (SUP n. X n)"
  by (rule ext) (simp add: oLub_while_err_def)

definition Bot_while_err :: "('a \<Rightarrow> bool) relations.Bot" where
  "Bot_while_err = \<lparr>bot = (\<lambda>_. False)\<rparr>"

interpretation oCPO_while_err: OmegaCompletePartialOrder_Setoid
  "(R_while_err :: ('a \<Rightarrow> bool) Order)"
  "(Equiv_while_err :: ('a \<Rightarrow> bool) Equiv)"
  oLub_while_err Bot_while_err
  apply standard
  subgoal by (auto simp: Order_Operations.increasing_def Order_Operations.is_omega_lub_def
      Order_Operations.is_omega_ub_def Order_Operations.is_lb_def R_while_err_def oLub_while_err_def)
  subgoal by (auto simp: R_while_err_def Bot_while_err_def)
  done


definition R_while_fin :: "('a \<Rightarrow> 'b \<Rightarrow> bool) Order" where
  "R_while_fin = \<lparr>order_rel = (\<lambda>P Q. \<forall>x y. P x y \<longrightarrow> Q x y)\<rparr>"

definition Equiv_while_fin :: "('a \<Rightarrow> 'b \<Rightarrow> bool) Equiv" where
  "Equiv_while_fin = \<lparr>equiv = (\<lambda>P Q. \<forall>x y. P x y \<longleftrightarrow> Q x y)\<rparr>"

interpretation PO_while_fin: PartialOrder_Setoid.PartialOrder_Setoid
  "(R_while_fin :: ('a \<Rightarrow> 'b \<Rightarrow> bool) Order)"
  "(Equiv_while_fin :: ('a \<Rightarrow> 'b \<Rightarrow> bool) Equiv)"
  by standard (auto simp: R_while_fin_def Equiv_while_fin_def)


definition oLub_while_fin :: "('a \<Rightarrow> 'b \<Rightarrow> bool) relations.OmegaLub" where
  "oLub_while_fin = \<lparr>omega_lub = (\<lambda>X x y. \<exists>n. X n x y)\<rparr>"

lemma oLub_while_fin_SUP:
  "omega_lub oLub_while_fin X = (SUP n. X n)"
  by (rule ext)+ (simp add: oLub_while_fin_def)

definition Bot_while_fin :: "('a \<Rightarrow> 'b \<Rightarrow> bool) relations.Bot" where
  "Bot_while_fin = \<lparr>bot = (\<lambda>_ _. False)\<rparr>"

interpretation oCPO_while_fin: OmegaCompletePartialOrder_Setoid
  "(R_while_fin :: ('a \<Rightarrow> 'b \<Rightarrow> bool) Order)"
  "(Equiv_while_fin :: ('a \<Rightarrow> 'b \<Rightarrow> bool) Equiv)"
  oLub_while_fin Bot_while_fin
  apply standard
  subgoal by (auto simp: Order_Operations.increasing_def Order_Operations.is_omega_lub_def
      Order_Operations.is_omega_ub_def Order_Operations.is_lb_def R_while_fin_def oLub_while_fin_def)
  subgoal by (auto simp: R_while_fin_def Bot_while_fin_def)
  done

lemma Equiv_equiv_while_fin:
  "equivp (equiv (Equiv_while_fin :: ('a \<Rightarrow> 'b \<Rightarrow> bool) Equiv))"
proof (rule equivpI)
  show "reflp (equiv (Equiv_while_fin :: ('a \<Rightarrow> 'b \<Rightarrow> bool) Equiv))"
    by (rule reflpI; simp add: Equiv_while_fin_def)
  show "symp (equiv (Equiv_while_fin :: ('a \<Rightarrow> 'b \<Rightarrow> bool) Equiv))"
    by (rule sympI; auto simp: Equiv_while_fin_def)
  show "transp (equiv (Equiv_while_fin :: ('a \<Rightarrow> 'b \<Rightarrow> bool) Equiv))"
    by (rule transpI; auto simp: Equiv_while_fin_def)
qed

definition BinRel_concat ::
  "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow>
   'a \<Rightarrow> 'c \<Rightarrow> bool" where
  "BinRel_concat R S x z \<longleftrightarrow> (\<exists>y. R x y \<and> S y z)"

definition BinRel_union ::
  "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow>
   'a \<Rightarrow> 'b \<Rightarrow> bool" where
  "BinRel_union R S x y \<longleftrightarrow> R x y \<or> S x y"

lemma BinRel_concat_left_mono:
  "(R_while_fin : X \<preceq>\<^sub>F X') \<Longrightarrow>
   (R_while_fin : (BinRel_concat Y X) \<preceq>\<^sub>F (BinRel_concat Y X'))"
  by (auto simp: R_while_fin_def BinRel_concat_def)

lemma BinRel_concat_omega_union_distr_l:
  "Equiv_while_fin : (BinRel_concat R (omega_lub oLub_while_fin X)) \<approx>\<^sub>F (omega_lub oLub_while_fin (\<lambda>n. BinRel_concat R (X n)))"
  by (auto simp: Equiv_while_fin_def BinRel_concat_def oLub_while_fin_def)

lemma BinRel_concat_left_continuous:
  "Equiv_while_fin : (BinRel_concat R (omega_lub oLub_while_fin X)) \<approx>\<^sub>F (omega_lub oLub_while_fin (\<lambda>n. BinRel_concat R (X n)))"
  by (rule BinRel_concat_omega_union_distr_l)

lemma BinRel_concat_left_mono_and_continuous:
  assumes mono_f: "\<And>X X'. (R_while_fin : X \<preceq>\<^sub>F X') \<Longrightarrow> (R_while_fin : (f X) \<preceq>\<^sub>F (f X'))"
    and continuous_f:
      "\<And>X. (Equiv_while_fin : (f (omega_lub oLub_while_fin X)) \<approx>\<^sub>F (omega_lub oLub_while_fin (f \<circ> X)))"
  shows
    "(\<forall>X X'. (R_while_fin : X \<preceq>\<^sub>F X') \<longrightarrow>
       (R_while_fin : (BinRel_concat Y (f X)) \<preceq>\<^sub>F (BinRel_concat Y (f X')))) \<and>
     (\<forall>X. (Equiv_while_fin : (BinRel_concat Y (f (omega_lub oLub_while_fin X))) \<approx>\<^sub>F (omega_lub oLub_while_fin (\<lambda>n. BinRel_concat Y (f (X n))))))"
  using mono_f continuous_f
  by (auto simp: R_while_fin_def Equiv_while_fin_def BinRel_concat_def
      oLub_while_fin_def comp_def)

lemma union_right2_mono:
  "(R_while_fin : X \<preceq>\<^sub>F X') \<Longrightarrow>
   (R_while_fin : (BinRel_union X Y) \<preceq>\<^sub>F (BinRel_union X' Y))"
  by (auto simp: R_while_fin_def BinRel_union_def)

lemma union_right2_continuous:
  "Equiv_while_fin : (BinRel_union (omega_lub oLub_while_fin X) Y) \<approx>\<^sub>F (omega_lub oLub_while_fin (\<lambda>n. BinRel_union (X n) Y))"
  by (auto simp: Equiv_while_fin_def BinRel_union_def oLub_while_fin_def)

lemma union_right2_mono_and_continuous:
  assumes mono_f: "\<And>X X'. (R_while_fin : X \<preceq>\<^sub>F X') \<Longrightarrow> (R_while_fin : (f X) \<preceq>\<^sub>F (f X'))"
    and continuous_f:
      "\<And>X. (Equiv_while_fin : (f (omega_lub oLub_while_fin X)) \<approx>\<^sub>F (omega_lub oLub_while_fin (f \<circ> X)))"
  shows
    "(\<forall>X X'. (R_while_fin : X \<preceq>\<^sub>F X') \<longrightarrow>
       (R_while_fin : (BinRel_union (f X) Y) \<preceq>\<^sub>F (BinRel_union (f X') Y))) \<and>
     (\<forall>X. (Equiv_while_fin : (BinRel_union (f (omega_lub oLub_while_fin X)) Y) \<approx>\<^sub>F (omega_lub oLub_while_fin (\<lambda>n. BinRel_union (f (X n)) Y))))"
  using mono_f continuous_f
  by (auto simp: R_while_fin_def Equiv_while_fin_def BinRel_union_def
      oLub_while_fin_def comp_def)


definition R_func :: "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Order" where
  "R_func = \<lparr>order_rel = (\<lambda>P Q. \<forall>x y z. P x y z \<longrightarrow> Q x y z)\<rparr>"

definition Equiv_func :: "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Equiv" where
  "Equiv_func = \<lparr>equiv = (\<lambda>P Q. \<forall>x y z. P x y z \<longleftrightarrow> Q x y z)\<rparr>"

interpretation PO_func: PartialOrder_Setoid.PartialOrder_Setoid
  "(R_func :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Order)"
  "(Equiv_func :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Equiv)"
  by standard (auto simp: R_func_def Equiv_func_def)

definition oLub_func :: "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) relations.OmegaLub" where
  "oLub_func = \<lparr>omega_lub = (\<lambda>X x y z. \<exists>n. X n x y z)\<rparr>"

lemma oLub_func_SUP:
  "omega_lub oLub_func X = (SUP n. X n)"
  by (rule ext)+ (simp add: oLub_func_def)

definition Bot_func :: "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) relations.Bot" where
  "Bot_func = \<lparr>bot = (\<lambda>_ _ _. False)\<rparr>"

interpretation oCPO_func: OmegaCompletePartialOrder_Setoid
  "(R_func :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Order)"
  "(Equiv_func :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Equiv)"
  oLub_func Bot_func
  apply standard
  subgoal by (auto simp: Order_Operations.increasing_def Order_Operations.is_omega_lub_def
      Order_Operations.is_omega_ub_def Order_Operations.is_lb_def R_func_def oLub_func_def)
  subgoal by (auto simp: R_func_def Bot_func_def)
  done

lemma Equivalence_func:
  "equivp (equiv (Equiv_func :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Equiv))"
proof (rule equivpI)
  show "reflp (equiv (Equiv_func :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Equiv))"
    by (rule reflpI; simp add: Equiv_func_def)
  show "symp (equiv (Equiv_func :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Equiv))"
    by (rule sympI; auto simp: Equiv_func_def)
  show "transp (equiv (Equiv_func :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool) Equiv))"
    by (rule transpI; auto simp: Equiv_func_def)
qed

definition R_whileret :: "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Order" where
  "R_whileret = \<lparr>order_rel = (\<lambda>P Q. \<forall>x y z u. P x y z u \<longrightarrow> Q x y z u)\<rparr>"

definition Equiv_whileret :: "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Equiv" where
  "Equiv_whileret = \<lparr>equiv = (\<lambda>P Q. \<forall>x y z u. P x y z u \<longleftrightarrow> Q x y z u)\<rparr>"

interpretation PO_whileret: PartialOrder_Setoid.PartialOrder_Setoid
  "(R_whileret :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Order)"
  "(Equiv_whileret :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Equiv)"
  by standard (auto simp: R_whileret_def Equiv_whileret_def)

definition oLub_whileret ::
  "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) relations.OmegaLub" where
  "oLub_whileret = \<lparr>omega_lub = (\<lambda>X x y z u. \<exists>n. X n x y z u)\<rparr>"

lemma oLub_whileret_SUP:
  "omega_lub oLub_whileret X = (SUP n. X n)"
  by (rule ext)+ (simp add: oLub_whileret_def)

definition Bot_whileret ::
  "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) relations.Bot" where
  "Bot_whileret = \<lparr>bot = (\<lambda>_ _ _ _. False)\<rparr>"

interpretation oCPO_whileret: OmegaCompletePartialOrder_Setoid
  "(R_whileret :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Order)"
  "(Equiv_whileret :: ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Equiv)"
  oLub_whileret Bot_whileret
  apply standard
  subgoal by (auto simp: Order_Operations.increasing_def Order_Operations.is_omega_lub_def
      Order_Operations.is_omega_ub_def Order_Operations.is_lb_def R_whileret_def oLub_whileret_def)
  subgoal by (auto simp: R_whileret_def Bot_whileret_def)
  done

lemma Equivalence_whileret:
  "equivp (equiv (Equiv_whileret ::
    ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Equiv))"
proof (rule equivpI)
  show "reflp (equiv (Equiv_whileret ::
      ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Equiv))"
    by (rule reflpI; simp add: Equiv_whileret_def)
  show "symp (equiv (Equiv_whileret ::
      ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Equiv))"
    by (rule sympI; auto simp: Equiv_whileret_def)
  show "transp (equiv (Equiv_whileret ::
      ('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd \<Rightarrow> bool) Equiv))"
    by (rule transpI; auto simp: Equiv_whileret_def)
qed


unbundle no order_scope

unbundle no proper_relation_syntax

end
