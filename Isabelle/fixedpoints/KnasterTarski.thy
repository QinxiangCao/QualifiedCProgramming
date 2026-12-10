theory KnasterTarski
  imports "./PartialOrder_Setoid"
begin

unbundle order_scope


unbundle proper_relation_syntax


context Order_Operations
begin

definition upper_bound :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "upper_bound T bnd \<longleftrightarrow> (\<forall>a. T a \<longrightarrow> (RA : a \<preceq>\<^sub>F bnd))"

definition least_upper_bound :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "least_upper_bound T bnd \<longleftrightarrow>
    upper_bound T bnd \<and> (\<forall>bnd'. upper_bound T bnd' \<longrightarrow> (RA : bnd \<preceq>\<^sub>F bnd'))"

definition lower_bound :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "lower_bound T bnd \<longleftrightarrow> (\<forall>a. T a \<longrightarrow> (RA : bnd \<preceq>\<^sub>F a))"

definition greatest_lower_bound :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "greatest_lower_bound T bnd \<longleftrightarrow>
    lower_bound T bnd \<and> (\<forall>bnd'. lower_bound T bnd' \<longrightarrow> (RA : bnd' \<preceq>\<^sub>F bnd))"

end

record 'a Lub = lub :: "('a \<Rightarrow> bool) \<Rightarrow> 'a"
record 'a Glb = glb :: "('a \<Rightarrow> bool) \<Rightarrow> 'a"

locale Order_Lub_Operations = Order_Operations RA
  for RA :: "'a Order" +
  fixes LA :: "'a Lub"

locale CompleteLattice_Operations =
  Order_Lub_Operations RA LA + Equiv_Operations EA
  for RA :: "'a Order" and EA :: "'a Equiv" and LA :: "'a Lub" +
  fixes GA :: "'a Glb"

locale CompleteLattice_Setoid =
  PartialOrder_Setoid RA EA + CompleteLattice_Operations RA EA LA GA
  for RA :: "'a Order" and EA :: "'a Equiv" and LA :: "'a Lub" and GA :: "'a Glb" +
  assumes CL_Complete_lub: "least_upper_bound T (lub LA T)"
    and lub_congr:
      "(\<And>a. T1 a \<longleftrightarrow> T2 a) \<Longrightarrow> (EA : (lub LA T1) \<approx>\<^sub>F (lub LA T2))"

context CompleteLattice_Setoid
begin
lemma CL_PartialOrder: "PartialOrder_Setoid RA EA" by unfold_locales
end

context Order_Operations
begin

definition lower_than_fp :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "lower_than_fp F x \<longleftrightarrow> RA : x \<preceq>\<^sub>F (F x)"

definition greater_than_fp :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "greater_than_fp F x \<longleftrightarrow> RA : (F x) \<preceq>\<^sub>F x"

end


context Order_Lub_Operations
begin

definition glb_of_lub :: "('a \<Rightarrow> bool) \<Rightarrow> 'a" where
  "glb_of_lub X = lub LA (lower_bound X)"

end


context CompleteLattice_Operations
begin

definition KT_fix_g :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "KT_fix_g f = lub LA (lower_than_fp f)"

definition KT_fix_l :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a" where
  "KT_fix_l f = glb_of_lub (greater_than_fp f)"

end

context CompleteLattice_Setoid
begin

lemma lower_bound_mono:
  "Proper ((\<lambda>X Y. \<forall>a. Y a \<longrightarrow> X a) \<Rightarrow>\<^sub>r (\<lambda>X Y. \<forall>a. X a \<longrightarrow> Y a)) lower_bound"
proof -
  have pointwise: "lower_bound Y b"
    if YX: "\<And>x. Y x \<Longrightarrow> X x" and lb: "lower_bound X b"
    for X Y b
  using that by (auto simp: lower_bound_def)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma upper_bound_mono:
  "Proper ((\<lambda>X Y. \<forall>a. Y a \<longrightarrow> X a) \<Rightarrow>\<^sub>r (\<lambda>X Y. \<forall>a. X a \<longrightarrow> Y a)) upper_bound"
proof -
  have pointwise: "upper_bound Y b"
    if YX: "\<And>x. Y x \<Longrightarrow> X x" and ub: "upper_bound X b"
    for X Y b
  using that by (auto simp: upper_bound_def)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma lub_less_than:
  assumes bound: "\<And>x. X x \<Longrightarrow> (RA : x \<preceq>\<^sub>F y)"
  shows "RA : (lub LA X) \<preceq>\<^sub>F y"
  using CL_Complete_lub[of X] bound
  by (auto simp: least_upper_bound_def upper_bound_def)

lemma less_than_lub:
  assumes Yy: "Y y" and xy: "RA : x \<preceq>\<^sub>F y"
  shows "RA : x \<preceq>\<^sub>F (lub LA Y)"
proof (rule PO_Transitive[OF xy])
  from CL_Complete_lub[of Y] Yy show "RA : y \<preceq>\<^sub>F (lub LA Y)"
    by (auto simp: least_upper_bound_def upper_bound_def)
qed

lemma element_less_than_lub:
  assumes "X x"
  shows "RA : x \<preceq>\<^sub>F (lub LA X)"
  using CL_Complete_lub[of X] assms
  by (auto simp: least_upper_bound_def upper_bound_def)

lemma CL_Complete_glb:
  "greatest_lower_bound T (glb_of_lub T)"
  unfolding greatest_lower_bound_def
proof (intro conjI)
  show "lower_bound T (glb_of_lub T)"
    unfolding lower_bound_def glb_of_lub_def
    by (intro allI impI; rule lub_less_than; auto simp: lower_bound_def)
  show "\<forall>bnd'. lower_bound T bnd' \<longrightarrow> (RA : bnd' \<preceq>\<^sub>F (glb_of_lub T))"
    unfolding glb_of_lub_def
    by (intro allI impI; rule element_less_than_lub; assumption)
qed

lemma lub_mono:
  "Proper ((\<lambda>X Y. \<forall>a. X a \<longrightarrow> Y a) \<Rightarrow>\<^sub>r (order_rel RA)) (lub LA)"
proof -
  have pointwise: "RA : (lub LA X) \<preceq>\<^sub>F (lub LA Y)"
    if XY: "\<And>x. X x \<Longrightarrow> Y x"
    for X Y
  by (rule lub_less_than; rule element_less_than_lub; rule XY)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma glb_congr:
  assumes same: "\<And>a. T1 a \<longleftrightarrow> T2 a"
  shows "EA : (glb_of_lub T1) \<approx>\<^sub>F (glb_of_lub T2)"
  unfolding glb_of_lub_def
  by (rule lub_congr; auto simp: lower_bound_def same)

lemma less_than_glb:
  assumes bound: "\<And>x. X x \<Longrightarrow> (RA : y \<preceq>\<^sub>F x)"
  shows "RA : y \<preceq>\<^sub>F (glb_of_lub X)"
  using CL_Complete_glb[of X] bound
  by (auto simp: greatest_lower_bound_def lower_bound_def)

lemma glb_less_than:
  assumes Yy: "Y y" and yx: "RA : y \<preceq>\<^sub>F x"
  shows "RA : (glb_of_lub Y) \<preceq>\<^sub>F x"
proof (rule PO_Transitive[OF _ yx])
  from CL_Complete_glb[of Y] Yy show "RA : (glb_of_lub Y) \<preceq>\<^sub>F y"
    by (auto simp: greatest_lower_bound_def lower_bound_def)
qed

lemma glb_mono:
  "Proper ((\<lambda>X Y. \<forall>a. Y a \<longrightarrow> X a) \<Rightarrow>\<^sub>r (order_rel RA)) glb_of_lub"
proof -
  have pointwise: "RA : (glb_of_lub X) \<preceq>\<^sub>F (glb_of_lub Y)"
    if YX: "\<And>x. Y x \<Longrightarrow> X x"
    for X Y
  proof (rule less_than_glb)
    fix y assume "Y y"
    then have "X y" by (rule YX)
    then show "RA : (glb_of_lub X) \<preceq>\<^sub>F y"
      using CL_Complete_glb[of X]
      by (auto simp: greatest_lower_bound_def lower_bound_def)
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma glb_less_than_element:
  assumes "X x"
  shows "RA : (glb_of_lub X) \<preceq>\<^sub>F x"
  using CL_Complete_glb[of X] assms
  by (auto simp: greatest_lower_bound_def lower_bound_def)

lemma KnasterTarski_fixpoint_theorem_g:
  assumes mono: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
  shows "EA : (KT_fix_g f) \<approx>\<^sub>F (f (KT_fix_g f))"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof (rule antisymmetricity_setoid)
    show "RA : (KT_fix_g f) \<preceq>\<^sub>F (f (KT_fix_g f))"
      unfolding KT_fix_g_def
    proof (rule lub_less_than)
      fix x assume x: "lower_than_fp f x"
      have x_lub: "RA : x \<preceq>\<^sub>F (lub LA (lower_than_fp f))"
        by (rule element_less_than_lub[where X="lower_than_fp f" and x=x], rule x)
      have xf: "RA : x \<preceq>\<^sub>F (f x)" using x by (simp add: lower_than_fp_def)
      show "RA : x \<preceq>\<^sub>F (f (lub LA (lower_than_fp f)))"
        by (rule PO_Transitive[OF xf mono[OF x_lub]])
    qed
    show "RA : (f (KT_fix_g f)) \<preceq>\<^sub>F (KT_fix_g f)"
      unfolding KT_fix_g_def
    proof -
      have prefix: "RA : (lub LA (lower_than_fp f)) \<preceq>\<^sub>F (f (lub LA (lower_than_fp f)))"
      proof (rule lub_less_than)
        fix x assume x: "lower_than_fp f x"
        have xf: "RA : x \<preceq>\<^sub>F (f x)" using x by (simp add: lower_than_fp_def)
        have xl: "RA : x \<preceq>\<^sub>F (lub LA (lower_than_fp f))"
          by (rule element_less_than_lub[where X="lower_than_fp f" and x=x], rule x)
        show "RA : x \<preceq>\<^sub>F (f (lub LA (lower_than_fp f)))"
          by (rule PO_Transitive[OF xf mono[OF xl]])
      qed
      have member: "lower_than_fp f (f (lub LA (lower_than_fp f)))"
        using mono[OF prefix] by (simp add: lower_than_fp_def)
      show "RA : (f (lub LA (lower_than_fp f))) \<preceq>\<^sub>F (lub LA (lower_than_fp f))"
        by (rule element_less_than_lub[where X="lower_than_fp f" and
            x="f (lub LA (lower_than_fp f))", OF member])
    qed
  qed
qed

lemma KnasterTarski_fixpoint_greatest_fixpoint:
  assumes mono: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and fixed: "EA : x \<approx>\<^sub>F (f x)"
  shows "RA : x \<preceq>\<^sub>F (KT_fix_g f)"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  unfolding KT_fix_g_def
    by (rule element_less_than_lub, unfold lower_than_fp_def, rule PO_Reflexive_Setoid[OF fixed])
qed

lemma KnasterTarski_fixpoint_theorem_l:
  assumes mono: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
  shows "EA : (KT_fix_l f) \<approx>\<^sub>F (f (KT_fix_l f))"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof -
    let ?g = "glb_of_lub (greater_than_fp f)"
    have fg_g: "RA : (f ?g) \<preceq>\<^sub>F ?g"
    proof (rule less_than_glb)
      fix x assume x: "greater_than_fp f x"
      have gx: "RA : ?g \<preceq>\<^sub>F x"
        by (rule glb_less_than_element[where X="greater_than_fp f" and x=x], rule x)
      have fg_fx: "RA : (f ?g) \<preceq>\<^sub>F (f x)" by (rule mono[OF gx])
      have fx_x: "RA : (f x) \<preceq>\<^sub>F x" using x by (simp add: greater_than_fp_def)
      show "RA : (f ?g) \<preceq>\<^sub>F x" by (rule PO_Transitive[OF fg_fx fx_x])
    qed
    have member: "greater_than_fp f (f ?g)"
      using mono[OF fg_g] by (simp add: greater_than_fp_def)
    have g_fg: "RA : ?g \<preceq>\<^sub>F (f ?g)"
      by (rule glb_less_than_element[where X="greater_than_fp f" and x="f ?g", OF member])
    show ?thesis unfolding KT_fix_l_def by (rule antisymmetricity_setoid[OF g_fg fg_g])
  qed
qed

context
  assumes eqv: "equivp (equiv EA)"
begin

lemma KnasterTarski_fixpoint_least_fixpoint:
  assumes mono: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and fixed: "EA : x \<approx>\<^sub>F (f x)"
  shows "RA : (KT_fix_l f) \<preceq>\<^sub>F x"
proof -
  note mono = mono[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  unfolding KT_fix_l_def
    by (rule glb_less_than_element, unfold greater_than_fp_def;
        rule PO_Reflexive_Setoid; use eqv fixed in \<open>auto simp: equivp_def symp_def\<close>)
qed

end

lemma KnasterTarski_fixpoint_least_prefixpoint:
  assumes prefix: "RA : (f x) \<preceq>\<^sub>F x"
  shows "RA : (KT_fix_l f) \<preceq>\<^sub>F x"
  unfolding KT_fix_l_def by (rule glb_less_than_element, use prefix in \<open>simp add: greater_than_fp_def\<close>)

context
  assumes eqv: "equivp (equiv EA)"
begin

lemma KT_fix_l_mono_strong:
  "Proper (((equiv EA) \<Rightarrow>\<^sub>r (order_rel RA)) \<Rightarrow>\<^sub>r (order_rel RA)) KT_fix_l"
proof -
  have pointwise: "RA : (KT_fix_l f) \<preceq>\<^sub>F (KT_fix_l g)"
    if fg: "\<And>x y. (EA : x \<approx>\<^sub>F y) \<Longrightarrow> (RA : (f x) \<preceq>\<^sub>F (g y))"
    for f g
  unfolding KT_fix_l_def
  proof (rule glb_mono[proper_rule_full])
    fix x assume gx: "greater_than_fp g x"
    have xx: "EA : x \<approx>\<^sub>F x" using eqv by (auto simp: equivp_def reflp_def)
    have fx_gx: "RA : (f x) \<preceq>\<^sub>F (g x)" by (rule fg[OF xx])
    have gx_x: "RA : (g x) \<preceq>\<^sub>F x" using gx by (simp add: greater_than_fp_def)
    show "greater_than_fp f x"
      by (simp add: greater_than_fp_def PO_Transitive[OF fx_gx gx_x])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma KT_fix_l_congr_strong:
  "Proper (((equiv EA) \<Rightarrow>\<^sub>r (equiv EA)) \<Rightarrow>\<^sub>r (equiv EA)) KT_fix_l"
proof -
  have pointwise: "EA : (KT_fix_l f) \<approx>\<^sub>F (KT_fix_l g)"
    if fg: "\<And>x y. (EA : x \<approx>\<^sub>F y) \<Longrightarrow> (EA : (f x) \<approx>\<^sub>F (g y))"
    for f g
  proof (rule antisymmetricity_setoid)
    show "RA : (KT_fix_l f) \<preceq>\<^sub>F (KT_fix_l g)"
    proof (rule KT_fix_l_mono_strong[proper_rule_full])
      fix x y assume xy: "EA : x \<approx>\<^sub>F y"
      show "RA : (f x) \<preceq>\<^sub>F (g y)" by (rule PO_Reflexive_Setoid[OF fg[OF xy]])
    qed
    show "RA : (KT_fix_l g) \<preceq>\<^sub>F (KT_fix_l f)"
    proof (rule KT_fix_l_mono_strong[proper_rule_full])
      fix x y assume xy: "EA : x \<approx>\<^sub>F y"
      have yx: "EA : y \<approx>\<^sub>F x" using eqv xy by (auto simp: equivp_def symp_def)
      have fy_gx: "EA : (f y) \<approx>\<^sub>F (g x)" by (rule fg[OF yx])
      have gx_fy: "EA : (g x) \<approx>\<^sub>F (f y)"
        using eqv fy_gx by (auto simp: equivp_def symp_def)
      show "RA : (g x) \<preceq>\<^sub>F (f y)" by (rule PO_Reflexive_Setoid[OF gx_fy])
    qed
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma KT_fix_l_mono:
  assumes mono_f: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and mono_g: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) g"
    and fg: "\<And>x. (RA : (f x) \<preceq>\<^sub>F (g x))"
  shows "RA : (KT_fix_l f) \<preceq>\<^sub>F (KT_fix_l g)"
proof -
  note mono_f = mono_f[proper_rule_full]
  note mono_g = mono_g[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof (rule KnasterTarski_fixpoint_least_prefixpoint)
    have fixed_g: "EA : (KT_fix_l g) \<approx>\<^sub>F (g (KT_fix_l g))"
      by (rule KnasterTarski_fixpoint_theorem_l[proper_rule_full, OF mono_g])
    show "RA : (f (KT_fix_l g)) \<preceq>\<^sub>F (KT_fix_l g)"
      by (rule PO_Transitive[OF fg], rule PO_Reflexive_Setoid;
          use eqv fixed_g in \<open>auto simp: equivp_def symp_def\<close>)
  qed
qed

lemma KT_fix_l_congr:
  assumes mono_f: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
    and mono_g: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) g"
    and fg: "\<And>x. (EA : (f x) \<approx>\<^sub>F (g x))"
  shows "EA : (KT_fix_l f) \<approx>\<^sub>F (KT_fix_l g)"
proof -
  note mono_f = mono_f[proper_rule_full]
  note mono_g = mono_g[proper_rule_full]
  note assms = assms[proper_rule_full]
  show ?thesis
  proof (rule antisymmetricity_setoid)
    show "RA : (KT_fix_l f) \<preceq>\<^sub>F (KT_fix_l g)"
    proof (rule KT_fix_l_mono[proper_rule_full, OF mono_f mono_g])
      fix x show "RA : (f x) \<preceq>\<^sub>F (g x)" by (rule PO_Reflexive_Setoid[OF fg])
    qed
    show "RA : (KT_fix_l g) \<preceq>\<^sub>F (KT_fix_l f)"
    proof (rule KT_fix_l_mono[proper_rule_full, OF mono_g mono_f])
      fix x
      have gf: "EA : (g x) \<approx>\<^sub>F (f x)" using eqv fg[of x]
        by (auto simp: equivp_def symp_def)
      show "RA : (g x) \<preceq>\<^sub>F (f x)" by (rule PO_Reflexive_Setoid[OF gf])
    qed
  qed
qed

end

lemma KT_fix_g_mono:
  assumes fg: "\<And>a. (RA : (f a) \<preceq>\<^sub>F (g a))"
  shows "RA : (KT_fix_g f) \<preceq>\<^sub>F (KT_fix_g g)"
  unfolding KT_fix_g_def
  by (rule lub_mono[proper_rule_full]; auto simp: lower_than_fp_def intro: PO_Transitive fg)

lemma KT_fix_g_congr:
  assumes eqv: "equivp (equiv EA)" and fg: "\<And>a. (EA : (f a) \<approx>\<^sub>F (g a))"
  shows "EA : (KT_fix_g f) \<approx>\<^sub>F (KT_fix_g g)"
  unfolding KT_fix_g_def
proof (rule lub_congr)
  fix a
  have aa: "EA : a \<approx>\<^sub>F a" using eqv by (auto simp: equivp_def reflp_def)
  have proper: "(RA : a \<preceq>\<^sub>F (f a)) \<longleftrightarrow> (RA : a \<preceq>\<^sub>F (g a))"
    by (rule PartialOrder_Setoid_Proper[OF eqv, proper_rule, OF aa fg])
  show "lower_than_fp f a \<longleftrightarrow> lower_than_fp g a"
    using proper by (simp add: lower_than_fp_def)
qed

end


locale CL_lift_Context = CompleteLattice_Setoid RA EA LA GA
  for RA :: "'b Order" and EA :: "'b Equiv" and LA :: "'b Lub" and GA :: "'b Glb"
begin

definition Lub_lift :: "('a \<Rightarrow> 'b) Lub" where
  "Lub_lift = \<lparr>lub = lift_set_summary (lub LA)\<rparr>"
definition Glb_lift :: "('a \<Rightarrow> 'b) Glb" where
  "Glb_lift = \<lparr>glb = lift_set_summary (glb GA)\<rparr>"

method CL_lift_unfold_CL_defs =
  (simp add: Lub_lift_def Glb_lift_def lift_set_summary_def)

interpretation CL_lift:
  CompleteLattice_Setoid "Order_Operations.R_lift RA" "Equiv_Operations.Equiv_lift EA" Lub_lift Glb_lift
proof standard
  show "(Equiv_Operations.Equiv_lift EA : x \<approx>\<^sub>F y) \<Longrightarrow> (Order_Operations.R_lift RA : x \<preceq>\<^sub>F y)" for x y
    by (rule PO_lift_reflexive[OF PO_Reflexive_Setoid])
  show "(Order_Operations.R_lift RA : x \<preceq>\<^sub>F y) \<Longrightarrow> (Order_Operations.R_lift RA : y \<preceq>\<^sub>F z) \<Longrightarrow> (Order_Operations.R_lift RA : x \<preceq>\<^sub>F z)" for x y z
    by (rule PO_lift_transitive[OF PO_Transitive])
  show "(Order_Operations.R_lift RA : x \<preceq>\<^sub>F y) \<Longrightarrow> (Order_Operations.R_lift RA : y \<preceq>\<^sub>F x) \<Longrightarrow> (Equiv_Operations.Equiv_lift EA : x \<approx>\<^sub>F y)" for x y
    by (rule PO_lift_antisymmetric[OF antisymmetricity_setoid])
  show "Order_Operations.least_upper_bound (Order_Operations.R_lift RA) T (lub Lub_lift T)" for T
  proof (unfold Order_Operations.least_upper_bound_def; intro conjI)
    show "Order_Operations.upper_bound (Order_Operations.R_lift RA) T (lub Lub_lift T)"
      unfolding Order_Operations.upper_bound_def Order_Operations.R_lift_def Order.select_convs Lub_lift_def Lub.select_convs
        lift_rel2_def lift_set_summary_def
    proof (intro allI impI allI)
      fix f a assume Tf: "T f"
      let ?F = "\<lambda>b. \<exists>g. T g \<and> g a = b"
      have member: "?F (f a)" using Tf by blast
      have upper: "Order_Operations.upper_bound RA ?F (lub LA ?F)"
        using CL_Complete_lub[of ?F] by (simp add: Order_Operations.least_upper_bound_def)
      show "(RA : f a \<preceq>\<^sub>F lub LA ?F)"
        using upper member by (simp add: Order_Operations.upper_bound_def)
    qed
    show "\<forall>bnd. Order_Operations.upper_bound (Order_Operations.R_lift RA) T bnd \<longrightarrow>
      (Order_Operations.R_lift RA : lub Lub_lift T \<preceq>\<^sub>F bnd)"
    proof (intro allI impI)
      fix bnd assume bound: "Order_Operations.upper_bound (Order_Operations.R_lift RA) T bnd"
      show "(Order_Operations.R_lift RA : lub Lub_lift T \<preceq>\<^sub>F bnd)"
        unfolding Order_Operations.R_lift_def Order.select_convs Lub_lift_def Lub.select_convs
          lift_rel2_def lift_set_summary_def
      proof
        fix a
        let ?F = "\<lambda>b. \<exists>g. T g \<and> g a = b"
        have ub: "Order_Operations.upper_bound RA ?F (bnd a)"
          unfolding Order_Operations.upper_bound_def
        proof (intro allI impI)
          fix b assume "?F b"
          then obtain g where Tg: "T g" and ga: "g a = b" by blast
          from bound Tg have point: "(RA : g a \<preceq>\<^sub>F bnd a)"
            by (simp add: Order_Operations.upper_bound_def Order_Operations.R_lift_def lift_rel2_def)
          show "(RA : b \<preceq>\<^sub>F bnd a)" using point ga by simp
        qed
        have least: "\<And>u. Order_Operations.upper_bound RA ?F u \<Longrightarrow> (RA : lub LA ?F \<preceq>\<^sub>F u)"
          using CL_Complete_lub[of ?F] by (simp add: Order_Operations.least_upper_bound_def)
        show "(RA : lub LA ?F \<preceq>\<^sub>F bnd a)" by (rule least[OF ub])
      qed
    qed
  qed
  show "(\<And>a. T1 a \<longleftrightarrow> T2 a) \<Longrightarrow>
      (Equiv_Operations.Equiv_lift EA : lub Lub_lift T1 \<approx>\<^sub>F lub Lub_lift T2)" for T1 T2
  proof -
    assume same: "\<And>a. T1 a \<longleftrightarrow> T2 a"
    show "(Equiv_Operations.Equiv_lift EA : lub Lub_lift T1 \<approx>\<^sub>F lub Lub_lift T2)"
      unfolding Equiv_Operations.Equiv_lift_def Equiv.select_convs Lub_lift_def Lub.select_convs
        lift_rel2_def lift_set_summary_def
    proof
      fix a
      show "(EA : lub LA (\<lambda>b. \<exists>f. T1 f \<and> f a = b) \<approx>\<^sub>F lub LA (\<lambda>b. \<exists>f. T2 f \<and> f a = b))"
      proof (rule lub_congr)
        fix b show "(\<exists>f. T1 f \<and> f a = b) \<longleftrightarrow>
            (\<exists>f. T2 f \<and> f a = b)"
          using same by blast
      qed
    qed
  qed
qed

end

locale CL_sets_Context = SETS_General_Properties full empty prop_inj complement intersect union
    indexed_intersect indexed_union equivS included Qaux Paux conj_aux imply_aux
    forall_aux exists_aux inj_aux derives_aux +
  PO_sets_Context full empty prop_inj complement intersect union indexed_intersect
    indexed_union equivS included Qaux Paux conj_aux imply_aux forall_aux exists_aux
    inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't" and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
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

definition Lub_sets :: "'t Lub" where "Lub_sets = \<lparr>lub = general_union\<rparr>"
definition Glb_sets :: "'t Glb" where "Glb_sets = \<lparr>glb = general_intersect\<rparr>"

method CL_sets_unfold_CL_defs =
  (simp add: Lub_sets_def Glb_sets_def)

interpretation CL_sets:
  CompleteLattice_Setoid R_sets Equiv_sets Lub_sets Glb_sets
proof standard
  show "(Equiv_sets : x \<approx>\<^sub>F y) \<Longrightarrow> (R_sets : x \<preceq>\<^sub>F y)" for x y
  proof -
    assume h: "(Equiv_sets : x \<approx>\<^sub>F y)"
    have h': "equivS x y" using h by (simp only: Equiv_sets_def Equiv.select_convs)
    have "included x y" using h' Sets_equiv_Sets_included by blast
    then show "(R_sets : x \<preceq>\<^sub>F y)" by (simp only: R_sets_def Order.select_convs)
  qed
  show "(R_sets : x \<preceq>\<^sub>F y) \<Longrightarrow> (R_sets : y \<preceq>\<^sub>F z) \<Longrightarrow> (R_sets : x \<preceq>\<^sub>F z)" for x y z
  proof -
    assume xy: "(R_sets : x \<preceq>\<^sub>F y)" and yz: "(R_sets : y \<preceq>\<^sub>F z)"
    have xy': "included x y" using xy by (simp only: R_sets_def Order.select_convs)
    have yz': "included y z" using yz by (simp only: R_sets_def Order.select_convs)
    have "included x z" by (rule Sets_included_trans[OF xy' yz'])
    then show "(R_sets : x \<preceq>\<^sub>F z)" by (simp only: R_sets_def Order.select_convs)
  qed
  show "(R_sets : x \<preceq>\<^sub>F y) \<Longrightarrow> (R_sets : y \<preceq>\<^sub>F x) \<Longrightarrow> (Equiv_sets : x \<approx>\<^sub>F y)" for x y
  proof -
    assume xy: "(R_sets : x \<preceq>\<^sub>F y)" and yx: "(R_sets : y \<preceq>\<^sub>F x)"
    have xy': "included x y" using xy by (simp only: R_sets_def Order.select_convs)
    have yx': "included y x" using yx by (simp only: R_sets_def Order.select_convs)
    have "equivS x y" using Sets_equiv_Sets_included xy' yx' by blast
    then show "(Equiv_sets : x \<approx>\<^sub>F y)" by (simp only: Equiv_sets_def Equiv.select_convs)
  qed
  show "Order_Operations.least_upper_bound R_sets T (lub Lub_sets T)" for T
    by (auto simp: Order_Operations.least_upper_bound_def Order_Operations.upper_bound_def R_sets_def Lub_sets_def
        intro: Sets_included_general_union Sets_general_union_included)
  show "(\<And>a. T1 a \<longleftrightarrow> T2 a) \<Longrightarrow>
      (Equiv_sets : lub Lub_sets T1 \<approx>\<^sub>F lub Lub_sets T2)" for T1 T2
    by (simp add: Equiv_sets_def Lub_sets_def;
        rule Sets_general_union_congr; assumption)
qed

end

unbundle no order_scope

unbundle no proper_relation_syntax

end
