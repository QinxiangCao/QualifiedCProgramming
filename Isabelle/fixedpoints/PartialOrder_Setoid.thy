theory PartialOrder_Setoid
  imports "./LiftConstructors" SetsClass.SetsDomain "HOL-Eisbach.Eisbach"
begin

unbundle proper_relation_syntax


record 'a Order =
  order_rel :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

record 'a Equiv =
  equiv :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

locale Order_Operations =
  fixes RA :: "'a Order"

locale Equiv_Operations =
  fixes EA :: "'a Equiv"

locale Order_Equiv_Operations =
  Order_Operations RA + Equiv_Operations EA
  for RA :: "'a Order" and EA :: "'a Equiv"

bundle order_scope
begin
notation order_rel ("_ : _ \<preceq>\<^sub>F _" [51, 51, 51] 50)
notation equiv ("_ : _ \<approx>\<^sub>F _" [51, 51, 51] 50)
end

unbundle order_scope


locale AntiSymmetric_Setoid = Order_Equiv_Operations RA EA
  for RA :: "'a Order" and EA :: "'a Equiv" +
  assumes antisymmetricity_setoid:
    "(RA : a \<preceq>\<^sub>F b) \<Longrightarrow> (RA : b \<preceq>\<^sub>F a) \<Longrightarrow> (EA : a \<approx>\<^sub>F b)"

locale PartialOrder_Setoid = AntiSymmetric_Setoid RA EA
  for RA :: "'a Order" and EA :: "'a Equiv" +
  assumes PO_Reflexive_Setoid: "(EA : x \<approx>\<^sub>F y) \<Longrightarrow> (RA : x \<preceq>\<^sub>F y)"
    and PO_Transitive:
      "(RA : x \<preceq>\<^sub>F y) \<Longrightarrow> (RA : y \<preceq>\<^sub>F z) \<Longrightarrow> (RA : x \<preceq>\<^sub>F z)"
begin

lemmas PO_AntiSymmetric_Setoid = antisymmetricity_setoid

context
  assumes eqv: "equivp (equiv EA)"
begin

lemma PartialOrder_Setoid_Reflexive:
  shows "RA : x \<preceq>\<^sub>F x"
  by (rule PO_Reflexive_Setoid, use eqv in \<open>auto simp: equivp_def reflp_def\<close>)

lemma PartialOrder_Setoid_Proper:
  "Proper ((equiv EA) \<Rightarrow>\<^sub>r ((equiv EA) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) (order_rel RA)"
proof -
  have pointwise: "(RA : x \<preceq>\<^sub>F y) \<longleftrightarrow> (RA : x' \<preceq>\<^sub>F y')"
    if xx: "EA : x \<approx>\<^sub>F x'" and yy: "EA : y \<approx>\<^sub>F y'" for x x' y y'
proof
  assume xy: "RA : x \<preceq>\<^sub>F y"
  have x'x: "RA : x' \<preceq>\<^sub>F x"
    by (rule PO_Reflexive_Setoid, use eqv xx in \<open>auto simp: equivp_def symp_def\<close>)
  have yy': "RA : y \<preceq>\<^sub>F y'" by (rule PO_Reflexive_Setoid[OF yy])
  show "RA : x' \<preceq>\<^sub>F y'" by (rule PO_Transitive[OF x'x], rule PO_Transitive[OF xy yy'])
next
  assume xy: "RA : x' \<preceq>\<^sub>F y'"
  have xx': "RA : x \<preceq>\<^sub>F x'" by (rule PO_Reflexive_Setoid[OF xx])
  have y'y: "RA : y' \<preceq>\<^sub>F y"
    by (rule PO_Reflexive_Setoid, use eqv yy in \<open>auto simp: equivp_def symp_def\<close>)
  show "RA : x \<preceq>\<^sub>F y" by (rule PO_Transitive[OF xx'], rule PO_Transitive[OF xy y'y])
qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

end

end

context Equiv_Operations
begin

definition fixpoint :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "fixpoint f a \<longleftrightarrow> EA : a \<approx>\<^sub>F (f a)"

end

context Order_Equiv_Operations
begin

definition least_fixpoint ::
  "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "least_fixpoint f a \<longleftrightarrow>
    fixpoint f a \<and> (\<forall>a'. fixpoint f a' \<longrightarrow> (RA : a \<preceq>\<^sub>F a'))"

definition greatest_fixpoint ::
  "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where
  "greatest_fixpoint f a \<longleftrightarrow>
    fixpoint f a \<and> (\<forall>a'. fixpoint f a' \<longrightarrow> (RA : a' \<preceq>\<^sub>F a))"

end

context PartialOrder_Setoid
begin

lemma ProperR_ProperR':
  assumes eqv: "equivp (equiv EA)"
    and mono: "Proper ((order_rel RA) \<Rightarrow>\<^sub>r (order_rel RA)) f"
  shows "Proper ((equiv EA) \<Rightarrow>\<^sub>r (equiv EA)) f"
proof -
  note mono = mono[proper_rule]
  have pointwise: "EA : (f x) \<approx>\<^sub>F (f y)" if xy: "EA : x \<approx>\<^sub>F y" for x y
proof (rule antisymmetricity_setoid)
  show "RA : (f x) \<preceq>\<^sub>F (f y)" by (rule mono, rule PO_Reflexive_Setoid[OF xy])
  show "RA : (f y) \<preceq>\<^sub>F (f x)"
    by (rule mono, rule PO_Reflexive_Setoid, use eqv xy in \<open>auto simp: equivp_def symp_def\<close>)
qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

end


locale PO_sets_Context = SETS_Properties full empty prop_inj complement intersect union
    indexed_intersect indexed_union equivS included Qaux Paux conj_aux imply_aux
    forall_aux exists_aux inj_aux derives_aux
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

definition R_sets :: "'t Order" where "R_sets = \<lparr>order_rel = included\<rparr>"
definition Equiv_sets :: "'t Equiv" where "Equiv_sets = \<lparr>equiv = equivS\<rparr>"

method PO_sets_unfold_PO_defs =
  (simp add: R_sets_def Equiv_sets_def)

interpretation PO_sets: PartialOrder_Setoid R_sets Equiv_sets
proof standard
  show "(R_sets : a \<preceq>\<^sub>F b) \<Longrightarrow> (R_sets : b \<preceq>\<^sub>F a) \<Longrightarrow> (Equiv_sets : a \<approx>\<^sub>F b)" for a b
  proof -
    assume ab: "(R_sets : a \<preceq>\<^sub>F b)" and ba: "(R_sets : b \<preceq>\<^sub>F a)"
    have ab': "included a b" using ab by (simp add: R_sets_def)
    have ba': "included b a" using ba by (simp add: R_sets_def)
    have "equivS a b" by (rule iffD2[OF Sets_equiv_Sets_included], use ab' ba' in blast)
    then show "(Equiv_sets : a \<approx>\<^sub>F b)" by (simp add: Equiv_sets_def)
  qed
  show "(Equiv_sets : x \<approx>\<^sub>F y) \<Longrightarrow> (R_sets : x \<preceq>\<^sub>F y)" for x y
  proof -
    assume xy: "(Equiv_sets : x \<approx>\<^sub>F y)"
    have xy': "equivS x y" using xy by (simp add: Equiv_sets_def)
    have "included x y" using iffD1[OF Sets_equiv_Sets_included, of x y] xy' by blast
    then show "(R_sets : x \<preceq>\<^sub>F y)" by (simp add: R_sets_def)
  qed
  show "(R_sets : x \<preceq>\<^sub>F y) \<Longrightarrow> (R_sets : y \<preceq>\<^sub>F z) \<Longrightarrow> (R_sets : x \<preceq>\<^sub>F z)" for x y z
  proof -
    assume xy: "(R_sets : x \<preceq>\<^sub>F y)" and yz: "(R_sets : y \<preceq>\<^sub>F z)"
    have xy': "included x y" using xy by (simp add: R_sets_def)
    have yz': "included y z" using yz by (simp add: R_sets_def)
    have "included x z" by (rule Sets_included_trans[OF xy' yz'])
    then show "(R_sets : x \<preceq>\<^sub>F z)" by (simp add: R_sets_def)
  qed
qed

lemma PO_sets_reflexive:
  "(Equiv_sets : x \<approx>\<^sub>F y) \<Longrightarrow> (R_sets : x \<preceq>\<^sub>F y)"
proof -
  assume xy: "Equiv_sets : x \<approx>\<^sub>F y"
  have "equivS x y" using xy by (simp add: Equiv_sets_def)
  then have "included x y" using Sets_equiv_Sets_included by blast
  then show "R_sets : x \<preceq>\<^sub>F y" by (simp add: R_sets_def)
qed

lemma PO_sets_transitive:
  "(R_sets : x \<preceq>\<^sub>F y) \<Longrightarrow> (R_sets : y \<preceq>\<^sub>F z) \<Longrightarrow> (R_sets : x \<preceq>\<^sub>F z)"
proof -
  assume xy: "R_sets : x \<preceq>\<^sub>F y" and yz: "R_sets : y \<preceq>\<^sub>F z"
  have xy': "included x y" using xy by (simp add: R_sets_def)
  have yz': "included y z" using yz by (simp add: R_sets_def)
  have "included x z" by (rule Sets_included_trans[OF xy' yz'])
  then show "R_sets : x \<preceq>\<^sub>F z" by (simp add: R_sets_def)
qed

lemma PO_sets_antisymmetric:
  "(R_sets : x \<preceq>\<^sub>F y) \<Longrightarrow> (R_sets : y \<preceq>\<^sub>F x) \<Longrightarrow> (Equiv_sets : x \<approx>\<^sub>F y)"
proof -
  assume xy: "R_sets : x \<preceq>\<^sub>F y" and yx: "R_sets : y \<preceq>\<^sub>F x"
  have xy': "included x y" using xy by (simp add: R_sets_def)
  have yx': "included y x" using yx by (simp add: R_sets_def)
  have "equivS x y" using Sets_equiv_Sets_included xy' yx' by blast
  then show "Equiv_sets : x \<approx>\<^sub>F y" by (simp add: Equiv_sets_def)
qed

lemma Equiv_equiv_sets:
  "(\<forall>x. equivS x x) \<and>
   (\<forall>x y. equivS x y \<longrightarrow> equivS y x) \<and>
   (\<forall>x y z. equivS x y \<longrightarrow> equivS y z \<longrightarrow> equivS x z)"
  by (rule Sets_equiv_equiv)

end


locale PO_lift_Context = PartialOrder_Setoid RA EA
  for RA :: "'b Order" and EA :: "'b Equiv"

context Order_Operations
begin

definition R_lift where
  "R_lift = \<lparr>order_rel = lift_rel2 (order_rel RA)\<rparr>"

end

context Equiv_Operations
begin

definition Equiv_lift where
  "Equiv_lift = \<lparr>equiv = lift_rel2 (equiv EA)\<rparr>"

end

method PO_lift_unfold_PO_defs =
  (simp only: Order_Operations.R_lift_def Equiv_Operations.Equiv_lift_def lift_rel2_def Order.select_convs Equiv.select_convs)

lemma PO_lift_antisymmetric:
  assumes anti: "\<And>x y. (RA : x \<preceq>\<^sub>F y) \<Longrightarrow> (RA : y \<preceq>\<^sub>F x) \<Longrightarrow> (EA : x \<approx>\<^sub>F y)"
    and xy: "(Order_Operations.R_lift RA) : x \<preceq>\<^sub>F y" and yx: "(Order_Operations.R_lift RA) : y \<preceq>\<^sub>F x"
  shows "(Equiv_Operations.Equiv_lift EA) : x \<approx>\<^sub>F y"
  unfolding Equiv_Operations.Equiv_lift_def Equiv.select_convs lift_rel2_def
proof
  fix a
  have xya: "RA : (x a) \<preceq>\<^sub>F (y a)" using xy
    by (simp only: Order_Operations.R_lift_def Order.select_convs lift_rel2_def)
  have yxa: "RA : (y a) \<preceq>\<^sub>F (x a)" using yx
    by (simp only: Order_Operations.R_lift_def Order.select_convs lift_rel2_def)
  show "EA : (x a) \<approx>\<^sub>F (y a)" by (rule anti[OF xya yxa])
qed

lemma PO_lift_reflexive:
  assumes refl: "\<And>x y. (EA : x \<approx>\<^sub>F y) \<Longrightarrow> (RA : x \<preceq>\<^sub>F y)"
    and xy: "(Equiv_Operations.Equiv_lift EA) : x \<approx>\<^sub>F y"
  shows "(Order_Operations.R_lift RA) : x \<preceq>\<^sub>F y"
  unfolding Order_Operations.R_lift_def Order.select_convs lift_rel2_def
proof
  fix a
  have "EA : (x a) \<approx>\<^sub>F (y a)" using xy
    by (simp only: Equiv_Operations.Equiv_lift_def Equiv.select_convs lift_rel2_def)
  then show "RA : (x a) \<preceq>\<^sub>F (y a)" by (rule refl)
qed

lemma PO_lift_transitive:
  assumes trans: "\<And>x y z. (RA : x \<preceq>\<^sub>F y) \<Longrightarrow> (RA : y \<preceq>\<^sub>F z) \<Longrightarrow> (RA : x \<preceq>\<^sub>F z)"
    and xy: "(Order_Operations.R_lift RA) : x \<preceq>\<^sub>F y" and yz: "(Order_Operations.R_lift RA) : y \<preceq>\<^sub>F z"
  shows "(Order_Operations.R_lift RA) : x \<preceq>\<^sub>F z"
  unfolding Order_Operations.R_lift_def Order.select_convs lift_rel2_def
proof
  fix a
  have xya: "RA : (x a) \<preceq>\<^sub>F (y a)" using xy
    by (simp only: Order_Operations.R_lift_def Order.select_convs lift_rel2_def)
  have yza: "RA : (y a) \<preceq>\<^sub>F (z a)" using yz
    by (simp only: Order_Operations.R_lift_def Order.select_convs lift_rel2_def)
  show "RA : (x a) \<preceq>\<^sub>F (z a)" by (rule trans[OF xya yza])
qed

context PO_lift_Context
begin

interpretation PO_lift: PartialOrder_Setoid "Order_Operations.R_lift RA" "Equiv_Operations.Equiv_lift EA"
proof standard
  show "(Order_Operations.R_lift RA : x \<preceq>\<^sub>F y) \<Longrightarrow> (Order_Operations.R_lift RA : y \<preceq>\<^sub>F x) \<Longrightarrow>
      (Equiv_Operations.Equiv_lift EA : x \<approx>\<^sub>F y)" for x y
    by (rule PO_lift_antisymmetric[OF antisymmetricity_setoid])
  show "(Equiv_Operations.Equiv_lift EA : x \<approx>\<^sub>F y) \<Longrightarrow> (Order_Operations.R_lift RA : x \<preceq>\<^sub>F y)" for x y
    by (rule PO_lift_reflexive[OF PO_Reflexive_Setoid])
  show "(Order_Operations.R_lift RA : x \<preceq>\<^sub>F y) \<Longrightarrow> (Order_Operations.R_lift RA : y \<preceq>\<^sub>F z) \<Longrightarrow>
      (Order_Operations.R_lift RA : x \<preceq>\<^sub>F z)" for x y z
    by (rule PO_lift_transitive[OF PO_Transitive])
qed

end

lemma Equiv_lift_refl:
  assumes refl: "\<And>x. (EA : x \<approx>\<^sub>F x)"
  shows "(Equiv_Operations.Equiv_lift EA) : x \<approx>\<^sub>F x"
  by (simp only: Equiv_Operations.Equiv_lift_def Equiv.select_convs lift_rel2_def; rule allI; rule refl)

lemma Equiv_lift_sym:
  assumes sym: "\<And>x y. (EA : x \<approx>\<^sub>F y) \<Longrightarrow> (EA : y \<approx>\<^sub>F x)"
    and xy: "(Equiv_Operations.Equiv_lift EA) : x \<approx>\<^sub>F y"
  shows "(Equiv_Operations.Equiv_lift EA) : y \<approx>\<^sub>F x"
  unfolding Equiv_Operations.Equiv_lift_def Equiv.select_convs lift_rel2_def
proof
  fix a
  have "EA : (x a) \<approx>\<^sub>F (y a)" using xy
    by (simp only: Equiv_Operations.Equiv_lift_def Equiv.select_convs lift_rel2_def)
  then show "EA : (y a) \<approx>\<^sub>F (x a)" by (rule sym)
qed

lemma Equiv_lift_trans:
  assumes trans: "\<And>x y z. (EA : x \<approx>\<^sub>F y) \<Longrightarrow> (EA : y \<approx>\<^sub>F z) \<Longrightarrow> (EA : x \<approx>\<^sub>F z)"
    and xy: "(Equiv_Operations.Equiv_lift EA) : x \<approx>\<^sub>F y" and yz: "(Equiv_Operations.Equiv_lift EA) : y \<approx>\<^sub>F z"
  shows "(Equiv_Operations.Equiv_lift EA) : x \<approx>\<^sub>F z"
  unfolding Equiv_Operations.Equiv_lift_def Equiv.select_convs lift_rel2_def
proof
  fix a
  have xya: "EA : (x a) \<approx>\<^sub>F (y a)" using xy
    by (simp only: Equiv_Operations.Equiv_lift_def Equiv.select_convs lift_rel2_def)
  have yza: "EA : (y a) \<approx>\<^sub>F (z a)" using yz
    by (simp only: Equiv_Operations.Equiv_lift_def Equiv.select_convs lift_rel2_def)
  show "EA : (x a) \<approx>\<^sub>F (z a)" by (rule trans[OF xya yza])
qed

lemmas Equiv_equiv_lift = Equiv_lift_refl Equiv_lift_sym Equiv_lift_trans

unbundle no order_scope

unbundle no proper_relation_syntax

end
