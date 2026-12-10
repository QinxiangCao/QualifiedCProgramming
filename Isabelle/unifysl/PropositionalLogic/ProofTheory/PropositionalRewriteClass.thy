theory PropositionalRewriteClass
  imports "./Intuitionistic"
begin

unbundle proper_relation_syntax


text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ProofTheory/RewriteClass.v
  Rocq SHA-256: FDD4A862E4F2F652D14E9A96CE48BAC9A9B3435EFDA0686E281598A3298951B6
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ProofTheory/RewriteClass.lean
  Lean SHA-256: 959AC4E811176A37B8B9D21F12C3490A706C99CF2C66F4D86F78DBECC57ACA3E

  The source basename collides with MinimumLogic/ProofTheory/RewriteClass in
  every importing context, so only the Isabelle theory basename is qualified.
  Proper instances become ordinary proved congruence rules in a controlled
  collection; they are intentionally not global simp rules.
\<close>

named_theorems propositional_rewrite

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
begin
notation andp (infixl "&&" 65)
notation derivable1 (infix "|--" 40)
notation iffp (infix "<-->" 50)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation logic_equiv (infix "--||--" 39)
notation negp ("~~ _" [70] 70)
notation orp (infixl "||" 60)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


context
  assumes AX: "MinimumAxiomatization impp provable"
begin

lemma provables_andp_proper_impp:
  assumes AA: "AndAxiomatization impp andp provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))))) andp"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 && y1) \<longrightarrow>\<^sub>p (x2 && y2))"
    if hx: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
    and hy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
    for x1 x2 y1 y2
  proof -
    have left: "\<turnstile>\<^sub>p ((x1 && y1) \<longrightarrow>\<^sub>p x2)"
      by (rule MinimumAxiomatization.provables_impp_trans[OF AX AndAxiomatization.provable_andp_elim1[OF AA] hx])
    have right: "\<turnstile>\<^sub>p ((x1 && y1) \<longrightarrow>\<^sub>p y2)"
      by (rule MinimumAxiomatization.provables_impp_trans[OF AX AndAxiomatization.provable_andp_elim2[OF AA] hy])
    show ?thesis by (rule provables_impp_andp_fold[OF AX AA left right])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_andp_proper_impp[proper_rule, propositional_rewrite]


lemma provables_orp_proper_impp:
  assumes OA: "OrAxiomatization impp orp provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))))) orp"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 || y1) \<longrightarrow>\<^sub>p (x2 || y2))"
    if hx: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
    and hy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
    for x1 x2 y1 y2
  by (rule provables_orp_mono[OF AX OA hx hy])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_orp_proper_impp[proper_rule, propositional_rewrite]


lemma provables_negp_proper_impp:
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)))) negp"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((~~ x1) \<longrightarrow>\<^sub>p (~~ x2))"
    if h: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)"
    for x2 x1
  by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
          IntuitionisticNegAxiomatization.provable_contrapositivePP[OF NA] h])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_negp_proper_impp[proper_rule, propositional_rewrite]


end

lemma provable_iffp_rewrite:
  "RewriteRelation (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))"
  unfolding RewriteRelation_def by simp

context
  assumes AX: "MinimumAxiomatization impp provable"
begin

lemma provable_iffp_equiv:
  assumes IA: "IffAxiomatization impp iffp provable"
  shows "Equivalence (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))"
proof -
  have refl: "Reflexive (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))"
    unfolding Reflexive_def by (blast intro: provable_iffp_refl[OF AX IA])
  have symm: "Symmetric (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))"
  proof (unfold Symmetric_def, intro allI impI)
    fix x y
    assume h: "\<turnstile>\<^sub>p (x <--> y)"
    show "\<turnstile>\<^sub>p (y <--> x)"
      by (rule provables_iffp_intros[OF AX IA
            provables_iffp_elim2[OF AX IA h] provables_iffp_elim1[OF AX IA h]])
  qed
  have trans: "Transitive (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))"
  proof (unfold Transitive_def, intro allI impI)
    fix x y z
    assume hxy: "\<turnstile>\<^sub>p (x <--> y)" and hyz: "\<turnstile>\<^sub>p (y <--> z)"
    have xz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)"
      by (rule MinimumAxiomatization.provables_impp_trans[OF AX provables_iffp_elim1[OF AX IA hxy]
            provables_iffp_elim1[OF AX IA hyz]])
    have zx: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p x)"
      by (rule MinimumAxiomatization.provables_impp_trans[OF AX provables_iffp_elim2[OF AX IA hyz]
            provables_iffp_elim2[OF AX IA hxy]])
    show "\<turnstile>\<^sub>p (x <--> z)" by (rule provables_iffp_intros[OF AX IA xz zx])
  qed
  show ?thesis unfolding Equivalence_def using refl symm trans by blast
qed

lemma provable_proper_iffp:
  assumes IA: "IffAxiomatization impp iffp provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r (\<longleftrightarrow>)) provable"
proof -
  have pointwise: "(\<turnstile>\<^sub>p x) \<longleftrightarrow> (\<turnstile>\<^sub>p y)"
    if h: "\<turnstile>\<^sub>p (x <--> y)"
    for x y
  by (blast intro: MinimumAxiomatization.provables_modus_ponens[OF AX
          provables_iffp_elim1[OF AX IA h]]
        MinimumAxiomatization.provables_modus_ponens[OF AX
          provables_iffp_elim2[OF AX IA h]])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provable_proper_iffp[proper_rule, propositional_rewrite]


lemma provables_impp_proper_iffp:
  assumes IA: "IffAxiomatization impp iffp provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))))) impp"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 \<longrightarrow>\<^sub>p y1) <--> (x2 \<longrightarrow>\<^sub>p y2))"
    if hx: "\<turnstile>\<^sub>p (x1 <--> x2)"
    and hy: "\<turnstile>\<^sub>p (y1 <--> y2)"
    for x1 x2 y1 y2
  proof -
    have forward: "\<turnstile>\<^sub>p ((x1 \<longrightarrow>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<longrightarrow>\<^sub>p y2))"
      by (rule provables_impp_proper_impp[proper_rule, OF AX
            provables_iffp_elim2[OF AX IA hx] provables_iffp_elim1[OF AX IA hy]])
    have backward: "\<turnstile>\<^sub>p ((x2 \<longrightarrow>\<^sub>p y2) \<longrightarrow>\<^sub>p (x1 \<longrightarrow>\<^sub>p y1))"
      by (rule provables_impp_proper_impp[proper_rule, OF AX
            provables_iffp_elim1[OF AX IA hx] provables_iffp_elim2[OF AX IA hy]])
    show ?thesis by (rule provables_iffp_intros[OF AX IA forward backward])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_impp_proper_iffp[proper_rule, propositional_rewrite]


lemma provables_andp_proper_iffp:
  assumes AA: "AndAxiomatization impp andp provable"
    and IA: "IffAxiomatization impp iffp provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))))) andp"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 && y1) <--> (x2 && y2))"
    if hx: "\<turnstile>\<^sub>p (x1 <--> x2)"
    and hy: "\<turnstile>\<^sub>p (y1 <--> y2)"
    for x1 x2 y1 y2
  proof -
    have forward: "\<turnstile>\<^sub>p ((x1 && y1) \<longrightarrow>\<^sub>p (x2 && y2))"
      by (rule provables_andp_proper_impp[proper_rule, OF AX AA
            provables_iffp_elim1[OF AX IA hx] provables_iffp_elim1[OF AX IA hy]])
    have backward: "\<turnstile>\<^sub>p ((x2 && y2) \<longrightarrow>\<^sub>p (x1 && y1))"
      by (rule provables_andp_proper_impp[proper_rule, OF AX AA
            provables_iffp_elim2[OF AX IA hx] provables_iffp_elim2[OF AX IA hy]])
    show ?thesis by (rule provables_iffp_intros[OF AX IA forward backward])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_andp_proper_iffp[proper_rule, propositional_rewrite]


lemma provables_orp_proper_iffp:
  assumes OA: "OrAxiomatization impp orp provable"
    and IA: "IffAxiomatization impp iffp provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))))) orp"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 || y1) <--> (x2 || y2))"
    if hx: "\<turnstile>\<^sub>p (x1 <--> x2)"
    and hy: "\<turnstile>\<^sub>p (y1 <--> y2)"
    for x1 x2 y1 y2
  proof -
    have forward: "\<turnstile>\<^sub>p ((x1 || y1) \<longrightarrow>\<^sub>p (x2 || y2))"
      by (rule provables_orp_proper_impp[proper_rule, OF AX OA
            provables_iffp_elim1[OF AX IA hx] provables_iffp_elim1[OF AX IA hy]])
    have backward: "\<turnstile>\<^sub>p ((x2 || y2) \<longrightarrow>\<^sub>p (x1 || y1))"
      by (rule provables_orp_proper_impp[proper_rule, OF AX OA
            provables_iffp_elim2[OF AX IA hx] provables_iffp_elim2[OF AX IA hy]])
    show ?thesis by (rule provables_iffp_intros[OF AX IA forward backward])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_orp_proper_iffp[proper_rule, propositional_rewrite]


lemma provables_iffp_proper_iffp:
  assumes AA: "AndAxiomatization impp andp provable"
    and IA: "IffAxiomatization impp iffp provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))))) iffp"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 <--> y1) <--> (x2 <--> y2))"
    if hx: "\<turnstile>\<^sub>p (x1 <--> x2)"
    and hy: "\<turnstile>\<^sub>p (y1 <--> y2)"
    for x1 x2 y1 y2
  proof -
    let ?f1 = "(x1 \<longrightarrow>\<^sub>p y1) && (y1 \<longrightarrow>\<^sub>p x1)"
    let ?f2 = "(x2 \<longrightarrow>\<^sub>p y2) && (y2 \<longrightarrow>\<^sub>p x2)"
    have unfold1: "\<turnstile>\<^sub>p ((x1 <--> y1) <--> ?f1)"
      by (rule provable_iffp[OF AX IA AA])
    have unfold2: "\<turnstile>\<^sub>p ((x2 <--> y2) <--> ?f2)"
      by (rule provable_iffp[OF AX IA AA])
    have body: "\<turnstile>\<^sub>p (?f1 <--> ?f2)"
      by (rule provables_andp_proper_iffp[proper_rule, OF AA IA
            provables_impp_proper_iffp[proper_rule, OF IA hx hy]
            provables_impp_proper_iffp[proper_rule, OF IA hy hx]])
    have forward: "\<turnstile>\<^sub>p ((x1 <--> y1) \<longrightarrow>\<^sub>p (x2 <--> y2))"
      by (rule MinimumAxiomatization.provables_impp_trans[OF AX provables_iffp_elim1[OF AX IA unfold1]
            MinimumAxiomatization.provables_impp_trans[OF AX provables_iffp_elim1[OF AX IA body]
              provables_iffp_elim2[OF AX IA unfold2]]])
    have backward: "\<turnstile>\<^sub>p ((x2 <--> y2) \<longrightarrow>\<^sub>p (x1 <--> y1))"
      by (rule MinimumAxiomatization.provables_impp_trans[OF AX provables_iffp_elim1[OF AX IA unfold2]
            MinimumAxiomatization.provables_impp_trans[OF AX provables_iffp_elim2[OF AX IA body]
              provables_iffp_elim2[OF AX IA unfold1]]])
    show ?thesis by (rule provables_iffp_intros[OF AX IA forward backward])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_iffp_proper_iffp[proper_rule, propositional_rewrite]


lemma provables_negp_proper_iffp:
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
    and IA: "IffAxiomatization impp iffp provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))) negp"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((~~ x) <--> (~~ y))"
    if h: "\<turnstile>\<^sub>p (x <--> y)"
    for x y
  by (rule provables_iffp_intros[OF AX IA
          provables_negp_proper_impp[proper_rule, OF AX NA provables_iffp_elim2[OF AX IA h]]
          provables_negp_proper_impp[proper_rule, OF AX NA provables_iffp_elim1[OF AX IA h]]])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_negp_proper_iffp[proper_rule, propositional_rewrite]


lemma derivables_proper_iffp:
  fixes derivable (infix "|---" 40)
  assumes IA: "IffAxiomatization impp iffp provable"
    and B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
    and PD: "ProvableFromDerivable provable derivable"
  shows "Proper ((=) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) derivable"
proof -
  have pointwise: "(\<Phi> |--- x) \<longleftrightarrow> (\<Phi> |--- y)"
    if h: "\<turnstile>\<^sub>p (x <--> y)"
    for x y \<Phi>
  by (blast intro: derivable_proper_impp[proper_rule, OF B M PD refl provables_iffp_elim1[OF AX IA h]]
        derivable_proper_impp[proper_rule, OF B M PD refl provables_iffp_elim2[OF AX IA h]])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare derivables_proper_iffp[proper_rule, propositional_rewrite]


end

context
  assumes BD: "BasicDeduction derivable1"
begin
interpretation B: BasicDeduction derivable1 by fact

lemma derivable1s_impp_proper:
  assumes AD: "AndDeduction andp derivable1"
    and AJ: "ImpAndAdjointDeduction impp andp derivable1"
  shows "Proper ((\<lambda>x y. (y |-- x)) \<Rightarrow>\<^sub>r (derivable1 \<Rightarrow>\<^sub>r derivable1)) impp"
proof -
  have pointwise: "(x1 \<longrightarrow>\<^sub>p y1) |-- (x2 \<longrightarrow>\<^sub>p y2)"
    if x: "x2 |-- x1"
    and y: "y1 |-- y2"
    for x2 x1 y1 y y2
  by (rule derivable1_impp_mono[OF BD AD AJ x y])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare derivable1s_impp_proper[proper_rule, propositional_rewrite]


lemma derivable1s_andp_proper:
  assumes AD: "AndDeduction andp derivable1"
  shows "Proper (derivable1 \<Rightarrow>\<^sub>r (derivable1 \<Rightarrow>\<^sub>r derivable1)) andp"
proof -
  have pointwise: "(x1 && y1) |-- (x2 && y2)"
    if x: "x1 |-- x2"
    and y: "y1 |-- y2"
    for x1 x2 y1 y y2
  by (rule derivable1s_andp_mono[OF BD AD x y])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare derivable1s_andp_proper[proper_rule, propositional_rewrite]


lemma derivable1s_orp_proper:
  assumes OD: "OrDeduction orp derivable1"
  shows "Proper (derivable1 \<Rightarrow>\<^sub>r (derivable1 \<Rightarrow>\<^sub>r derivable1)) orp"
proof -
  have pointwise: "(x1 || y1) |-- (x2 || y2)"
    if x: "x1 |-- x2"
    and y: "y1 |-- y2"
    for x1 x2 y1 y y2
  proof -
    interpret O: OrDeduction orp derivable1 by fact
    have l: "x1 |-- (x2 || y2)"
      by (rule B.derivable1_trans[OF x O.derivable1_orp_intros1])
    have r: "y1 |-- (x2 || y2)"
      by (rule B.derivable1_trans[OF y O.derivable1_orp_intros2])
    show ?thesis by (rule O.derivable1_orp_elim[OF l r])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare derivable1s_orp_proper[proper_rule, propositional_rewrite]


end

lemma derivable1s_negp_proper:
  assumes ND: "IntuitionisticNegDeduction negp derivable1"
  shows "Proper ((\<lambda>x y. (y |-- x)) \<Rightarrow>\<^sub>r derivable1) negp"
proof -
  have pointwise: "(~~ y) |-- (~~ x)"
    if xy: "x |-- y"
    for x y
  by (rule IntuitionisticNegDeduction.derivable1s_contrapositivePP[OF ND xy])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare derivable1s_negp_proper[proper_rule, propositional_rewrite]


lemma logic_equiv_impp_proper:
  assumes E: "ImpLogicEquiv impp logic_equiv"
  shows "Proper (logic_equiv \<Rightarrow>\<^sub>r (logic_equiv \<Rightarrow>\<^sub>r logic_equiv)) impp"
proof -
  have pointwise: "(x1 \<longrightarrow>\<^sub>p y1) --||-- (x2 \<longrightarrow>\<^sub>p y2)"
    if x: "x1 --||-- x2"
    and y: "y1 --||-- y2"
    for x1 x2 y1 y y2
  by (rule ImpLogicEquiv.logic_equiv_impp[OF E x y])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare logic_equiv_impp_proper[proper_rule, propositional_rewrite]


lemma logic_equiv_andp_proper:
  assumes E: "AndLogicEquiv andp logic_equiv"
  shows "Proper (logic_equiv \<Rightarrow>\<^sub>r (logic_equiv \<Rightarrow>\<^sub>r logic_equiv)) andp"
proof -
  have pointwise: "(x1 && y1) --||-- (x2 && y2)"
    if x: "x1 --||-- x2"
    and y: "y1 --||-- y2"
    for x1 x2 y1 y y2
  by (rule AndLogicEquiv.logic_equiv_andp_congr[OF E x y])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare logic_equiv_andp_proper[proper_rule, propositional_rewrite]


lemma logic_equiv_orp_proper:
  assumes E: "OrLogicEquiv orp logic_equiv"
  shows "Proper (logic_equiv \<Rightarrow>\<^sub>r (logic_equiv \<Rightarrow>\<^sub>r logic_equiv)) orp"
proof -
  have pointwise: "(x1 || y1) --||-- (x2 || y2)"
    if x: "x1 --||-- x2"
    and y: "y1 --||-- y2"
    for x1 x2 y1 y y2
  by (rule OrLogicEquiv.logic_equiv_orp_congr[OF E x y])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare logic_equiv_orp_proper[proper_rule, propositional_rewrite]


lemma logic_equiv_negp_proper:
  assumes E: "NegLogicEquiv negp logic_equiv"
  shows "Proper (logic_equiv \<Rightarrow>\<^sub>r logic_equiv) negp"
proof -
  have pointwise: "(~~ x) --||-- (~~ y)"
    if x: "x --||-- y"
    for x y
  by (rule NegLogicEquiv.logic_equiv_negp_intros[OF E x])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare logic_equiv_negp_proper[proper_rule, propositional_rewrite]


lemma logic_equiv_iffp_proper:
  assumes B: "BasicLogicEquiv logic_equiv"
    and IE: "ImpLogicEquiv impp logic_equiv"
    and AE: "AndLogicEquiv andp logic_equiv"
    and FE: "IffLogicEquiv impp andp iffp logic_equiv"
  shows "Proper (logic_equiv \<Rightarrow>\<^sub>r (logic_equiv \<Rightarrow>\<^sub>r logic_equiv)) iffp"
proof -
  have pointwise: "(x1 <--> y1) --||-- (x2 <--> y2)"
    if hx: "x1 --||-- x2"
    and hy: "y1 --||-- y2"
    for x1 x2 y1 y y2
  proof -
    interpret B: BasicLogicEquiv logic_equiv by fact
    interpret F: IffLogicEquiv impp andp iffp logic_equiv by fact
    have left: "(x1 <--> y1) --||-- ((x1 \<longrightarrow>\<^sub>p y1) && (y1 \<longrightarrow>\<^sub>p x1))"
      by (rule B.logic_equiv_symm[OF F.logic_equiv_provable_iffp_intros])
    have middle: "((x1 \<longrightarrow>\<^sub>p y1) && (y1 \<longrightarrow>\<^sub>p x1)) --||-- ((x2 \<longrightarrow>\<^sub>p y2) && (y2 \<longrightarrow>\<^sub>p x2))"
      by (rule logic_equiv_andp_proper[proper_rule, OF AE
            logic_equiv_impp_proper[proper_rule, OF IE hx hy]
            logic_equiv_impp_proper[proper_rule, OF IE hy hx]])
    have right: "((x2 \<longrightarrow>\<^sub>p y2) && (y2 \<longrightarrow>\<^sub>p x2)) --||-- (x2 <--> y2)"
      by (rule F.logic_equiv_provable_iffp_intros)
    show ?thesis by (rule B.logic_equiv_trans[OF left B.logic_equiv_trans[OF middle right]])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare logic_equiv_iffp_proper[proper_rule, propositional_rewrite]


end

unbundle no proper_relation_syntax

end
