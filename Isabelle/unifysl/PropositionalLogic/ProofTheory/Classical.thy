theory Classical
  imports "./TheoryOfClassicalAxioms"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ProofTheory/Classical.v
  Rocq SHA-256: 1C1025C5F22E102B252CC17392CAB6FC95F3600C4C7628F146308FF9911EC20C
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ProofTheory/Classical.lean
  Lean SHA-256: 58958887E1D05E3E28530A9439006F8021039B4371389B73D272E2910FF7FCB8
\<close>

locale ClassicalAxiomatization =
  MinimumLanguage impp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool" +
  assumes provable_peirce_law:
    "\<And>x y. (\<turnstile>\<^sub>p (((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x))"

locale ClassicalSequentCalculus =
  NegLanguage negp + Derivable derivable
  for negp :: "'e \<Rightarrow> 'e" and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_by_contradiction:
    "\<And>\<Phi> x y. ((insert (~~ x) \<Phi>) |--- y) \<Longrightarrow>
      ((insert (~~ x) \<Phi>) |--- (~~ y)) \<Longrightarrow> (\<Phi> |--- x)"

locale ClassicalDeduction =
  OrLanguage orp + NegLanguage negp + Derivable1 derivable1
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_excluded_middle: "\<And>x y. (x |-- (y || (~~ y)))"

locale ClassicalPropositionalLogicEquiv =
  AndLanguage andp + NegLanguage negp + LogicEquiv logic_equiv
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_excluded_middle:
      "\<And>x. (x --||-- (~~ (~~ x)))"
    and logic_equiv_DeMorgen:
      "\<And>x y. ((~~ (x && y)) --||-- ((~~ x) && (~~ y)))"

context
  fixes impp :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr"
    and negp :: "'e expr \<Rightarrow> 'e expr"
    and provable :: "'e expr \<Rightarrow> bool"
  assumes AX: "MinimumAxiomatization impp provable"
    and NA: "IntuitionisticNegAxiomatization impp negp provable"
    and CP: "ClassicalAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation negp ("~~ _" [70] 70)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma provable_by_contradiction:
  shows "\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p (~~ y)) \<longrightarrow>\<^sub>p x))"
proof -
  have PL: "PeirceLaw impp provable"
    by standard (rule ClassicalAxiomatization.provable_peirce_law[OF CP])
  have BC: "ByContradiction impp negp provable"
    by (rule Peirce2ByContradiction[OF AX NA PL])
  show ?thesis by (rule ByContradiction.by_contradiction[OF BC])
qed

lemma provable_double_negp_elim:
  shows "\<turnstile>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p x)"
proof -
  have PL: "PeirceLaw impp provable"
    by standard (rule ClassicalAxiomatization.provable_peirce_law[OF CP])
  have BC: "ByContradiction impp negp provable"
    by (rule Peirce2ByContradiction[OF AX NA PL])
  have DNE: "DoubleNegElimination impp negp provable"
    by (rule ByContradiction2DoubleNegElimination[OF AX BC])
  show ?thesis by (rule DoubleNegElimination.double_negp_elim[OF DNE])
qed

lemma provable_classic_analysis:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y))"
proof -
  have PL: "PeirceLaw impp provable"
    by standard (rule ClassicalAxiomatization.provable_peirce_law[OF CP])
  have BC: "ByContradiction impp negp provable"
    by (rule Peirce2ByContradiction[OF AX NA PL])
  have DNE: "DoubleNegElimination impp negp provable"
    by (rule ByContradiction2DoubleNegElimination[OF AX BC])
  have CA: "ClassicAnalysis impp negp provable"
    by (rule DoubleNegElimination2ClassicAnalysis[OF AX NA DNE])
  show ?thesis by (rule ClassicAnalysis.classic_analysis[OF CA])
qed

context
  fixes orp :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr"
  assumes OA: "OrAxiomatization impp orp provable"
begin
notation orp (infixl "||" 60)


lemma provable_excluded_middle:
  shows "\<turnstile>\<^sub>p (x || (~~ x))"
proof -
  have CA: "ClassicAnalysis impp negp provable"
    by standard (rule provable_classic_analysis)
  have EM: "ExcludedMiddle orp negp provable"
    by (rule ClassicAnalysis2ExcludedMiddle[OF AX OA CA])
  show ?thesis by (rule ExcludedMiddle.excluded_middle[OF EM])
qed

lemma provable_derives_negp_orp:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((~~ x) || y))"
proof -
  have CA: "ClassicAnalysis impp negp provable"
    by standard (rule provable_classic_analysis)
  have ITO: "ImplyToOr impp orp negp provable"
    by (rule ClassicAnalysis2ImplyToOr[OF AX OA CA NA])
  show ?thesis by (rule ImplyToOr.provable_derives_negp_orp[OF ITO])
qed

lemma provable_negp_orp:
  fixes iffp (infix "<-->" 50)
  assumes IA: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) <--> ((~~ x) || y))"
  by (rule provables_iffp_intros[OF AX IA
        provable_derives_negp_orp
        provable_neqp_orp_derives[OF AX OA NA]])

end

end

lemma Peirce2cpAX:
  fixes impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes P: "PeirceLaw impp provable"
  shows "ClassicalAxiomatization impp provable"
proof
  fix x y
  show "\<turnstile>\<^sub>p (((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)"
    by (rule PeirceLaw.provable_peirce_law[OF P])
qed

lemma derivable_excluded_middle:
  fixes derivable (infix "|---" 40)
    and negp ("~~ _" [70] 70)
    and orp (infixl "||" 60)
  assumes B: "BasicSequentCalculus derivable"
    and O: "OrSequentCalculus orp derivable"
    and N: "IntuitionisticNegSequentCalculus negp derivable"
    and C: "ClassicalSequentCalculus negp derivable"
  shows "\<Phi> |--- (x || (~~ x))"
proof -
  interpret B: BasicSequentCalculus derivable by fact
  interpret O: OrSequentCalculus orp derivable by fact
  interpret N: IntuitionisticNegSequentCalculus negp derivable by fact
  interpret C: ClassicalSequentCalculus negp derivable by fact
  let ?t = "x || (~~ x)"
  let ?base = "insert (~~ ?t) \<Phi>"
  have neg_x: "?base |--- (~~ x)"
  proof -
    have dx: "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
    have dt: "(insert x \<Phi>) |--- ?t"
      by (rule O.derivables_orp_intros1[OF dx])
    show ?thesis by (rule N.derivables_contrapositivePP[OF dt])
  qed
  have pos_x: "?base |--- x"
  proof (rule C.derivables_by_contradiction[where y="~~ x"])
    show "insert (~~ x) ?base |--- (~~ x)"
      by (rule B.derivable_assum) simp
    have dn: "(insert (~~ x) \<Phi>) |--- (~~ x)"
      by (rule B.derivable_assum) simp
    have dt: "(insert (~~ x) \<Phi>) |--- ?t"
      by (rule O.derivables_orp_intros2[OF dn])
    have dt': "insert (~~ x) ?base |--- ?t"
      by (rule B.deduction_weaken[OF _ dt]) auto
    have dnn: "insert (~~ ?t) ?base |--- (~~ (~~ x))"
      by (rule N.derivables_contrapositivePP[OF dt'])
    show "insert (~~ x) ?base |--- (~~ (~~ x))"
      by (rule B.deduction_weaken[OF _ dnn]) auto
  qed
  show ?thesis by (rule C.derivables_by_contradiction[OF pos_x neg_x])
qed

context
  fixes derivable impp provable
  assumes PD: "ProvableFromDerivable provable derivable"
    and B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
    and AX: "MinimumAxiomatization impp provable"
begin
notation derivable (infix "|---" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation M: MinimumSequentCalculus impp derivable by fact
interpretation PD: ProvableFromDerivable provable derivable by fact
interpretation B: BasicSequentCalculus derivable by fact

lemma Axiomatization2SequentCalculus_cpSC:
  fixes negp ("~~ _" [70] 70)
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
    and CP: "ClassicalAxiomatization impp provable"
  shows "ClassicalSequentCalculus negp derivable"
proof -
  show ?thesis
  proof
    fix \<Phi> x y
    assume dy: "(insert (~~ x) \<Phi>) |--- y"
      and dny: "(insert (~~ x) \<Phi>) |--- (~~ y)"
    have iy: "\<Phi> |--- ((~~ x) \<longrightarrow>\<^sub>p y)"
      using derivables_impp_theorem[OF B M] dy by blast
    have iny: "\<Phi> |--- ((~~ x) \<longrightarrow>\<^sub>p (~~ y))"
      using derivables_impp_theorem[OF B M] dny by blast
    have bc: "\<Phi> |--- (((~~ x) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p (~~ y)) \<longrightarrow>\<^sub>p x))"
      by (rule derivables_weaken0[OF B PD provable_by_contradiction[OF AX NA CP]])
    have step: "\<Phi> |--- (((~~ x) \<longrightarrow>\<^sub>p (~~ y)) \<longrightarrow>\<^sub>p x)"
      by (rule M.derivables_modus_ponens[OF iy bc])
    show "\<Phi> |--- x" by (rule M.derivables_modus_ponens[OF iny step])
  qed
qed

register_conversion reg_Axiomatization2SequentCalculus_cpSC P2D_reg_token 10 cpSC Axiomatization2SequentCalculus_cpSC

lemma SequentCalculus2Axiomatization_cpAX:
  fixes negp ("~~ _" [70] 70)
  assumes N: "IntuitionisticNegAxiomatization impp negp provable"
    and C: "ClassicalSequentCalculus negp derivable"
  shows "ClassicalAxiomatization impp provable"
proof -
  interpret C: ClassicalSequentCalculus negp derivable by fact
  have bc: "\<And>x y. (\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p (~~ y)) \<longrightarrow>\<^sub>p x)))"
  proof -
    fix x y
    let ?hy = "(~~ x) \<longrightarrow>\<^sub>p y"
    let ?hn = "(~~ x) \<longrightarrow>\<^sub>p (~~ y)"
    let ?G = "insert ?hn (insert ?hy {})"
    have dy: "(insert (~~ x) ?G) |--- y"
    proof -
      have dn: "(insert (~~ x) ?G) |--- (~~ x)"
        by (rule B.derivable_assum) simp
      have dh: "(insert (~~ x) ?G) |--- ?hy"
        by (rule B.derivable_assum) simp
      show ?thesis by (rule M.derivables_modus_ponens[OF dn dh])
    qed
    have dny: "(insert (~~ x) ?G) |--- (~~ y)"
    proof -
      have dn: "(insert (~~ x) ?G) |--- (~~ x)"
        by (rule B.derivable_assum) simp
      have dh: "(insert (~~ x) ?G) |--- ?hn"
        by (rule B.derivable_assum) simp
      show ?thesis by (rule M.derivables_modus_ponens[OF dn dh])
    qed
    have dx: "?G |--- x" by (rule C.derivables_by_contradiction[OF dy dny])
    have one: "(insert ?hy {}) |--- (?hn \<longrightarrow>\<^sub>p x)"
      using M.derivables_impp_intros[OF dx] by simp
    have two: "{} |--- (?hy \<longrightarrow>\<^sub>p (?hn \<longrightarrow>\<^sub>p x))"
      using M.derivables_impp_intros[OF one] by simp
    show "\<turnstile>\<^sub>p (?hy \<longrightarrow>\<^sub>p (?hn \<longrightarrow>\<^sub>p x))"
      using two PD.provable_derivable[unfolded empty_context_def] by blast
  qed
  have BC: "ByContradiction impp negp provable" by standard (rule bc)
  have DNE: "DoubleNegElimination impp negp provable"
    by (rule ByContradiction2DoubleNegElimination[OF AX BC])
  have CA: "ClassicAnalysis impp negp provable"
    by (rule DoubleNegElimination2ClassicAnalysis[OF AX N DNE])
  have PL: "PeirceLaw impp provable"
    by (rule ClassicAnalysis2PeirceLaw[OF AX N CA])
  show ?thesis by (rule Peirce2cpAX[OF PL])
qed

register_conversion reg_SequentCalculus2Axiomatization_cpAX D2P_reg_token 8 cpAX SequentCalculus2Axiomatization_cpAX

end

context
  fixes impp provable negp
  assumes AX: "MinimumAxiomatization impp provable"
    and N: "IntuitionisticNegAxiomatization impp negp provable"
    and C: "ClassicalAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation negp ("~~ _" [70] 70)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact

lemma provable_double_negp:
  fixes iffp (infix "<-->" 50)
  assumes I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((~~ (~~ x)) <--> x)"
proof -
  interpret I: IffAxiomatization impp iffp provable by fact
  have forward: "\<turnstile>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p x)"
    by (rule provable_double_negp_elim[OF AX N C])
  have backward: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ (~~ x)))"
    by (rule IntuitionisticNegAxiomatization.provable_double_negp_intros[OF N])
  have intro: "\<turnstile>\<^sub>p (((~~ (~~ x)) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (~~ (~~ x))) \<longrightarrow>\<^sub>p ((~~ (~~ x)) <--> x)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (~~ (~~ x))) \<longrightarrow>\<^sub>p ((~~ (~~ x)) <--> x))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

lemma Classical2GodelDummett:
  fixes orp (infixl "||" 60)
  assumes O: "OrAxiomatization impp orp provable"
  shows "GodelDummettAxiomatization impp orp provable"
proof -
  interpret O: OrAxiomatization impp orp provable by fact
  interpret N: IntuitionisticNegAxiomatization impp negp provable by fact
  show ?thesis
  proof
    fix x y
    let ?g = "(x \<longrightarrow>\<^sub>p y) || (y \<longrightarrow>\<^sub>p x)"
    have positive: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ?g)"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX AX.provable_axiom1 O.provable_orp_intros2])
    have negative: "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p ?g)"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX N.provable_contradiction_elim1
            O.provable_orp_intros1])
    have one: "\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p ?g) \<longrightarrow>\<^sub>p ?g)"
      by (rule AX.provables_modus_ponens[OF provable_classic_analysis[OF AX N C] positive])
    show "\<turnstile>\<^sub>p ?g" by (rule AX.provables_modus_ponens[OF one negative])
  qed
qed

lemma provable_contrapositiveNN:
  shows "\<turnstile>\<^sub>p (((~~ y) \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
proof -
  interpret N: IntuitionisticNegAxiomatization impp negp provable by fact
  have base: "\<turnstile>\<^sub>p (((~~ y) \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p (~~ (~~ y))))"
    by (rule N.provable_contrapositivePP)
  have xdn: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ (~~ x)))"
    by (rule N.provable_double_negp_intros)
  have step1: "\<turnstile>\<^sub>p (((~~ (~~ x)) \<longrightarrow>\<^sub>p (~~ (~~ y))) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ (~~ y))))"
    by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
          MinimumAxiomatization.provable_impp_trans[OF AX] xdn])
  have yd: "\<turnstile>\<^sub>p ((~~ (~~ y)) \<longrightarrow>\<^sub>p y)"
    by (rule provable_double_negp_elim[OF AX N C])
  have step2: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (~~ (~~ y))) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
    by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX yd])
  have bridge: "\<turnstile>\<^sub>p (((~~ (~~ x)) \<longrightarrow>\<^sub>p (~~ (~~ y))) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX step1 step2])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX base bridge])
qed

lemma provable_contrapositiveNP:
  shows "\<turnstile>\<^sub>p (((~~ y) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p y))"
proof -
  interpret N: IntuitionisticNegAxiomatization impp negp provable by fact
  have lift: "\<turnstile>\<^sub>p (((~~ y) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((~~ y) \<longrightarrow>\<^sub>p (~~ (~~ x))))"
    by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX N.provable_double_negp_intros])
  have nn: "\<turnstile>\<^sub>p (((~~ y) \<longrightarrow>\<^sub>p (~~ (~~ x))) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p y))"
    by (rule provable_contrapositiveNN)
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX lift nn])
qed

lemma provables_classic:
  assumes xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
    and nxy: "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p y)"
  shows "\<turnstile>\<^sub>p y"
proof -
  have one: "\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y)"
    by (rule AX.provables_modus_ponens[OF provable_classic_analysis[OF AX N C] xy])
  show ?thesis by (rule AX.provables_modus_ponens[OF one nxy])
qed

lemma provable_impp_negp_derives:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p (~~ x))"
proof -
  let ?a = "x \<longrightarrow>\<^sub>p (~~ x)"
  let ?r = "(~~ x) \<longrightarrow>\<^sub>p (~~ x)"
  have ca: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (?r \<longrightarrow>\<^sub>p (~~ x)))"
    by (rule provable_classic_analysis[OF AX N C])
  have refl: "\<turnstile>\<^sub>p ?r" by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  have ar: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p ?r)" by (rule MinimumAxiomatization.aux_minimun_rule00[OF AX refl])
  have distribute: "\<turnstile>\<^sub>p ((?a \<longrightarrow>\<^sub>p (?r \<longrightarrow>\<^sub>p (~~ x))) \<longrightarrow>\<^sub>p ((?a \<longrightarrow>\<^sub>p ?r) \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p (~~ x))))"
    by (rule AX.provable_axiom2)
  have one: "\<turnstile>\<^sub>p ((?a \<longrightarrow>\<^sub>p ?r) \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p (~~ x)))"
    by (rule AX.provables_modus_ponens[OF distribute ca])
  show ?thesis by (rule AX.provables_modus_ponens[OF one ar])
qed

end

context
  fixes derivable
  assumes B: "BasicSequentCalculus derivable"
begin
notation derivable (infix "|---" 40)

interpretation B: BasicSequentCalculus derivable by fact

context
  fixes negp
  assumes C: "ClassicalSequentCalculus negp derivable"
begin
notation negp ("~~ _" [70] 70)

interpretation C: ClassicalSequentCalculus negp derivable by fact

context
  fixes impp
  assumes M: "MinimumSequentCalculus impp derivable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)

interpretation M: MinimumSequentCalculus impp derivable by fact

lemma derivables_contrapositiveNN:
  assumes h: "\<Phi> |--- ((~~ y) \<longrightarrow>\<^sub>p (~~ x))"
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
proof -
  let ?G = "insert x \<Phi>"
  have result: "?G |--- y"
  proof (rule C.derivables_by_contradiction[where y=x])
    show "(insert (~~ y) ?G) |--- x" by (rule B.derivable_assum) simp
    have dn_y: "(insert (~~ y) ?G) |--- (~~ y)"
      by (rule B.derivable_assum) simp
    have dh: "(insert (~~ y) ?G) |--- ((~~ y) \<longrightarrow>\<^sub>p (~~ x))"
      by (rule B.deduction_weaken[OF _ h]) auto
    show "(insert (~~ y) ?G) |--- (~~ x)"
      by (rule M.derivables_modus_ponens[OF dn_y dh])
  qed
  show ?thesis by (rule M.derivables_impp_intros[OF result])
qed

lemma derivables_contrapositiveNP:
  assumes h: "\<Phi> |--- ((~~ y) \<longrightarrow>\<^sub>p x)"
  shows "\<Phi> |--- ((~~ x) \<longrightarrow>\<^sub>p y)"
proof -
  let ?G = "insert (~~ x) \<Phi>"
  have result: "?G |--- y"
  proof (rule C.derivables_by_contradiction[where y=x])
    have dn_y: "(insert (~~ y) ?G) |--- (~~ y)"
      by (rule B.derivable_assum) simp
    have dh: "(insert (~~ y) ?G) |--- ((~~ y) \<longrightarrow>\<^sub>p x)"
      by (rule B.deduction_weaken[OF _ h]) auto
    show "(insert (~~ y) ?G) |--- x"
      by (rule M.derivables_modus_ponens[OF dn_y dh])
    show "(insert (~~ y) ?G) |--- (~~ x)"
      by (rule B.derivable_assum) simp
  qed
  show ?thesis by (rule M.derivables_impp_intros[OF result])
qed

end

lemma derivables_negp_fold2:
  assumes h: "(insert x \<Phi>) |--- (~~ x)"
  shows "\<Phi> |--- (~~ x)"
proof -
  let ?G = "insert (~~ (~~ x)) \<Phi>"
  have dx: "?G |--- x"
  proof (rule C.derivables_by_contradiction[where y="~~ x"])
    show "(insert (~~ x) ?G) |--- (~~ x)"
      by (rule B.derivable_assum) simp
    show "(insert (~~ x) ?G) |--- (~~ (~~ x))"
      by (rule B.derivable_assum) simp
  qed
  have h': "(insert x ?G) |--- (~~ x)"
    by (rule B.deduction_weaken[OF _ h]) auto
  have dn: "?G |--- (~~ x)" by (rule B.deduction_subst1[OF dx h'])
  show ?thesis by (rule C.derivables_by_contradiction[OF dx dn])
qed

lemma derivable_double_negp_rev:
  shows "(insert (~~ (~~ x)) \<Phi>) |--- x"
proof -
  show ?thesis
  proof (rule C.derivables_by_contradiction[where y="~~ x"])
    show "(insert (~~ x) (insert (~~ (~~ x)) \<Phi>)) |--- (~~ x)"
      by (rule B.derivable_assum) simp
    show "(insert (~~ x) (insert (~~ (~~ x)) \<Phi>)) |--- (~~ (~~ x))"
      by (rule B.derivable_assum) simp
  qed
qed

lemma aux_classical_to_contrapositivepp:
  assumes h: "(insert y \<Phi>) |--- x"
  shows "(insert (~~ x) \<Phi>) |--- (~~ y)"
proof -
  let ?G = "insert (~~ x) \<Phi>"
  have result: "?G |--- (~~ y)"
  proof (rule C.derivables_by_contradiction[where y=x])
    let ?H = "insert (~~ (~~ y)) ?G"
    have dy: "?H |--- y"
      by (rule derivable_double_negp_rev)
    have h': "(insert y ?H) |--- x"
      by (rule B.deduction_weaken[OF _ h]) auto
    show "?H |--- x" by (rule B.deduction_subst1[OF dy h'])
    show "?H |--- (~~ x)" by (rule B.derivable_assum) simp
  qed
  show ?thesis by (rule result)
qed

lemma aux_classical_to_contradiction_elim:
  assumes dx: "\<Phi> |--- x"
    and dnx: "\<Phi> |--- (~~ x)"
  shows "\<Phi> |--- y"
proof -
  show ?thesis
  proof (rule C.derivables_by_contradiction[where y=x])
    show "(insert (~~ y) \<Phi>) |--- x"
      by (rule B.deduction_weaken[OF _ dx]) auto
    show "(insert (~~ y) \<Phi>) |--- (~~ x)"
      by (rule B.deduction_weaken[OF _ dnx]) auto
  qed
qed

lemma aux_classical_to_provable_double_negp_intros:
  assumes dx: "\<Phi> |--- x"
  shows "\<Phi> |--- (~~ (~~ x))"
proof -
  show ?thesis
  proof (rule C.derivables_by_contradiction[where y=x])
    show "(insert (~~ (~~ (~~ x))) \<Phi>) |--- x"
      by (rule B.deduction_weaken[OF _ dx]) auto
    show "(insert (~~ (~~ (~~ x))) \<Phi>) |--- (~~ x)"
      by (rule derivable_double_negp_rev)
  qed
qed

lemma Classical2Intuitionistic_cSC:
  shows "IntuitionisticNegSequentCalculus negp derivable"
proof
  fix \<Phi> x y
  assume h: "(insert y \<Phi>) |--- x"
  show "(insert (~~ x) \<Phi>) |--- (~~ y)"
    by (rule aux_classical_to_contrapositivepp[OF h])
next
  fix \<Phi> x y
  assume dx: "\<Phi> |--- x" and dn: "\<Phi> |--- (~~ x)"
  show "\<Phi> |--- y"
    by (rule aux_classical_to_contradiction_elim[OF dx dn])
next
  fix \<Phi> x
  assume dx: "\<Phi> |--- x"
  show "\<Phi> |--- (~~ (~~ x))"
    by (rule aux_classical_to_provable_double_negp_intros[OF dx])
qed

end

context
  fixes negp
  assumes N: "IntuitionisticNegSequentCalculus negp derivable"
begin
notation negp ("~~ _" [70] 70)

interpretation N: IntuitionisticNegSequentCalculus negp derivable by fact

context
  fixes andp
  assumes A: "AndSequentCalculus andp derivable"
begin
notation andp (infixl "&&" 65)


lemma derivables_negp_andp_fold1_:
  assumes h: "\<Phi> |--- (~~ P)"
  shows "\<Phi> |--- (~~ (P && Q))"
proof -
  interpret A: AndSequentCalculus andp derivable by fact
  interpret N: IntuitionisticNegSequentCalculus negp derivable by fact
  have da: "(insert (P && Q) \<Phi>) |--- (P && Q)"
    by (rule B.derivable_assum) simp
  have dp: "(insert (P && Q) \<Phi>) |--- P"
    by (rule A.derivables_andp_elim1[OF da])
  have guarded: "(insert (~~ P) \<Phi>) |--- (~~ (P && Q))"
    by (rule N.derivables_contrapositivePP[OF dp])
  show ?thesis by (rule B.deduction_subst1[OF h guarded])
qed

lemma derivables_negp_andp_fold2_:
  assumes h: "\<Phi> |--- (~~ Q)"
  shows "\<Phi> |--- (~~ (P && Q))"
proof -
  interpret A: AndSequentCalculus andp derivable by fact
  interpret N: IntuitionisticNegSequentCalculus negp derivable by fact
  have da: "(insert (P && Q) \<Phi>) |--- (P && Q)"
    by (rule B.derivable_assum) simp
  have dq: "(insert (P && Q) \<Phi>) |--- Q"
    by (rule A.derivables_andp_elim2[OF da])
  have guarded: "(insert (~~ Q) \<Phi>) |--- (~~ (P && Q))"
    by (rule N.derivables_contrapositivePP[OF dq])
  show ?thesis by (rule B.deduction_subst1[OF h guarded])
qed

end

context
  fixes orp
  assumes O: "OrSequentCalculus orp derivable"
begin
notation orp (infixl "||" 60)


lemma derivables_negp_orp_intros__:
  shows "(insert (~~ Q) (insert (~~ P) \<Phi>)) |--- (~~ (P || Q))"
proof -
  interpret O: OrSequentCalculus orp derivable by fact
  interpret N: IntuitionisticNegSequentCalculus negp derivable by fact
  let ?G = "insert (~~ Q) (insert (~~ P) \<Phi>)"
  have left: "(insert P ?G) |--- P" by (rule B.derivable_assum) simp
  have right: "(insert Q ?G) |--- P"
  proof -
    have dq: "(insert Q ?G) |--- Q" by (rule B.derivable_assum) simp
    have dnq: "(insert Q ?G) |--- (~~ Q)" by (rule B.derivable_assum) simp
    show ?thesis by (rule N.derivables_contradiction_elim[OF dq dnq])
  qed
  have dp: "(insert (P || Q) ?G) |--- P"
    by (rule O.derivables_orp_elim[OF left right])
  have result: "(insert (~~ P) ?G) |--- (~~ (P || Q))"
    by (rule N.derivables_contrapositivePP[OF dp])
  show ?thesis using result by (simp add: insert_commute)
qed

lemma derivables_negp_orp_intros_:
  assumes hp: "\<Phi> |--- (~~ P)"
    and hq: "\<Phi> |--- (~~ Q)"
  shows "\<Phi> |--- (~~ (P || Q))"
proof -
  have raw: "(insert (~~ Q) (insert (~~ P) \<Phi>)) |--- (~~ (P || Q))"
    by (rule derivables_negp_orp_intros__)
  have one: "(insert (~~ P) \<Phi>) |--- (~~ (P || Q))"
  proof -
    have hq': "(insert (~~ P) \<Phi>) |--- (~~ Q)"
      by (rule B.deduction_weaken[OF _ hq]) auto
    show ?thesis by (rule B.deduction_subst1[OF hq' raw])
  qed
  show ?thesis by (rule B.deduction_subst1[OF hp one])
qed

end

context
  fixes impp
  assumes M: "MinimumSequentCalculus impp derivable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)


lemma derivables_negp_impp_:
  assumes h: "\<Phi> |--- (~~ P)"
  shows "\<Phi> |--- (P \<longrightarrow>\<^sub>p Q)"
proof -
  interpret M: MinimumSequentCalculus impp derivable by fact
  interpret N: IntuitionisticNegSequentCalculus negp derivable by fact
  have dp: "(insert P \<Phi>) |--- P" by (rule B.derivable_assum) simp
  have dnp: "(insert P \<Phi>) |--- (~~ P)"
    by (rule B.deduction_weaken[OF _ h]) auto
  have dq: "(insert P \<Phi>) |--- Q"
    by (rule N.derivables_contradiction_elim[OF dp dnp])
  show ?thesis by (rule M.derivables_impp_intros[OF dq])
qed

lemma derivables_negp_impp_fold__:
  shows "(insert (~~ Q) (insert P \<Phi>)) |--- (~~ (P \<longrightarrow>\<^sub>p Q))"
proof -
  interpret M: MinimumSequentCalculus impp derivable by fact
  interpret N: IntuitionisticNegSequentCalculus negp derivable by fact
  let ?G = "insert P \<Phi>"
  have di: "(insert (P \<longrightarrow>\<^sub>p Q) ?G) |--- (P \<longrightarrow>\<^sub>p Q)"
    by (rule B.derivable_assum) simp
  have dp: "(insert (P \<longrightarrow>\<^sub>p Q) ?G) |--- P"
    by (rule B.derivable_assum) simp
  have dq: "(insert (P \<longrightarrow>\<^sub>p Q) ?G) |--- Q"
    by (rule M.derivables_modus_ponens[OF dp di])
  show ?thesis by (rule N.derivables_contrapositivePP[OF dq])
qed

lemma derivables_negp_impp_fold_:
  assumes hp: "\<Phi> |--- P"
    and hnq: "\<Phi> |--- (~~ Q)"
  shows "\<Phi> |--- (~~ (P \<longrightarrow>\<^sub>p Q))"
proof -
  have raw: "(insert (~~ Q) (insert P \<Phi>)) |--- (~~ (P \<longrightarrow>\<^sub>p Q))"
    by (rule derivables_negp_impp_fold__)
  have one: "(insert P \<Phi>) |--- (~~ (P \<longrightarrow>\<^sub>p Q))"
  proof -
    have hnq': "(insert P \<Phi>) |--- (~~ Q)"
      by (rule B.deduction_weaken[OF _ hnq]) auto
    show ?thesis by (rule B.deduction_subst1[OF hnq' raw])
  qed
  show ?thesis by (rule B.deduction_subst1[OF hp one])
qed

end

lemma derivable_negp_falsep_r_:
  fixes falsep ("FF")
  assumes M: "MinimumSequentCalculus impp derivable"
    and F: "FalseSequentCalculus falsep derivable"
  shows "\<Phi> |--- (~~ falsep)"
proof -
  have df: "(insert falsep \<Phi>) |--- FF"
    by (rule B.derivable_assum) simp
  show ?thesis by (rule derivables_negp_fold[OF B M F N df])
qed

end

end

locale deduction_derived_neg =
  MinimumLanguage impp + AndLanguage andp + OrLanguage orp + FalseLanguage falsep + NegLanguage negp + Derivable derivable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and falsep :: 'e
    and negp :: "'e \<Rightarrow> 'e"
    and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_negp_andp_fold1:
      "\<And>\<Phi> P Q. (\<Phi> |--- (~~ P)) \<Longrightarrow> (\<Phi> |--- (~~ (P && Q)))"
    and derivables_negp_andp_fold2:
      "\<And>\<Phi> P Q. (\<Phi> |--- (~~ Q)) \<Longrightarrow> (\<Phi> |--- (~~ (P && Q)))"
    and derivables_negp_orp_intros:
      "\<And>\<Phi> P Q. (\<Phi> |--- (~~ P)) \<Longrightarrow> (\<Phi> |--- (~~ Q)) \<Longrightarrow>
        (\<Phi> |--- (~~ (P || Q)))"
    and derivables_negp_impp:
      "\<And>\<Phi> P Q. (\<Phi> |--- (~~ P)) \<Longrightarrow> (\<Phi> |--- (P \<longrightarrow>\<^sub>p Q))"
    and derivables_negp_impp_fold:
      "\<And>\<Phi> P Q. (\<Phi> |--- P) \<Longrightarrow> (\<Phi> |--- (~~ Q)) \<Longrightarrow>
        (\<Phi> |--- (~~ (P \<longrightarrow>\<^sub>p Q)))"
    and derivable_negp_falsep_r: "\<And>\<Phi>. (\<Phi> |--- (~~ FF))"

lemma SequentCalculus2DeductionDerivedNeg:
  fixes andp (infixl "&&" 65)
    and derivable (infix "|---" 40)
    and falsep ("FF")
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and negp ("~~ _" [70] 70)
    and orp (infixl "||" 60)
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
    and A: "AndSequentCalculus andp derivable"
    and O: "OrSequentCalculus orp derivable"
    and F: "FalseSequentCalculus falsep derivable"
    and N: "IntuitionisticNegSequentCalculus negp derivable"
  shows "deduction_derived_neg impp andp orp falsep negp derivable"
proof
  fix \<Phi> P Q
  assume h: "\<Phi> |--- (~~ P)"
  show "\<Phi> |--- (~~ (P && Q))"
    by (rule derivables_negp_andp_fold1_[OF B N A h])
next
  fix \<Phi> P Q
  assume h: "\<Phi> |--- (~~ Q)"
  show "\<Phi> |--- (~~ (P && Q))"
    by (rule derivables_negp_andp_fold2_[OF B N A h])
next
  fix \<Phi> P Q
  assume hp: "\<Phi> |--- (~~ P)" and hq: "\<Phi> |--- (~~ Q)"
  show "\<Phi> |--- (~~ (P || Q))"
    by (rule derivables_negp_orp_intros_[OF B N O hp hq])
next
  fix \<Phi> P Q
  assume h: "\<Phi> |--- (~~ P)"
  show "\<Phi> |--- (P \<longrightarrow>\<^sub>p Q)"
    by (rule derivables_negp_impp_[OF B N M h])
next
  fix \<Phi> P Q
  assume hp: "\<Phi> |--- P" and hq: "\<Phi> |--- (~~ Q)"
  show "\<Phi> |--- (~~ (P \<longrightarrow>\<^sub>p Q))"
    by (rule derivables_negp_impp_fold_[OF B N M hp hq])
next
  fix \<Phi>
  show "\<Phi> |--- (~~ FF)"
    by (rule derivable_negp_falsep_r_[OF B N M F])
qed


end
