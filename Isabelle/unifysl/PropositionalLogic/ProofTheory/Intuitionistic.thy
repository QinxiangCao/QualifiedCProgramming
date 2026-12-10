theory Intuitionistic
  imports
    "../../MinimumLogic/ProofTheory/ExtensionTactic"
    "../../MinimumLogic/ProofTheory/ProofTheoryPatterns"
    "../../MinimumLogic/ProofTheory/TheoryOfJudgement"
    "../PropositionalSyntax"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ProofTheory/Intuitionistic.v
  Rocq SHA-256: A50E36B9D86CF671993C66CF91DA9107749ADDDA9AE30CB53DE0CC2628315A54
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ProofTheory/Intuitionistic.lean
  Lean SHA-256: 2A849941BC3A1DC230AD981754BAD729FDCB3BCC7FBF1187F6B65A0AE15240A7

  The proof-system signatures below follow the Rocq declaration order.
  They remain separate locales: combining them here would add assumptions to
  weaker source interfaces.  Derived rules follow the signatures in source
  order and are proved from explicit locale interpretations.
\<close>

locale AndAxiomatization =
  MinimumLanguage impp + AndLanguage andp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_andp_intros: "\<And>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x && y))))"
    and provable_andp_elim1: "\<And>x y. (\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p x))"
    and provable_andp_elim2: "\<And>x y. (\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p y))"

locale OrAxiomatization =
  MinimumLanguage impp + OrLanguage orp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_orp_intros1: "\<And>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x || y)))"
    and provable_orp_intros2: "\<And>x y. (\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (x || y)))"
    and provable_orp_elim:
      "\<And>x y z. (\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z))))"

locale FalseAxiomatization =
  MinimumLanguage impp + FalseLanguage falsep + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and falsep :: 'e and provable :: "'e \<Rightarrow> bool" +
  assumes provable_falsep_elim: "\<And>x. (\<turnstile>\<^sub>p (FF \<longrightarrow>\<^sub>p x))"

locale IntuitionisticNegAxiomatization =
  MinimumLanguage impp + NegLanguage negp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_contrapositivePP:
      "\<And>x y. (\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (~~ y))))"
    and provable_contradiction_elim1:
      "\<And>x y. (\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)))"
    and provable_double_negp_intros:
      "\<And>x. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ (~~ x))))"

locale IffAxiomatization =
  MinimumLanguage impp + IffLanguage iffp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_iffp_intros:
      "\<And>x y. (\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y))))"
    and provable_iffp_elim1: "\<And>x y. (\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)))"
    and provable_iffp_elim2: "\<And>x y. (\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x)))"

locale TrueAxiomatization =
  TrueLanguage truep + Provable provable
  for truep :: 'e and provable :: "'e \<Rightarrow> bool" +
  assumes provable_truep_intros: "\<turnstile>\<^sub>p TT"

locale IterAndAxiomatization_left =
  AndLanguage andp + IffLanguage iffp + TrueLanguage truep + IterAndLanguage iter_andp + Provable provable
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and truep :: 'e and iter_andp :: "'e list \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool" +
  assumes provable_iter_andp_spec_left:
    "\<And>xs. (\<turnstile>\<^sub>p (iter_andp xs <--> foldl andp truep xs))"

locale AndSequentCalculus =
  AndLanguage andp + Derivable derivable
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_andp_intros:
      "\<And>\<Phi> x y. (\<Phi> |--- x) \<Longrightarrow> (\<Phi> |--- y) \<Longrightarrow> (\<Phi> |--- (x && y))"
    and derivables_andp_elim1: "\<And>\<Phi> x y. (\<Phi> |--- (x && y)) \<Longrightarrow> (\<Phi> |--- x)"
    and derivables_andp_elim2: "\<And>\<Phi> x y. (\<Phi> |--- (x && y)) \<Longrightarrow> (\<Phi> |--- y)"

locale OrSequentCalculus =
  OrLanguage orp + Derivable derivable
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_orp_intros1: "\<And>\<Phi> x y. (\<Phi> |--- x) \<Longrightarrow> (\<Phi> |--- (x || y))"
    and derivables_orp_intros2: "\<And>\<Phi> x y. (\<Phi> |--- y) \<Longrightarrow> (\<Phi> |--- (x || y))"
    and derivables_orp_elim:
      "\<And>\<Phi> x y z. ((insert x \<Phi>) |--- z) \<Longrightarrow> ((insert y \<Phi>) |--- z) \<Longrightarrow>
        ((insert (x || y) \<Phi>) |--- z)"

locale FalseSequentCalculus =
  FalseLanguage falsep + Derivable derivable
  for falsep :: 'e and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_falsep_elim: "\<And>\<Phi> x. (\<Phi> |--- FF) \<Longrightarrow> (\<Phi> |--- x)"

locale IntuitionisticNegSequentCalculus =
  NegLanguage negp + Derivable derivable
  for negp :: "'e \<Rightarrow> 'e" and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_contrapositivePP:
      "\<And>\<Phi> x y. ((insert y \<Phi>) |--- x) \<Longrightarrow> ((insert (~~ x) \<Phi>) |--- (~~ y))"
    and derivables_contradiction_elim:
      "\<And>\<Phi> x y. (\<Phi> |--- x) \<Longrightarrow> (\<Phi> |--- (~~ x)) \<Longrightarrow> (\<Phi> |--- y)"
    and derivables_double_negp_intros:
      "\<And>\<Phi> x. (\<Phi> |--- x) \<Longrightarrow> (\<Phi> |--- (~~ (~~ x)))"

locale IffSequentCalculus =
  IffLanguage iffp + Derivable derivable
  for iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_iffp_intros:
      "\<And>\<Phi> x y. ((insert x \<Phi>) |--- y) \<Longrightarrow> ((insert y \<Phi>) |--- x) \<Longrightarrow>
        (\<Phi> |--- (x <--> y))"
    and derivables_iffp_elim1:
      "\<And>\<Phi> x y. (\<Phi> |--- (x <--> y)) \<Longrightarrow> ((insert x \<Phi>) |--- y)"
    and derivables_iffp_elim2:
      "\<And>\<Phi> x y. (\<Phi> |--- (x <--> y)) \<Longrightarrow> ((insert y \<Phi>) |--- x)"

locale TrueSequentCalculus =
  TrueLanguage truep + Derivable derivable
  for truep :: 'e and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_truep_intros: "\<And>\<Phi>. (\<Phi> |--- TT)"

locale AndDeduction =
  AndLanguage andp + Derivable1 derivable1
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1s_truep_intros:
      "\<And>x y z. (x |-- y) \<Longrightarrow> (x |-- z) \<Longrightarrow> (x |-- (y && z))"
    and derivable1_andp_elim1: "\<And>x y. ((x && y) |-- x)"
    and derivable1_andp_elim2: "\<And>x y. ((x && y) |-- y)"

locale ImpAndAdjointDeduction =
  MinimumLanguage impp + AndLanguage andp + Derivable1 derivable1
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1s_impp_andp_adjoint:
    "\<And>x y z. (x |-- (y \<longrightarrow>\<^sub>p z)) \<longleftrightarrow> ((x && y) |-- z)"

locale OrDeduction =
  OrLanguage orp + Derivable1 derivable1
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_orp_intros1: "\<And>x y. (x |-- (x || y))"
    and derivable1_orp_intros2: "\<And>x y. (y |-- (x || y))"
    and derivable1_orp_elim:
      "\<And>x y z. (x |-- z) \<Longrightarrow> (y |-- z) \<Longrightarrow> ((x || y) |-- z)"

locale FalseDeduction =
  FalseLanguage falsep + Derivable1 derivable1
  for falsep :: 'e and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_falsep_elim: "\<And>x. (FF |-- x)"

locale IntuitionisticNegDeduction =
  NegLanguage negp + Derivable1 derivable1
  for negp :: "'e \<Rightarrow> 'e" and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1s_contrapositivePP:
      "\<And>x y. (y |-- x) \<Longrightarrow> ((~~ x) |-- (~~ y))"
    and derivable1s_contradiction_elim:
      "\<And>x y z. (z |-- x) \<Longrightarrow> (z |-- (~~ x)) \<Longrightarrow> (z |-- y)"
    and derivable1_double_negp_intros: "\<And>x. (x |-- (~~ (~~ x)))"

locale ImpNegDeduction =
  MinimumLanguage impp + NegLanguage negp + Derivable1 derivable1
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_contrapositivePP:
      "\<And>x y. ((y \<longrightarrow>\<^sub>p x) |-- ((~~ x) \<longrightarrow>\<^sub>p (~~ y)))"
    and derivable1_contradiction_elim:
      "\<And>x y. ((~~ x) |-- (x \<longrightarrow>\<^sub>p y))"

locale TrueDeduction =
  TrueLanguage truep + Derivable1 derivable1
  for truep :: 'e and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_truep_intros: "\<And>x. (x |-- TT)"

locale IffDeduction =
  MinimumLanguage impp + IffLanguage iffp + Derivable1 derivable1
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_iffp_intros:
      "\<And>x y. ((x \<longrightarrow>\<^sub>p y) |-- ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y)))"
    and derivable1_iffp_elim1: "\<And>x y. ((x <--> y) |-- (x \<longrightarrow>\<^sub>p y))"
    and derivable1_iffp_elim2: "\<And>x y. ((x <--> y) |-- (y \<longrightarrow>\<^sub>p x))"

locale ImpLogicEquiv =
  MinimumLanguage impp + LogicEquiv logic_equiv
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_impp:
    "\<And>x1 x2 y1 y2. (x1 --||-- x2) \<Longrightarrow> (y1 --||-- y2) \<Longrightarrow>
      ((x1 \<longrightarrow>\<^sub>p y1) --||-- (x2 \<longrightarrow>\<^sub>p y2))"

locale AndLogicEquiv =
  AndLanguage andp + LogicEquiv logic_equiv
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_andp_congr:
      "\<And>x1 x2 y1 y2. (x1 --||-- x2) \<Longrightarrow> (y1 --||-- y2) \<Longrightarrow>
        ((x1 && y1) --||-- (x2 && y2))"
    and logic_equiv_andp_comm: "\<And>x y. ((x && y) --||-- (y && x))"
    and logic_equiv_andp_assoc: "\<And>x y z. (((x && y) && z) --||-- (x && (y && z)))"

locale OrLogicEquiv =
  OrLanguage orp + LogicEquiv logic_equiv
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_orp_congr:
      "\<And>x1 x2 y1 y2. (x1 --||-- x2) \<Longrightarrow> (y1 --||-- y2) \<Longrightarrow>
        ((x1 || y1) --||-- (x2 || y2))"
    and logic_equiv_orp_comm: "\<And>x y. ((x || y) --||-- (y || x))"
    and logic_equiv_orp_assoc: "\<And>x y z. (((x || y) || z) --||-- (x || (y || z)))"

locale DistrLogicEquiv =
  AndLanguage andp + OrLanguage orp + LogicEquiv logic_equiv
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_andp_distr:
      "\<And>x y z. ((x && (y || z)) --||-- ((x && y) || (x && z)))"
    and logic_equiv_orp_distr:
      "\<And>x y z. ((x || (y && z)) --||-- ((x || y) && (x || z)))"

locale DeMorgenLogicEquiv =
  AndLanguage andp + OrLanguage orp + NegLanguage negp + LogicEquiv logic_equiv
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e" and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_DeMorgen:
    "\<And>x y. ((~~ (x || y)) --||-- ((~~ x) && (~~ y)))"

locale FalseAndLogicEquiv =
  AndLanguage andp + FalseLanguage falsep + LogicEquiv logic_equiv
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and falsep :: 'e
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_false_andp: "\<And>x. ((x && FF) --||-- FF)"

locale FalseOrLogicEquiv =
  OrLanguage orp + FalseLanguage falsep + LogicEquiv logic_equiv
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and falsep :: 'e
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_falsep_orp: "\<And>x. ((x || FF) --||-- x)"

locale TrueAndLogicEquiv =
  AndLanguage andp + TrueLanguage truep + LogicEquiv logic_equiv
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and truep :: 'e
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_andp_truep: "\<And>x. ((x && TT) --||-- x)"
    and logic_equiv_truep_andp: "\<And>x. ((TT && x) --||-- x)"

locale TrueOrEquiv =
  OrLanguage orp + TrueLanguage truep + LogicEquiv logic_equiv
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and truep :: 'e
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_truep_orp: "\<And>x. ((x || TT) --||-- TT)"

locale IffLogicEquiv =
  MinimumLanguage impp + AndLanguage andp + IffLanguage iffp + LogicEquiv logic_equiv
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_provable_iffp_intros:
    "\<And>x y. (((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)) --||-- (x <--> y))"

locale NegLogicEquiv =
  NegLanguage negp + LogicEquiv logic_equiv
  for negp :: "'e \<Rightarrow> 'e" and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_negp_intros:
    "\<And>x y. (x --||-- y) \<Longrightarrow> ((~~ x) --||-- (~~ y))"

context
  fixes derivable1 andp
  assumes AD: "AndDeduction andp derivable1"
begin
notation andp (infixl "&&" 65)
notation derivable1 (infix "|--" 40)

interpretation A: AndDeduction andp derivable1 by fact

lemma derivable1_andp_comm:
  shows "(x && y) |-- (y && x)"
proof -
  show ?thesis
    by (rule A.derivable1s_truep_intros[OF A.derivable1_andp_elim2
          A.derivable1_andp_elim1])
qed

end

context
  fixes derivable1 :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool"
  assumes BD: "BasicDeduction derivable1"
begin
notation derivable1 (infix "|--" 40)

interpretation B: BasicDeduction derivable1 by fact

context
  fixes andp :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr"
  assumes AD: "AndDeduction andp derivable1"
begin
notation andp (infixl "&&" 65)

interpretation A: AndDeduction andp derivable1 by fact

lemma derivable1_andp_assoc:
  shows "((x && y) && z) |-- (x && (y && z))"
proof -
  let ?s = "(x && y) && z"
  have sxy: "?s |-- (x && y)" by (rule A.derivable1_andp_elim1)
  have sx: "?s |-- x"
    by (rule B.derivable1_trans[OF sxy A.derivable1_andp_elim1])
  have sy: "?s |-- y"
    by (rule B.derivable1_trans[OF sxy A.derivable1_andp_elim2])
  have sz: "?s |-- z" by (rule A.derivable1_andp_elim2)
  have syz: "?s |-- (y && z)"
    by (rule A.derivable1s_truep_intros[OF sy sz])
  show ?thesis by (rule A.derivable1s_truep_intros[OF sx syz])
qed

lemma derivable1s_andp_mono:
  assumes xx: "x1 |-- x2" and yy: "y1 |-- y2"
  shows "(x1 && y1) |-- (x2 && y2)"
proof -
  have hx: "(x1 && y1) |-- x2"
    by (rule B.derivable1_trans[OF A.derivable1_andp_elim1 xx])
  have hy: "(x1 && y1) |-- y2"
    by (rule B.derivable1_trans[OF A.derivable1_andp_elim2 yy])
  show ?thesis by (rule A.derivable1s_truep_intros[OF hx hy])
qed

end

lemma derivable1_andp_modus_ponens:
  fixes andp (infixl "&&" 65)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
  assumes ADJ: "ImpAndAdjointDeduction impp andp derivable1"
  shows "((x \<longrightarrow>\<^sub>p y) && x) |-- y"
proof -
  interpret J: ImpAndAdjointDeduction impp andp derivable1 by fact
  have "(x \<longrightarrow>\<^sub>p y) |-- (x \<longrightarrow>\<^sub>p y)" by (rule B.derivable1_refl)
  then show ?thesis
    by (rule iffD1[OF J.derivable1s_impp_andp_adjoint])
qed

lemma derivable1_impp_mono:
  fixes andp (infixl "&&" 65)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
  assumes AD: "AndDeduction andp derivable1"
    and ADJ: "ImpAndAdjointDeduction impp andp derivable1"
    and left: "y1 |-- x1" and right: "x2 |-- y2"
  shows "(x1 \<longrightarrow>\<^sub>p x2) |-- (y1 \<longrightarrow>\<^sub>p y2)"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret J: ImpAndAdjointDeduction impp andp derivable1 by fact
  let ?s = "(x1 \<longrightarrow>\<^sub>p x2) && y1"
  have hs: "?s |-- (x1 \<longrightarrow>\<^sub>p x2)" by (rule A.derivable1_andp_elim1)
  have hy1: "?s |-- y1" by (rule A.derivable1_andp_elim2)
  have hx1: "?s |-- x1" by (rule B.derivable1_trans[OF hy1 left])
  have hp: "?s |-- ((x1 \<longrightarrow>\<^sub>p x2) && x1)"
    by (rule A.derivable1s_truep_intros[OF hs hx1])
  have hx2: "?s |-- x2"
    by (rule B.derivable1_trans[OF hp derivable1_andp_modus_ponens[OF ADJ]])
  have hy2: "?s |-- y2" by (rule B.derivable1_trans[OF hx2 right])
  show ?thesis by (rule iffD2[OF J.derivable1s_impp_andp_adjoint, OF hy2])
qed

end

lemma derivable1_impp_refl:
  fixes derivable1 (infix "|--" 40)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
  assumes AD: "AndDeduction andp derivable1"
    and ADJ: "ImpAndAdjointDeduction impp andp derivable1"
  shows "x |-- (y \<longrightarrow>\<^sub>p y)"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret J: ImpAndAdjointDeduction impp andp derivable1 by fact
  show ?thesis
    by (rule iffD2[OF J.derivable1s_impp_andp_adjoint,
          OF A.derivable1_andp_elim2])
qed

lemma derivable1_orp_elim':
  fixes andp (infixl "&&" 65)
    and derivable1 (infix "|--" 40)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and orp (infixl "||" 60)
  assumes BD: "BasicDeduction derivable1"
    and AD: "AndDeduction andp derivable1"
    and ADJ: "ImpAndAdjointDeduction impp andp derivable1"
    and OD: "OrDeduction orp derivable1"
  shows "((x \<longrightarrow>\<^sub>p z) && (y \<longrightarrow>\<^sub>p z)) |-- ((x || y) \<longrightarrow>\<^sub>p z)"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret A: AndDeduction andp derivable1 by fact
  interpret J: ImpAndAdjointDeduction impp andp derivable1 by fact
  interpret O: OrDeduction orp derivable1 by fact
  let ?S = "(x \<longrightarrow>\<^sub>p z) && (y \<longrightarrow>\<^sub>p z)"
  have bx: "x |-- (?S \<longrightarrow>\<^sub>p z)"
  proof -
    have six: "?S |-- (x \<longrightarrow>\<^sub>p z)" by (rule A.derivable1_andp_elim1)
    have sxz: "(?S && x) |-- z"
      using J.derivable1s_impp_andp_adjoint six by blast
    have swap: "(x && ?S) |-- (?S && x)"
      by (rule derivable1_andp_comm[OF AD])
    have "(x && ?S) |-- z" by (rule B.derivable1_trans[OF swap sxz])
    then show ?thesis using J.derivable1s_impp_andp_adjoint by blast
  qed
  have branch_y: "y |-- (?S \<longrightarrow>\<^sub>p z)"
  proof -
    have siy: "?S |-- (y \<longrightarrow>\<^sub>p z)" by (rule A.derivable1_andp_elim2)
    have syz: "(?S && y) |-- z"
      using J.derivable1s_impp_andp_adjoint siy by blast
    have swap: "(y && ?S) |-- (?S && y)"
      by (rule derivable1_andp_comm[OF AD])
    have "(y && ?S) |-- z" by (rule B.derivable1_trans[OF swap syz])
    then show ?thesis using J.derivable1s_impp_andp_adjoint by blast
  qed
  have case_result: "(x || y) |-- (?S \<longrightarrow>\<^sub>p z)"
    by (rule O.derivable1_orp_elim[OF bx branch_y])
  have os: "((x || y) && ?S) |-- z"
    using J.derivable1s_impp_andp_adjoint case_result by blast
  have swap: "(?S && (x || y)) |-- ((x || y) && ?S)"
    by (rule derivable1_andp_comm[OF AD])
  have final: "(?S && (x || y)) |-- z"
    by (rule B.derivable1_trans[OF swap os])
  show ?thesis using J.derivable1s_impp_andp_adjoint final by blast
qed

lemma derivable1_negp_l:
  fixes andp (infixl "&&" 65)
    and derivable1 (infix "|--" 40)
    and falsep ("FF")
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and negp ("~~ _" [70] 70)
  assumes AD: "AndDeduction andp derivable1"
    and ADJ: "ImpAndAdjointDeduction impp andp derivable1"
    and ND: "IntuitionisticNegDeduction negp derivable1"
  shows "(~~ x) |-- (x \<longrightarrow>\<^sub>p FF)"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret J: ImpAndAdjointDeduction impp andp derivable1 by fact
  interpret N: IntuitionisticNegDeduction negp derivable1 by fact
  have d: "((~~ x) && x) |-- FF"
    by (rule N.derivable1s_contradiction_elim[OF
          A.derivable1_andp_elim2 A.derivable1_andp_elim1])
  show ?thesis using J.derivable1s_impp_andp_adjoint d by blast
qed

lemma derivable1_negp_r:
  fixes andp (infixl "&&" 65)
    and derivable1 (infix "|--" 40)
    and falsep ("FF")
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and negp ("~~ _" [70] 70)
  assumes B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and J: "ImpAndAdjointDeduction impp andp derivable1"
    and F: "FalseDeduction falsep derivable1"
    and N: "IntuitionisticNegDeduction negp derivable1"
    and I: "ImpNegDeduction impp negp derivable1"
  shows "(x \<longrightarrow>\<^sub>p FF) |-- (~~ x)"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret A: AndDeduction andp derivable1 by fact
  interpret F: FalseDeduction falsep derivable1 by fact
  interpret N: IntuitionisticNegDeduction negp derivable1 by fact
  interpret I: ImpNegDeduction impp negp derivable1 by fact
  let ?s = "x \<longrightarrow>\<^sub>p FF"
  let ?t = "FF \<longrightarrow>\<^sub>p FF"
  have guarded: "?s |-- ((~~ FF) \<longrightarrow>\<^sub>p (~~ x))"
    by (rule I.derivable1_contrapositivePP)
  have st: "?s |-- ?t" by (rule derivable1_impp_refl[OF A J])
  have stt: "?s |-- (~~ (~~ ?t))"
    by (rule B.derivable1_trans[OF st N.derivable1_double_negp_intros])
  have fnt: "FF |-- (~~ ?t)" by (rule F.derivable1_falsep_elim)
  have nnf: "(~~ (~~ ?t)) |-- (~~ FF)"
    by (rule N.derivable1s_contrapositivePP[OF fnt])
  have snf: "?s |-- (~~ FF)"
    by (rule B.derivable1_trans[OF stt nnf])
  have pair: "?s |-- (((~~ FF) \<longrightarrow>\<^sub>p (~~ x)) && (~~ FF))"
    by (rule A.derivable1s_truep_intros[OF guarded snf])
  have mp: "(((~~ FF) \<longrightarrow>\<^sub>p (~~ x)) && (~~ FF)) |-- (~~ x)"
    by (rule derivable1_andp_modus_ponens[OF B J])
  show ?thesis by (rule B.derivable1_trans[OF pair mp])
qed

context
  fixes derivable1 impp provable andp
  assumes PD: "ProvableFromDerivable1 impp provable derivable1"
    and B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and J: "ImpAndAdjointDeduction impp andp derivable1"
begin
notation andp (infixl "&&" 65)
notation derivable1 (infix "|--" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation P: ProvableFromDerivable1 impp provable derivable1 by fact
interpretation B: BasicDeduction derivable1 by fact
interpretation A: AndDeduction andp derivable1 by fact
interpretation J: ImpAndAdjointDeduction impp andp derivable1 by fact

lemma Deduction2Axiomatization_GammaD1P:
  "Derivable1FromProvable impp provable derivable1"
proof -
  show ?thesis
  proof
    fix x y
    show "(x |-- y) \<longleftrightarrow> (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
    proof
      assume dxy: "x |-- y"
      let ?p = "x \<longrightarrow>\<^sub>p y"
      have source_x: "((?p \<longrightarrow>\<^sub>p ?p) && x) |-- x"
        by (rule A.derivable1_andp_elim2)
      have source_y: "((?p \<longrightarrow>\<^sub>p ?p) && x) |-- y"
        by (rule B.derivable1_trans[OF source_x dxy])
      have dp: "(?p \<longrightarrow>\<^sub>p ?p) |-- ?p"
        using J.derivable1s_impp_andp_adjoint source_y by blast
      show "\<turnstile>\<^sub>p ?p" using dp P.provable_derivable1 by blast
    next
      assume pp: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
      let ?p = "x \<longrightarrow>\<^sub>p y"
      have dp: "(?p \<longrightarrow>\<^sub>p ?p) |-- ?p"
        using pp P.provable_derivable1 by blast
      have source_y: "((?p \<longrightarrow>\<^sub>p ?p) && x) |-- y"
        using J.derivable1s_impp_andp_adjoint dp by blast
      have to_self: "x |-- (?p \<longrightarrow>\<^sub>p ?p)"
        by (rule derivable1_impp_refl[OF A J])
      have to_pair: "x |-- ((?p \<longrightarrow>\<^sub>p ?p) && x)"
        by (rule A.derivable1s_truep_intros[OF to_self B.derivable1_refl])
      show "x |-- y" by (rule B.derivable1_trans[OF to_pair source_y])
    qed
  qed
qed

lemma Deduction2Axiomatization_minAX:
  "MinimumAxiomatization impp provable"
proof -
  have DP: "Derivable1FromProvable impp provable derivable1"
    by (rule Deduction2Axiomatization_GammaD1P)
  interpret DP: Derivable1FromProvable impp provable derivable1 by fact
  show ?thesis
  proof
    fix x y
    assume pxy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and px: "\<turnstile>\<^sub>p x"
    have dxy: "x |-- y" using pxy DP.derivable1_provable by blast
    have raw_x: "(x \<longrightarrow>\<^sub>p x) |-- x"
      using px P.provable_derivable1 by blast
    have source_refl: "(y \<longrightarrow>\<^sub>p y) |-- (x \<longrightarrow>\<^sub>p x)"
      by (rule derivable1_impp_refl[OF A J])
    have source_x: "(y \<longrightarrow>\<^sub>p y) |-- x"
      by (rule B.derivable1_trans[OF source_refl raw_x])
    have source_y: "(y \<longrightarrow>\<^sub>p y) |-- y"
      by (rule B.derivable1_trans[OF source_x dxy])
    show "\<turnstile>\<^sub>p y" using source_y P.provable_derivable1 by blast
  next
    fix x y
    have d: "x |-- (y \<longrightarrow>\<^sub>p x)"
      using J.derivable1s_impp_andp_adjoint A.derivable1_andp_elim1 by blast
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
      using d DP.derivable1_provable by blast
  next
    fix x y z
    let ?s = "x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)"
    let ?u = "x \<longrightarrow>\<^sub>p y"
    let ?c = "?s && ?u"
    let ?d = "?c && x"
    have ds: "?d |-- ?s"
      by (rule B.derivable1_trans[OF A.derivable1_andp_elim1 A.derivable1_andp_elim1])
    have du: "?d |-- ?u"
      by (rule B.derivable1_trans[OF A.derivable1_andp_elim1 A.derivable1_andp_elim2])
    have dx: "?d |-- x" by (rule A.derivable1_andp_elim2)
    have p1: "?d |-- (?s && x)"
      by (rule A.derivable1s_truep_intros[OF ds dx])
    have syz: "(?s && x) |-- (y \<longrightarrow>\<^sub>p z)"
      by (rule derivable1_andp_modus_ponens[OF B J])
    have dyz: "?d |-- (y \<longrightarrow>\<^sub>p z)"
      by (rule B.derivable1_trans[OF p1 syz])
    have p2: "?d |-- (?u && x)"
      by (rule A.derivable1s_truep_intros[OF du dx])
    have suy: "(?u && x) |-- y"
      by (rule derivable1_andp_modus_ponens[OF B J])
    have dy: "?d |-- y" by (rule B.derivable1_trans[OF p2 suy])
    have p3: "?d |-- ((y \<longrightarrow>\<^sub>p z) && y)"
      by (rule A.derivable1s_truep_intros[OF dyz dy])
    have syz2: "((y \<longrightarrow>\<^sub>p z) && y) |-- z"
      by (rule derivable1_andp_modus_ponens[OF B J])
    have dz: "?d |-- z" by (rule B.derivable1_trans[OF p3 syz2])
    have one: "?c |-- (x \<longrightarrow>\<^sub>p z)"
      using J.derivable1s_impp_andp_adjoint dz by blast
    have two: "?s |-- (?u \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
      using J.derivable1s_impp_andp_adjoint one by blast
    show "\<turnstile>\<^sub>p (?s \<longrightarrow>\<^sub>p (?u \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
      using two DP.derivable1_provable by blast
  qed
qed

end

context
  fixes derivable1 impp provable
  assumes DP: "Derivable1FromProvable impp provable derivable1"
begin
notation derivable1 (infix "|--" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation DP: Derivable1FromProvable impp provable derivable1 by fact

context
  fixes andp
  assumes BD: "BasicDeduction derivable1"
    and AD: "AndDeduction andp derivable1"
    and ADJ: "ImpAndAdjointDeduction impp andp derivable1"
begin
notation andp (infixl "&&" 65)

interpretation BD: BasicDeduction derivable1 by fact
interpretation AD: AndDeduction andp derivable1 by fact
interpretation J: ImpAndAdjointDeduction impp andp derivable1 by fact

lemma Deduction2Axiomatization_andpAX:
  shows "AndAxiomatization impp andp provable"
proof -
  show ?thesis
  proof
    fix x y
    have d: "x |-- (y \<longrightarrow>\<^sub>p (x && y))"
      using J.derivable1s_impp_andp_adjoint BD.derivable1_refl by blast
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x && y)))"
      using d DP.derivable1_provable by blast
    show "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p x)"
      using AD.derivable1_andp_elim1 DP.derivable1_provable by blast
    show "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p y)"
      using AD.derivable1_andp_elim2 DP.derivable1_provable by blast
  qed
qed

lemma Deduction2Axiomatization_orpAX:
  fixes orp (infixl "||" 60)
  assumes OD: "OrDeduction orp derivable1"
  shows "OrAxiomatization impp orp provable"
proof -
  interpret O: OrDeduction orp derivable1 by fact
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x || y))"
      using O.derivable1_orp_intros1 DP.derivable1_provable by blast
    show "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (x || y))"
      using O.derivable1_orp_intros2 DP.derivable1_provable by blast
    fix z
    have d0: "((x \<longrightarrow>\<^sub>p z) && (y \<longrightarrow>\<^sub>p z)) |-- ((x || y) \<longrightarrow>\<^sub>p z)"
      by (rule derivable1_orp_elim'[OF BD AD ADJ OD])
    have d: "(x \<longrightarrow>\<^sub>p z) |-- ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z))"
      using J.derivable1s_impp_andp_adjoint d0 by blast
    show "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z)))"
      using d DP.derivable1_provable by blast
  qed
qed

end

lemma Deduction2Axiomatization_falsepAX:
  fixes falsep ("FF")
  assumes FD: "FalseDeduction falsep derivable1"
  shows "FalseAxiomatization impp falsep provable"
proof -
  interpret F: FalseDeduction falsep derivable1 by fact
  show ?thesis
  proof
    fix x
    show "\<turnstile>\<^sub>p (FF \<longrightarrow>\<^sub>p x)"
      using F.derivable1_falsep_elim DP.derivable1_provable by blast
  qed
qed

end

lemma Deduction2Axiomatization_truepAX:
  fixes impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
    and truep ("TT")
  assumes PD: "ProvableFromDerivable1 impp provable derivable1"
    and TD: "TrueDeduction truep derivable1"
  shows "TrueAxiomatization truep provable"
proof -
  interpret PD: ProvableFromDerivable1 impp provable derivable1 by fact
  interpret TD: TrueDeduction truep derivable1 by fact
  show ?thesis
  proof
    show "\<turnstile>\<^sub>p TT"
      using TD.derivable1_truep_intros[of "TT \<longrightarrow>\<^sub>p TT"]
        PD.provable_derivable1 by blast
  qed
qed

context
  fixes derivable1 impp provable
  assumes DP: "Derivable1FromProvable impp provable derivable1"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation DP: Derivable1FromProvable impp provable derivable1 by fact

lemma Deduction2Axiomatization_inegpAX:
  fixes negp ("~~ _" [70] 70)
  assumes ND: "IntuitionisticNegDeduction negp derivable1"
    and ID: "ImpNegDeduction impp negp derivable1"
  shows "IntuitionisticNegAxiomatization impp negp provable"
proof -
  interpret N: IntuitionisticNegDeduction negp derivable1 by fact
  interpret I: ImpNegDeduction impp negp derivable1 by fact
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (~~ y)))"
      using I.derivable1_contrapositivePP DP.derivable1_provable by blast
    show "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      using I.derivable1_contradiction_elim DP.derivable1_provable by blast
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ (~~ x)))"
      using N.derivable1_double_negp_intros DP.derivable1_provable by blast
  qed
qed

lemma Deduction2Axiomatization_iffpAX:
  fixes iffp (infix "<-->" 50)
  assumes ID: "IffDeduction impp iffp derivable1"
  shows "IffAxiomatization impp iffp provable"
proof -
  interpret I: IffDeduction impp iffp derivable1 by fact
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y)))"
      using I.derivable1_iffp_intros DP.derivable1_provable by blast
    show "\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      using I.derivable1_iffp_elim1 DP.derivable1_provable by blast
    show "\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
      using I.derivable1_iffp_elim2 DP.derivable1_provable by blast
  qed
qed

register_conversion reg_Deduction2Axiomatization_GammaD1P D12P_reg_token 0 ND Deduction2Axiomatization_GammaD1P

register_conversion reg_Deduction2Axiomatization_minAX D12P_reg_token 1 minAX Deduction2Axiomatization_minAX

register_conversion reg_Deduction2Axiomatization_andpAX D12P_reg_token 2 anpAX Deduction2Axiomatization_andpAX

register_conversion reg_Deduction2Axiomatization_orpAX D12P_reg_token 3 orpAX Deduction2Axiomatization_orpAX

register_conversion reg_Deduction2Axiomatization_falsepAX D12P_reg_token 4 falsepAX Deduction2Axiomatization_falsepAX

register_conversion reg_Deduction2Axiomatization_truepAX D12P_reg_token 5 truepAX Deduction2Axiomatization_truepAX

register_conversion reg_Deduction2Axiomatization_inegpAX D12P_reg_token 6 inegpAX Deduction2Axiomatization_inegpAX

register_conversion reg_Deduction2Axiomatization_iffpAX D12P_reg_token 7 iffpAX Deduction2Axiomatization_iffpAX

end

context
  fixes derivable impp
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
begin
notation derivable (infix "|---" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)

interpretation B: BasicSequentCalculus derivable by fact
interpretation M: MinimumSequentCalculus impp derivable by fact

context
  fixes andp
  assumes A: "AndSequentCalculus andp derivable"
begin
notation andp (infixl "&&" 65)

interpretation A: AndSequentCalculus andp derivable by fact

lemma derivable_andp_intros:
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x && y)))"
proof -
  let ?C = "insert y (insert x \<Phi>)"
  have dx: "?C |--- x" by (rule B.derivable_assum) simp
  have dy: "?C |--- y" by (rule B.derivable_assum) simp
  have dxy: "?C |--- (x && y)"
    by (rule A.derivables_andp_intros[OF dx dy])
  have one: "(insert x \<Phi>) |--- (y \<longrightarrow>\<^sub>p (x && y))"
    using M.derivables_impp_intros[OF dxy] by simp
  show ?thesis by (rule M.derivables_impp_intros[OF one])
qed

lemma derivable_andp_elim1:
  shows "\<Phi> |--- ((x && y) \<longrightarrow>\<^sub>p x)"
proof -
  have dxy: "(insert (x && y) \<Phi>) |--- (x && y)"
    by (rule B.derivable_assum) simp
  show ?thesis by (rule M.derivables_impp_intros[OF A.derivables_andp_elim1[OF dxy]])
qed

lemma derivable_andp_elim2:
  shows "\<Phi> |--- ((x && y) \<longrightarrow>\<^sub>p y)"
proof -
  have dxy: "(insert (x && y) \<Phi>) |--- (x && y)"
    by (rule B.derivable_assum) simp
  show ?thesis by (rule M.derivables_impp_intros[OF A.derivables_andp_elim2[OF dxy]])
qed

end

context
  fixes orp
  assumes O: "OrSequentCalculus orp derivable"
begin
notation orp (infixl "||" 60)

interpretation O: OrSequentCalculus orp derivable by fact

lemma derivable_orp_intros1:
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p (x || y))"
proof -
  have dx: "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
  show ?thesis by (rule M.derivables_impp_intros[OF O.derivables_orp_intros1[OF dx]])
qed

lemma derivable_orp_intros2:
  shows "\<Phi> |--- (y \<longrightarrow>\<^sub>p (x || y))"
proof -
  have dy: "(insert y \<Phi>) |--- y" by (rule B.derivable_assum) simp
  show ?thesis by (rule M.derivables_impp_intros[OF O.derivables_orp_intros2[OF dy]])
qed

lemma derivable_orp_elim:
  shows "\<Phi> |--- ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z)))"
proof -
  let ?C = "insert (y \<longrightarrow>\<^sub>p z) (insert (x \<longrightarrow>\<^sub>p z) \<Phi>)"
  have bx: "(insert x ?C) |--- z"
  proof -
    have dx: "(insert x ?C) |--- x" by (rule B.derivable_assum) simp
    have di: "(insert x ?C) |--- (x \<longrightarrow>\<^sub>p z)" by (rule B.derivable_assum) simp
    show ?thesis by (rule M.derivables_modus_ponens[OF dx di])
  qed
  have branch_y: "(insert y ?C) |--- z"
  proof -
    have dy: "(insert y ?C) |--- y" by (rule B.derivable_assum) simp
    have di: "(insert y ?C) |--- (y \<longrightarrow>\<^sub>p z)" by (rule B.derivable_assum) simp
    show ?thesis by (rule M.derivables_modus_ponens[OF dy di])
  qed
  have cases: "(insert (x || y) ?C) |--- z"
    by (rule O.derivables_orp_elim[OF bx branch_y])
  have i1: "?C |--- ((x || y) \<longrightarrow>\<^sub>p z)"
    by (rule M.derivables_impp_intros[OF cases])
  have i2: "(insert (x \<longrightarrow>\<^sub>p z) \<Phi>) |--- ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z))"
    using M.derivables_impp_intros[OF i1] by simp
  show ?thesis by (rule M.derivables_impp_intros[OF i2])
qed

end

lemma derivable_falsep_elim:
  fixes falsep ("FF")
  assumes F: "FalseSequentCalculus falsep derivable"
  shows "\<Phi> |--- (FF \<longrightarrow>\<^sub>p x)"
proof -
  interpret F: FalseSequentCalculus falsep derivable by fact
  have df: "(insert falsep \<Phi>) |--- FF" by (rule B.derivable_assum) simp
  show ?thesis by (rule M.derivables_impp_intros[OF F.derivables_falsep_elim[OF df]])
qed

context
  fixes negp
  assumes N: "IntuitionisticNegSequentCalculus negp derivable"
begin
notation negp ("~~ _" [70] 70)

interpretation N: IntuitionisticNegSequentCalculus negp derivable by fact

lemma derivable_contrapositive:
  shows "\<Phi> |--- ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (~~ y)))"
proof -
  let ?C = "insert (y \<longrightarrow>\<^sub>p x) \<Phi>"
  have dy: "(insert y ?C) |--- y" by (rule B.derivable_assum) simp
  have di: "(insert y ?C) |--- (y \<longrightarrow>\<^sub>p x)" by (rule B.derivable_assum) simp
  have dx: "(insert y ?C) |--- x" by (rule M.derivables_modus_ponens[OF dy di])
  have dn: "(insert (~~ x) (insert (y \<longrightarrow>\<^sub>p x) \<Phi>)) |--- (~~ y)"
    by (rule N.derivables_contrapositivePP[OF dx])
  have i1: "(insert (y \<longrightarrow>\<^sub>p x) \<Phi>) |--- ((~~ x) \<longrightarrow>\<^sub>p (~~ y))"
    by (rule M.derivables_impp_intros[OF dn])
  show ?thesis by (rule M.derivables_impp_intros[OF i1])
qed

lemma derivable_contradiction_elim1:
  shows "\<Phi> |--- ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
proof -
  let ?C = "insert x (insert (~~ x) \<Phi>)"
  have dx: "?C |--- x" by (rule B.derivable_assum) simp
  have dn: "?C |--- (~~ x)" by (rule B.derivable_assum) simp
  have dy: "?C |--- y" by (rule N.derivables_contradiction_elim[OF dx dn])
  have i1: "(insert (~~ x) \<Phi>) |--- (x \<longrightarrow>\<^sub>p y)"
    by (rule M.derivables_impp_intros[OF dy])
  show ?thesis by (rule M.derivables_impp_intros[OF i1])
qed

lemma derivable_double_negp_intros:
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p (~~ (~~ x)))"
proof -
  have dx: "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
  show ?thesis by (rule M.derivables_impp_intros[OF N.derivables_double_negp_intros[OF dx]])
qed

end

context
  fixes iffp
  assumes I: "IffSequentCalculus iffp derivable"
begin
notation iffp (infix "<-->" 50)

interpretation I: IffSequentCalculus iffp derivable by fact

lemma derivable_iffp_intros:
  shows "\<Phi> |--- ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y)))"
proof -
  let ?C = "insert (y \<longrightarrow>\<^sub>p x) (insert (x \<longrightarrow>\<^sub>p y) \<Phi>)"
  have xy: "(insert x ?C) |--- y"
  proof -
    have dx: "(insert x ?C) |--- x" by (rule B.derivable_assum) simp
    have di: "(insert x ?C) |--- (x \<longrightarrow>\<^sub>p y)" by (rule B.derivable_assum) simp
    show ?thesis by (rule M.derivables_modus_ponens[OF dx di])
  qed
  have yx: "(insert y ?C) |--- x"
  proof -
    have dy: "(insert y ?C) |--- y" by (rule B.derivable_assum) simp
    have di: "(insert y ?C) |--- (y \<longrightarrow>\<^sub>p x)" by (rule B.derivable_assum) simp
    show ?thesis by (rule M.derivables_modus_ponens[OF dy di])
  qed
  have di: "?C |--- (x <--> y)" by (rule I.derivables_iffp_intros[OF xy yx])
  have i1: "(insert (x \<longrightarrow>\<^sub>p y) \<Phi>) |--- ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y))"
    using M.derivables_impp_intros[OF di] by simp
  show ?thesis by (rule M.derivables_impp_intros[OF i1])
qed

lemma derivable_iffp_elim1:
  shows "\<Phi> |--- ((x <--> y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
proof -
  have de: "(insert (x <--> y) \<Phi>) |--- (x <--> y)"
    by (rule B.derivable_assum) simp
  have dxy: "(insert x (insert (x <--> y) \<Phi>)) |--- y"
    using I.derivables_iffp_elim1[OF de] by simp
  have imp: "(insert (x <--> y) \<Phi>) |--- (x \<longrightarrow>\<^sub>p y)"
    by (rule M.derivables_impp_intros[OF dxy])
  show ?thesis by (rule M.derivables_impp_intros[OF imp])
qed

lemma derivable_iffp_elim2:
  shows "\<Phi> |--- ((x <--> y) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
proof -
  have de: "(insert (x <--> y) \<Phi>) |--- (x <--> y)"
    by (rule B.derivable_assum) simp
  have dyx: "(insert y (insert (x <--> y) \<Phi>)) |--- x"
    using I.derivables_iffp_elim2[OF de] by simp
  have imp: "(insert (x <--> y) \<Phi>) |--- (y \<longrightarrow>\<^sub>p x)"
    by (rule M.derivables_impp_intros[OF dyx])
  show ?thesis by (rule M.derivables_impp_intros[OF imp])
qed

end


end

lemma derivable_truep_intros:
  fixes derivable (infix "|---" 40)
    and truep ("TT")
  assumes T: "TrueSequentCalculus truep derivable"
  shows "\<Phi> |--- TT"
proof -
  interpret T: TrueSequentCalculus truep derivable by fact
  show ?thesis by (rule T.derivables_truep_intros)
qed

context
  fixes derivable
  assumes B: "BasicSequentCalculus derivable"
begin
notation derivable (infix "|---" 40)

interpretation B: BasicSequentCalculus derivable by fact

lemma derivables_negp_unfold:
  fixes falsep ("FF")
    and negp ("~~ _" [70] 70)
  assumes N: "IntuitionisticNegSequentCalculus negp derivable"
    and hn: "\<Phi> |--- (~~ x)"
  shows "(insert x \<Phi>) |--- FF"
proof -
  interpret N: IntuitionisticNegSequentCalculus negp derivable by fact
  have dx: "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
  have dn: "(insert x \<Phi>) |--- (~~ x)"
    by (rule B.deduction_weaken[OF _ hn]) auto
  show ?thesis by (rule N.derivables_contradiction_elim[OF dx dn])
qed

context
  fixes impp falsep negp
  assumes M: "MinimumSequentCalculus impp derivable"
    and F: "FalseSequentCalculus falsep derivable"
    and N: "IntuitionisticNegSequentCalculus negp derivable"
begin
notation falsep ("FF")

notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation negp ("~~ _" [70] 70)

interpretation F: FalseSequentCalculus falsep derivable by fact
interpretation N: IntuitionisticNegSequentCalculus negp derivable by fact

lemma derivables_negp_fold:
  assumes hf: "(insert x \<Phi>) |--- (FF)"
  shows "\<Phi> |--- (~~ x)"
proof -
  have step_x: "(insert (~~ falsep) \<Phi>) |--- (~~ x)"
    by (rule N.derivables_contrapositivePP[OF hf])
  let ?t = "(FF) \<longrightarrow>\<^sub>p falsep"
  have dt: "\<Phi> |--- ?t" by (rule derivable_impp_refl[OF B M])
  have ddnt: "\<Phi> |--- (~~ (~~ ?t))"
    by (rule N.derivables_double_negp_intros[OF dt])
  have false_case: "(insert falsep \<Phi>) |--- (~~ ?t)"
  proof -
    have df: "(insert falsep \<Phi>) |--- (FF)"
      by (rule B.derivable_assum) simp
    show ?thesis by (rule F.derivables_falsep_elim[OF df])
  qed
  have guarded: "(insert (~~ (~~ ?t)) \<Phi>) |--- (~~ falsep)"
    by (rule N.derivables_contrapositivePP[OF false_case])
  have dnfalse: "\<Phi> |--- (~~ falsep)"
    by (rule B.deduction_subst1[OF ddnt guarded])
  show ?thesis by (rule B.deduction_subst1[OF dnfalse step_x])
qed

lemma derivables_negp_fold_unfold:
  shows "(\<Phi> |--- (~~ x)) \<longleftrightarrow> ((insert x \<Phi>) |--- (FF))"
proof
  assume "\<Phi> |--- (~~ x)"
  then show "(insert x \<Phi>) |--- (FF)"
    by (rule derivables_negp_unfold[OF N])
next
  assume "(insert x \<Phi>) |--- (FF)"
  then show "\<Phi> |--- (~~ x)"
    by (rule derivables_negp_fold)
qed

end

lemma derivables_orp_elim':
  fixes impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and orp (infixl "||" 60)
  assumes M: "MinimumSequentCalculus impp derivable"
    and O: "OrSequentCalculus orp derivable"
    and hx: "\<Phi> |--- (x \<longrightarrow>\<^sub>p z)"
    and hy: "\<Phi> |--- (y \<longrightarrow>\<^sub>p z)"
  shows "\<Phi> |--- ((x || y) \<longrightarrow>\<^sub>p z)"
proof -
  interpret M: MinimumSequentCalculus impp derivable by fact
  interpret O: OrSequentCalculus orp derivable by fact
  have bx: "(insert x \<Phi>) |--- z"
    using derivables_impp_theorem[OF B M, of x \<Phi> z] hx by blast
  have branch_y: "(insert y \<Phi>) |--- z"
    using derivables_impp_theorem[OF B M, of y \<Phi> z] hy by blast
  have d: "(insert (x || y) \<Phi>) |--- z"
    by (rule O.derivables_orp_elim[OF bx branch_y])
  show ?thesis by (rule M.derivables_impp_intros[OF d])
qed

lemma derivable_contradiction_elim2:
  fixes impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and negp ("~~ _" [70] 70)
  assumes M: "MinimumSequentCalculus impp derivable"
    and N: "IntuitionisticNegSequentCalculus negp derivable"
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p y))"
proof -
  interpret M: MinimumSequentCalculus impp derivable by fact
  interpret N: IntuitionisticNegSequentCalculus negp derivable by fact
  let ?C = "insert (~~ x) (insert x \<Phi>)"
  have dx: "?C |--- x" by (rule B.derivable_assum) simp
  have dn: "?C |--- (~~ x)" by (rule B.derivable_assum) simp
  have dy: "?C |--- y" by (rule N.derivables_contradiction_elim[OF dx dn])
  have i1: "(insert x \<Phi>) |--- ((~~ x) \<longrightarrow>\<^sub>p y)"
    by (rule M.derivables_impp_intros[OF dy])
  show ?thesis by (rule M.derivables_impp_intros[OF i1])
qed

lemma derivable_iffp_refl:
  fixes iffp (infix "<-->" 50)
  assumes I: "IffSequentCalculus iffp derivable"
  shows "\<Phi> |--- (x <--> x)"
proof -
  interpret I: IffSequentCalculus iffp derivable by fact
  have dx: "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
  show ?thesis by (rule I.derivables_iffp_intros[OF dx dx])
qed

end

context
  fixes derivable provable
  assumes PD: "ProvableFromDerivable provable derivable"
begin
notation derivable (infix "|---" 40)

interpretation PD: ProvableFromDerivable provable derivable by fact

context
  fixes impp
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
begin

lemma SequentCalculus2Axiomatization_andpAX:
  assumes A: "AndSequentCalculus andp derivable"
  shows "AndAxiomatization impp andp provable"
proof -
  show ?thesis
    by unfold_locales
      (simp_all add: PD.provable_derivable[unfolded empty_context_def]
        derivable_andp_intros[OF B M A]
        derivable_andp_elim1[OF B M A]
        derivable_andp_elim2[OF B M A])
qed

lemma SequentCalculus2Axiomatization_orpAX:
  assumes O: "OrSequentCalculus orp derivable"
  shows "OrAxiomatization impp orp provable"
proof -
  show ?thesis
    by unfold_locales
      (simp_all add: PD.provable_derivable[unfolded empty_context_def]
        derivable_orp_intros1[OF B M O]
        derivable_orp_intros2[OF B M O]
        derivable_orp_elim[OF B M O])
qed

lemma SequentCalculus2Axiomatization_falsepAX:
  assumes F: "FalseSequentCalculus falsep derivable"
  shows "FalseAxiomatization impp falsep provable"
proof -
  show ?thesis
    by unfold_locales
      (simp add: PD.provable_derivable[unfolded empty_context_def] derivable_falsep_elim[OF B M F])
qed

lemma SequentCalculus2Axiomatization_inegpAX:
  assumes N: "IntuitionisticNegSequentCalculus negp derivable"
  shows "IntuitionisticNegAxiomatization impp negp provable"
proof -
  show ?thesis
    by unfold_locales
      (simp_all add: PD.provable_derivable[unfolded empty_context_def]
        derivable_contrapositive[OF B M N]
        derivable_contradiction_elim1[OF B M N]
        derivable_double_negp_intros[OF B M N])
qed

lemma SequentCalculus2Axiomatization_iffpAX:
  assumes I: "IffSequentCalculus iffp derivable"
  shows "IffAxiomatization impp iffp provable"
proof -
  show ?thesis
    by unfold_locales
      (simp_all add: PD.provable_derivable[unfolded empty_context_def]
        derivable_iffp_intros[OF B M I]
        derivable_iffp_elim1[OF B M I]
        derivable_iffp_elim2[OF B M I])
qed

end

lemma SequentCalculus2Axiomatization_truepAX:
  assumes T: "TrueSequentCalculus truep derivable"
  shows "TrueAxiomatization truep provable"
proof -
  show ?thesis
    by unfold_locales
      (simp add: PD.provable_derivable[unfolded empty_context_def] derivable_truep_intros[OF T])
qed

register_conversion reg_SequentCalculus2Axiomatization_andpAX D2P_reg_token 2 andpAX SequentCalculus2Axiomatization_andpAX

register_conversion reg_SequentCalculus2Axiomatization_orpAX D2P_reg_token 3 orpAX SequentCalculus2Axiomatization_orpAX

register_conversion reg_SequentCalculus2Axiomatization_falsepAX D2P_reg_token 4 falsepAX SequentCalculus2Axiomatization_falsepAX

register_conversion reg_SequentCalculus2Axiomatization_inegpAX D2P_reg_token 5 inegpAX SequentCalculus2Axiomatization_inegpAX

register_conversion reg_SequentCalculus2Axiomatization_iffpAX D2P_reg_token 6 iffpAX SequentCalculus2Axiomatization_iffpAX

register_conversion reg_SequentCalculus2Axiomatization_truepAX D2P_reg_token 7 truepAX SequentCalculus2Axiomatization_truepAX

context
  fixes impp
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)

interpretation M: MinimumSequentCalculus impp derivable by fact

lemma Axiomatization2SequentCalculus_andpSC:
  fixes andp (infixl "&&" 65)
  assumes AA: "AndAxiomatization impp andp provable"
  shows "AndSequentCalculus andp derivable"
proof -
  interpret AA: AndAxiomatization impp andp provable by fact
  show ?thesis
  proof
    fix \<Phi> x y
    assume dx: "\<Phi> |--- x" and dy: "\<Phi> |--- y"
    have intro: "\<Phi> |--- (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x && y)))"
      by (rule derivables_weaken0[OF B PD AA.provable_andp_intros])
    have step: "\<Phi> |--- (y \<longrightarrow>\<^sub>p (x && y))"
      by (rule M.derivables_modus_ponens[OF dx intro])
    show "\<Phi> |--- (x && y)" by (rule M.derivables_modus_ponens[OF dy step])
  next
    fix \<Phi> x y
    assume d: "\<Phi> |--- (x && y)"
    have elim: "\<Phi> |--- ((x && y) \<longrightarrow>\<^sub>p x)"
      by (rule derivables_weaken0[OF B PD AA.provable_andp_elim1])
    show "\<Phi> |--- x" by (rule M.derivables_modus_ponens[OF d elim])
  next
    fix \<Phi> x y
    assume d: "\<Phi> |--- (x && y)"
    have elim: "\<Phi> |--- ((x && y) \<longrightarrow>\<^sub>p y)"
      by (rule derivables_weaken0[OF B PD AA.provable_andp_elim2])
    show "\<Phi> |--- y" by (rule M.derivables_modus_ponens[OF d elim])
  qed
qed

lemma Axiomatization2SequentCalculus_orpSC:
  fixes orp (infixl "||" 60)
  assumes OA: "OrAxiomatization impp orp provable"
  shows "OrSequentCalculus orp derivable"
proof -
  interpret OA: OrAxiomatization impp orp provable by fact
  show ?thesis
  proof
    fix \<Phi> x y
    assume dx: "\<Phi> |--- x"
    have intro: "\<Phi> |--- (x \<longrightarrow>\<^sub>p (x || y))"
      by (rule derivables_weaken0[OF B PD OA.provable_orp_intros1])
    show "\<Phi> |--- (x || y)" by (rule M.derivables_modus_ponens[OF dx intro])
  next
    fix \<Phi> x y
    assume dy: "\<Phi> |--- y"
    have intro: "\<Phi> |--- (y \<longrightarrow>\<^sub>p (x || y))"
      by (rule derivables_weaken0[OF B PD OA.provable_orp_intros2])
    show "\<Phi> |--- (x || y)" by (rule M.derivables_modus_ponens[OF dy intro])
  next
    fix \<Phi> x y z
    assume dx: "(insert x \<Phi>) |--- z" and dy: "(insert y \<Phi>) |--- z"
    have ix: "\<Phi> |--- (x \<longrightarrow>\<^sub>p z)"
      using derivables_impp_theorem[OF B M] dx by blast
    have iy: "\<Phi> |--- (y \<longrightarrow>\<^sub>p z)"
      using derivables_impp_theorem[OF B M] dy by blast
    have elim: "\<Phi> |--- ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z)))"
      by (rule derivables_weaken0[OF B PD OA.provable_orp_elim])
    have step1: "\<Phi> |--- ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z))"
      by (rule M.derivables_modus_ponens[OF ix elim])
    have step2: "\<Phi> |--- ((x || y) \<longrightarrow>\<^sub>p z)"
      by (rule M.derivables_modus_ponens[OF iy step1])
    show "(insert (x || y) \<Phi>) |--- z"
      by (rule derivables_impp_elim[OF B M step2])
  qed
qed

lemma Axiomatization2SequentCalculus_falsepSC:
  fixes falsep ("FF")
  assumes FA: "FalseAxiomatization impp falsep provable"
  shows "FalseSequentCalculus falsep derivable"
proof -
  interpret FA: FalseAxiomatization impp falsep provable by fact
  show ?thesis
  proof
    fix \<Phi> x
    assume df: "\<Phi> |--- FF"
    have elim: "\<Phi> |--- (FF \<longrightarrow>\<^sub>p x)"
      by (rule derivables_weaken0[OF B PD FA.provable_falsep_elim])
    show "\<Phi> |--- x" by (rule M.derivables_modus_ponens[OF df elim])
  qed
qed

lemma Axiomatization2SequentCalculus_inegpSC:
  fixes negp ("~~ _" [70] 70)
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
  shows "IntuitionisticNegSequentCalculus negp derivable"
proof -
  interpret NA: IntuitionisticNegAxiomatization impp negp provable by fact
  show ?thesis
  proof
    fix \<Phi> x y
    assume d: "(insert y \<Phi>) |--- x"
    have iyx: "\<Phi> |--- (y \<longrightarrow>\<^sub>p x)"
      using derivables_impp_theorem[OF B M] d by blast
    have contra: "\<Phi> |--- ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (~~ y)))"
      by (rule derivables_weaken0[OF B PD NA.provable_contrapositivePP])
    have ineg: "\<Phi> |--- ((~~ x) \<longrightarrow>\<^sub>p (~~ y))"
      by (rule M.derivables_modus_ponens[OF iyx contra])
    show "(insert (~~ x) \<Phi>) |--- (~~ y)"
      by (rule derivables_impp_elim[OF B M ineg])
  next
    fix \<Phi> x y
    assume dx: "\<Phi> |--- x" and dnx: "\<Phi> |--- (~~ x)"
    have elim: "\<Phi> |--- ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (rule derivables_weaken0[OF B PD NA.provable_contradiction_elim1])
    have step: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
      by (rule M.derivables_modus_ponens[OF dnx elim])
    show "\<Phi> |--- y" by (rule M.derivables_modus_ponens[OF dx step])
  next
    fix \<Phi> x
    assume dx: "\<Phi> |--- x"
    have intro: "\<Phi> |--- (x \<longrightarrow>\<^sub>p (~~ (~~ x)))"
      by (rule derivables_weaken0[OF B PD NA.provable_double_negp_intros])
    show "\<Phi> |--- (~~ (~~ x))"
      by (rule M.derivables_modus_ponens[OF dx intro])
  qed
qed

lemma Axiomatization2SequentCalculus_iffpSC:
  fixes iffp (infix "<-->" 50)
  assumes IA: "IffAxiomatization impp iffp provable"
  shows "IffSequentCalculus iffp derivable"
proof -
  interpret IA: IffAxiomatization impp iffp provable by fact
  show ?thesis
  proof
    fix \<Phi> x y
    assume xy: "(insert x \<Phi>) |--- y" and yx: "(insert y \<Phi>) |--- x"
    have ixy: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)" using derivables_impp_theorem[OF B M] xy by blast
    have iyx: "\<Phi> |--- (y \<longrightarrow>\<^sub>p x)" using derivables_impp_theorem[OF B M] yx by blast
    have intro: "\<Phi> |--- ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y)))"
      by (rule derivables_weaken0[OF B PD IA.provable_iffp_intros])
    have step: "\<Phi> |--- ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y))"
      by (rule M.derivables_modus_ponens[OF ixy intro])
    show "\<Phi> |--- (x <--> y)" by (rule M.derivables_modus_ponens[OF iyx step])
  next
    fix \<Phi> x y
    assume d: "\<Phi> |--- (x <--> y)"
    have elim: "\<Phi> |--- ((x <--> y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (rule derivables_weaken0[OF B PD IA.provable_iffp_elim1])
    have imp: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)" by (rule M.derivables_modus_ponens[OF d elim])
    show "(insert x \<Phi>) |--- y" by (rule derivables_impp_elim[OF B M imp])
  next
    fix \<Phi> x y
    assume d: "\<Phi> |--- (x <--> y)"
    have elim: "\<Phi> |--- ((x <--> y) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
      by (rule derivables_weaken0[OF B PD IA.provable_iffp_elim2])
    have imp: "\<Phi> |--- (y \<longrightarrow>\<^sub>p x)" by (rule M.derivables_modus_ponens[OF d elim])
    show "(insert y \<Phi>) |--- x" by (rule derivables_impp_elim[OF B M imp])
  qed
qed

end

lemma Axiomatization2SequentCalculus_truepSC:
  assumes B: "BasicSequentCalculus derivable"
    and TA: "TrueAxiomatization truep provable"
  shows "TrueSequentCalculus truep derivable"
  by standard (rule derivables_weaken0[OF B PD
        TrueAxiomatization.provable_truep_intros[OF TA]])

register_conversion reg_Axiomatization2SequentCalculus_andpSC P2D_reg_token 4 andpSC Axiomatization2SequentCalculus_andpSC

register_conversion reg_Axiomatization2SequentCalculus_orpSC P2D_reg_token 5 orpSC Axiomatization2SequentCalculus_orpSC

register_conversion reg_Axiomatization2SequentCalculus_falsepSC P2D_reg_token 6 falsepSC Axiomatization2SequentCalculus_falsepSC

register_conversion reg_Axiomatization2SequentCalculus_inegpSC P2D_reg_token 7 inegpSC Axiomatization2SequentCalculus_inegpSC

register_conversion reg_Axiomatization2SequentCalculus_iffpSC P2D_reg_token 8 iffpSC Axiomatization2SequentCalculus_iffpSC

register_conversion reg_Axiomatization2SequentCalculus_truepSC P2D_reg_token 9 truepSC Axiomatization2SequentCalculus_truepSC

end

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


context
  fixes andp
  assumes AA: "AndAxiomatization impp andp provable"
begin
notation andp (infixl "&&" 65)

interpretation AA: AndAxiomatization impp andp provable by fact

lemma provables_andp_intros:
  assumes px: "\<turnstile>\<^sub>p x" and py: "\<turnstile>\<^sub>p y"
  shows "\<turnstile>\<^sub>p (x && y)"
proof -
  interpret AX: MinimumAxiomatization impp provable by fact
  have step: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (x && y))"
    by (rule AX.provables_modus_ponens[OF AA.provable_andp_intros px])
  show ?thesis by (rule AX.provables_modus_ponens[OF step py])
qed

lemma provables_andp_elim1:
  assumes h: "\<turnstile>\<^sub>p (x && y)"
  shows "\<turnstile>\<^sub>p x"
  by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
        AndAxiomatization.provable_andp_elim1[OF AA] h])

lemma provables_andp_elim2:
  assumes h: "\<turnstile>\<^sub>p (x && y)"
  shows "\<turnstile>\<^sub>p y"
  by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
        AndAxiomatization.provable_andp_elim2[OF AA] h])

end

context
  fixes iffp
  assumes IA: "IffAxiomatization impp iffp provable"
begin
notation iffp (infix "<-->" 50)

interpretation I: IffAxiomatization impp iffp provable by fact

lemma provables_iffp_intros:
  assumes xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)"
  shows "\<turnstile>\<^sub>p (x <--> y)"
proof -
  interpret A: MinimumAxiomatization impp provable by fact
  have intro: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y))"
    by (rule A.provables_modus_ponens[OF intro xy])
  show ?thesis by (rule A.provables_modus_ponens[OF one yx])
qed

lemma provables_iffp_elim1:
  assumes h: "\<turnstile>\<^sub>p (x <--> y)"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
  by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
        IffAxiomatization.provable_iffp_elim1[OF IA] h])

lemma provables_iffp_elim2:
  assumes h: "\<turnstile>\<^sub>p (x <--> y)"
  shows "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)"
  by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
        IffAxiomatization.provable_iffp_elim2[OF IA] h])

end

lemma provables_impp_elim:
  assumes py: "\<turnstile>\<^sub>p y"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
  by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
        MinimumAxiomatization.provable_axiom1[OF AX] py])

context
  fixes orp
  assumes OA: "OrAxiomatization impp orp provable"
begin
notation orp (infixl "||" 60)

interpretation O: OrAxiomatization impp orp provable by fact

lemma provables_orp_impp_fold:
  assumes xz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)" and yz: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z)"
  shows "\<turnstile>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z)"
proof -
  interpret A: MinimumAxiomatization impp provable by fact
  have one: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z))"
    by (rule A.provables_modus_ponens[OF O.provable_orp_elim xz])
  show ?thesis by (rule A.provables_modus_ponens[OF one yz])
qed

lemma provables_orp_intros1:
  assumes px: "\<turnstile>\<^sub>p x"
  shows "\<turnstile>\<^sub>p (x || y)"
  by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
        OrAxiomatization.provable_orp_intros1[OF OA] px])

lemma provables_orp_intros2:
  assumes py: "\<turnstile>\<^sub>p y"
  shows "\<turnstile>\<^sub>p (x || y)"
  by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
        OrAxiomatization.provable_orp_intros2[OF OA] py])

end

context
  fixes andp
  assumes A: "AndAxiomatization impp andp provable"
begin
notation andp (infixl "&&" 65)

interpretation A: AndAxiomatization impp andp provable by fact

lemma provables_impp_andp_fold:
  assumes xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
    and xz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y && z))"
proof -
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D" by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have B: "BasicSequentCalculus ?D" by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have M: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  have AS: "AndSequentCalculus andp ?D"
    by (rule Axiomatization2SequentCalculus_andpSC[OF PD B M A])
  interpret M: MinimumSequentCalculus impp ?D by fact
  interpret AS: AndSequentCalculus andp ?D by fact
  have dxy: "?D {} (x \<longrightarrow>\<^sub>p y)"
    using xy ProvableFromDerivable.provable_derivable[unfolded empty_context_def, OF PD] by blast
  have dxz: "?D {} (x \<longrightarrow>\<^sub>p z)"
    using xz ProvableFromDerivable.provable_derivable[unfolded empty_context_def, OF PD] by blast
  have dy: "?D (insert x {}) y"
    using derivables_impp_theorem[OF B M, of x "{}" y] dxy by blast
  have dz: "?D (insert x {}) z"
    using derivables_impp_theorem[OF B M, of x "{}" z] dxz by blast
  have dand: "?D (insert x {}) (y && z)"
    by (rule AS.derivables_andp_intros[OF dy dz])
  have dimp: "?D {} (x \<longrightarrow>\<^sub>p (y && z))"
    using derivables_impp_theorem[OF B M, of x "{}" "y && z"] dand by blast
  show ?thesis using dimp ProvableFromDerivable.provable_derivable[unfolded empty_context_def, OF PD] by blast
qed

lemma provable_derives_impp_andp:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y && z))))"
proof -
  show ?thesis
    by (rule MinimumAxiomatization.isabelle_provable_impp_lift2[OF AX A.provable_andp_intros])
qed

end

lemma provable_iffp_refl:
  fixes iffp (infix "<-->" 50)
  assumes IA: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p (x <--> x)"
proof -
  interpret A: MinimumAxiomatization impp provable by fact
  interpret I: IffAxiomatization impp iffp provable by fact
  have r: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  have intro: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> x)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> x))"
    by (rule A.provables_modus_ponens[OF intro r])
  show ?thesis by (rule A.provables_modus_ponens[OF one r])
qed

lemma provable_contradiction_elim2:
  fixes negp ("~~ _" [70] 70)
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p y))"
proof -
  interpret AX: MinimumAxiomatization impp provable by fact
  interpret NA: IntuitionisticNegAxiomatization impp negp provable by fact
  show ?thesis
    by (rule AX.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_arg_switch[OF AX]
          NA.provable_contradiction_elim1])
qed

end

lemma provable_negp_derives:
  fixes falsep ("FF")
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and negp ("~~ _" [70] 70)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
  shows "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p FF))"
  by (rule IntuitionisticNegAxiomatization.provable_contradiction_elim1[OF NA])

context
  fixes impp provable negp
  assumes AX: "MinimumAxiomatization impp provable"
    and NA: "IntuitionisticNegAxiomatization impp negp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation negp ("~~ _" [70] 70)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact
interpretation NA: IntuitionisticNegAxiomatization impp negp provable by fact

lemma aux_negp_rule:
  assumes py: "\<turnstile>\<^sub>p y"
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (~~ y)) \<longrightarrow>\<^sub>p (~~ x))"
proof -
  have dny: "\<turnstile>\<^sub>p (~~ (~~ y))"
    by (rule AX.provables_modus_ponens[OF NA.provable_double_negp_intros py])
  have contra: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (~~ y)) \<longrightarrow>\<^sub>p ((~~ (~~ y)) \<longrightarrow>\<^sub>p (~~ x)))"
    by (rule NA.provable_contrapositivePP)
  have eliminate: "\<turnstile>\<^sub>p (((~~ (~~ y)) \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p (~~ x))"
    by (rule AX.provables_modus_ponens[OF MinimumAxiomatization.aux_minimun_theorem02[OF AX] dny])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX contra eliminate])
qed

lemma provable_derives_negp:
  fixes falsep ("FF")
  assumes FALSE: "FalseAxiomatization impp falsep provable"
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p (~~ x))"
proof -
  interpret FALSE: FalseAxiomatization impp falsep provable by fact
  let ?t = "FF \<longrightarrow>\<^sub>p falsep"
  have pt: "\<turnstile>\<^sub>p ?t" by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  have dn_t: "\<turnstile>\<^sub>p (~~ (~~ ?t))"
    by (rule AX.provables_modus_ponens[OF NA.provable_double_negp_intros pt])
  have f_to_nt: "\<turnstile>\<^sub>p (FF \<longrightarrow>\<^sub>p (~~ ?t))"
    by (rule FALSE.provable_falsep_elim)
  have lift_nf: "\<turnstile>\<^sub>p ((FF \<longrightarrow>\<^sub>p (~~ ?t)) \<longrightarrow>\<^sub>p ((~~ (~~ ?t)) \<longrightarrow>\<^sub>p (~~ falsep)))"
    by (rule NA.provable_contrapositivePP)
  have dn_to_nf: "\<turnstile>\<^sub>p ((~~ (~~ ?t)) \<longrightarrow>\<^sub>p (~~ falsep))"
    by (rule AX.provables_modus_ponens[OF lift_nf f_to_nt])
  have nf: "\<turnstile>\<^sub>p (~~ falsep)"
    by (rule AX.provables_modus_ponens[OF dn_to_nf dn_t])
  have outer: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p ((~~ falsep) \<longrightarrow>\<^sub>p (~~ x)))"
    by (rule NA.provable_contrapositivePP)
  have eliminate: "\<turnstile>\<^sub>p (((~~ falsep) \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p (~~ x))"
    by (rule AX.provables_modus_ponens[OF MinimumAxiomatization.aux_minimun_theorem02[OF AX] nf])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX outer eliminate])
qed

lemma provable_contrapositivePN:
  shows "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ y)))"
proof -
  have lift: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p (~~ y)))"
    by (rule NA.provable_contrapositivePP)
  have dn: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ (~~ x)))"
    by (rule NA.provable_double_negp_intros)
  have mono: "\<turnstile>\<^sub>p (((~~ (~~ x)) \<longrightarrow>\<^sub>p (~~ y)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ y)))"
    by (rule AX.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_trans[OF AX] dn])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX lift mono])
qed

end

context
  fixes derivable impp negp
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
    and N: "IntuitionisticNegSequentCalculus negp derivable"
begin
notation derivable (infix "|---" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation negp ("~~ _" [70] 70)

interpretation M: MinimumSequentCalculus impp derivable by fact
interpretation N: IntuitionisticNegSequentCalculus negp derivable by fact
interpretation B: BasicSequentCalculus derivable by fact

lemma derivables_contrapositivePP':
  assumes h: "\<Phi> |--- (y \<longrightarrow>\<^sub>p x)"
  shows "\<Phi> |--- ((~~ x) \<longrightarrow>\<^sub>p (~~ y))"
proof -
  have d: "(insert y \<Phi>) |--- x"
    using derivables_impp_theorem[OF B M, of y \<Phi> x] h by blast
  have n: "(insert (~~ x) \<Phi>) |--- (~~ y)"
    by (rule N.derivables_contrapositivePP[OF d])
  show ?thesis by (rule M.derivables_impp_intros[OF n])
qed

lemma derivables_contrapositivePN':
  assumes h: "\<Phi> |--- (y \<longrightarrow>\<^sub>p (~~ x))"
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p (~~ y))"
proof -
  have hy: "(insert y \<Phi>) |--- (~~ x)"
    using derivables_impp_theorem[OF B M, of y \<Phi> "~~ x"] h by blast
  have guarded: "(insert (~~ (~~ x)) \<Phi>) |--- (~~ y)"
    by (rule N.derivables_contrapositivePP[OF hy])
  have dx: "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
  have dnx: "(insert x \<Phi>) |--- (~~ (~~ x))"
    by (rule N.derivables_double_negp_intros[OF dx])
  have guarded': "(insert (~~ (~~ x)) (insert x \<Phi>)) |--- (~~ y)"
    by (rule B.deduction_weaken[OF _ guarded]) auto
  have ny: "(insert x \<Phi>) |--- (~~ y)"
    by (rule B.deduction_subst1[OF dnx guarded'])
  show ?thesis by (rule M.derivables_impp_intros[OF ny])
qed

lemma derivables_contrapositivePN:
  assumes h: "(insert y \<Phi>) |--- (~~ x)"
  shows "(insert x \<Phi>) |--- (~~ y)"
proof -
  have imp: "\<Phi> |--- (y \<longrightarrow>\<^sub>p (~~ x))"
    by (rule M.derivables_impp_intros[OF h])
  have result: "\<Phi> |--- (x \<longrightarrow>\<^sub>p (~~ y))"
    by (rule derivables_contrapositivePN'[OF imp])
  show ?thesis using derivables_impp_theorem[OF B M, of x \<Phi> "~~ y"] result by blast
qed

end

context
  fixes andp impp provable
  assumes AX: "MinimumAxiomatization impp provable"
    and A: "AndAxiomatization impp andp provable"
begin
notation andp (infixl "&&" 65)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact

lemma provable_impp_curry:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p z))"
proof -
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D" by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have B: "BasicSequentCalculus ?D" by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have M: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  have AS: "AndSequentCalculus andp ?D"
    by (rule Axiomatization2SequentCalculus_andpSC[OF PD B M A])
  interpret B: BasicSequentCalculus ?D by fact
  interpret M: MinimumSequentCalculus impp ?D by fact
  interpret A: AndSequentCalculus andp ?D by fact
  let ?h = "x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)"
  let ?a = "x && y"
  let ?C = "insert ?a (insert ?h {})"
  have dh: "?D ?C ?h" by (rule B.derivable_assum) simp
  have da: "?D ?C ?a" by (rule B.derivable_assum) simp
  have dx: "?D ?C x" by (rule A.derivables_andp_elim1[OF da])
  have dy: "?D ?C y" by (rule A.derivables_andp_elim2[OF da])
  have dyz: "?D ?C (y \<longrightarrow>\<^sub>p z)" by (rule M.derivables_modus_ponens[OF dx dh])
  have dz: "?D ?C z" by (rule M.derivables_modus_ponens[OF dy dyz])
  have one: "?D (insert ?h {}) (?a \<longrightarrow>\<^sub>p z)"
    using M.derivables_impp_intros[OF dz] by simp
  have two: "?D {} (?h \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p z))"
    using M.derivables_impp_intros[OF one] by simp
  show ?thesis using two ProvableFromDerivable.provable_derivable[unfolded empty_context_def, OF PD] by blast
qed

lemma provable_impp_uncurry:
  shows "\<turnstile>\<^sub>p (((x && y) \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)))"
proof -
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D" by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have B: "BasicSequentCalculus ?D" by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have M: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  have AS: "AndSequentCalculus andp ?D"
    by (rule Axiomatization2SequentCalculus_andpSC[OF PD B M A])
  interpret B: BasicSequentCalculus ?D by fact
  interpret M: MinimumSequentCalculus impp ?D by fact
  interpret A: AndSequentCalculus andp ?D by fact
  let ?h = "(x && y) \<longrightarrow>\<^sub>p z"
  let ?C = "insert y (insert x (insert ?h {}))"
  have dh: "?D ?C ?h" by (rule B.derivable_assum) simp
  have dx: "?D ?C x" by (rule B.derivable_assum) simp
  have dy: "?D ?C y" by (rule B.derivable_assum) simp
  have da: "?D ?C (x && y)" by (rule A.derivables_andp_intros[OF dx dy])
  have dz: "?D ?C z" by (rule M.derivables_modus_ponens[OF da dh])
  have one: "?D (insert x (insert ?h {})) (y \<longrightarrow>\<^sub>p z)"
    using M.derivables_impp_intros[OF dz] by simp
  have two: "?D (insert ?h {}) (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
    using M.derivables_impp_intros[OF one] by simp
  have three: "?D {} (?h \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)))"
    using M.derivables_impp_intros[OF two] by simp
  show ?thesis using three ProvableFromDerivable.provable_derivable[unfolded empty_context_def, OF PD] by blast
qed

lemma provable_andp_impp:
  fixes iffp (infix "<-->" 50)
  assumes I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) <--> ((x && y) \<longrightarrow>\<^sub>p z))"
proof -
  interpret I: IffAxiomatization impp iffp provable by fact
  have forward: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p z))"
    by (rule provable_impp_curry)
  have backward: "\<turnstile>\<^sub>p (((x && y) \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)))"
    by (rule provable_impp_uncurry)
  have intro: "\<turnstile>\<^sub>p (((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((((x && y) \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) <--> ((x && y) \<longrightarrow>\<^sub>p z))))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((((x && y) \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) <--> ((x && y) \<longrightarrow>\<^sub>p z)))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

lemma provable_andp_impp_comm:
  shows "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p (y && x))"
proof -
  show ?thesis
    by (rule provables_impp_andp_fold[OF AX A
          AndAxiomatization.provable_andp_elim2[OF A]
          AndAxiomatization.provable_andp_elim1[OF A]])
qed

lemma provable_andp_comm:
  fixes iffp (infix "<-->" 50)
  assumes I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((x && y) <--> (y && x))"
proof -
  interpret I: IffAxiomatization impp iffp provable by fact
  have forward: "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p (y && x))"
    by (rule provable_andp_impp_comm)
  have backward: "\<turnstile>\<^sub>p ((y && x) \<longrightarrow>\<^sub>p (x && y))"
    by (rule provable_andp_impp_comm)
  have intro: "\<turnstile>\<^sub>p (((x && y) \<longrightarrow>\<^sub>p (y && x)) \<longrightarrow>\<^sub>p (((y && x) \<longrightarrow>\<^sub>p (x && y)) \<longrightarrow>\<^sub>p ((x && y) <--> (y && x))))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p (((y && x) \<longrightarrow>\<^sub>p (x && y)) \<longrightarrow>\<^sub>p ((x && y) <--> (y && x)))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

lemma provable_andp_impp_assoc1:
  shows "\<turnstile>\<^sub>p (((x && y) && z) \<longrightarrow>\<^sub>p (x && (y && z)))"
proof -
  have hx: "\<turnstile>\<^sub>p (((x && y) && z) \<longrightarrow>\<^sub>p x)"
    by (rule MinimumAxiomatization.provables_impp_trans[OF AX
          AndAxiomatization.provable_andp_elim1[OF A]
          AndAxiomatization.provable_andp_elim1[OF A]])
  have hy: "\<turnstile>\<^sub>p (((x && y) && z) \<longrightarrow>\<^sub>p y)"
    by (rule MinimumAxiomatization.provables_impp_trans[OF AX
          AndAxiomatization.provable_andp_elim1[OF A]
          AndAxiomatization.provable_andp_elim2[OF A]])
  have hz: "\<turnstile>\<^sub>p (((x && y) && z) \<longrightarrow>\<^sub>p z)"
    by (rule AndAxiomatization.provable_andp_elim2[OF A])
  have hyz: "\<turnstile>\<^sub>p (((x && y) && z) \<longrightarrow>\<^sub>p (y && z))"
    by (rule provables_impp_andp_fold[OF AX A hy hz])
  show ?thesis by (rule provables_impp_andp_fold[OF AX A hx hyz])
qed

lemma provable_andp_impp_assoc2:
  shows "\<turnstile>\<^sub>p ((x && (y && z)) \<longrightarrow>\<^sub>p ((x && y) && z))"
proof -
  have hx: "\<turnstile>\<^sub>p ((x && (y && z)) \<longrightarrow>\<^sub>p x)"
    by (rule AndAxiomatization.provable_andp_elim1[OF A])
  have hy: "\<turnstile>\<^sub>p ((x && (y && z)) \<longrightarrow>\<^sub>p y)"
    by (rule MinimumAxiomatization.provables_impp_trans[OF AX
          AndAxiomatization.provable_andp_elim2[OF A]
          AndAxiomatization.provable_andp_elim1[OF A]])
  have hz: "\<turnstile>\<^sub>p ((x && (y && z)) \<longrightarrow>\<^sub>p z)"
    by (rule MinimumAxiomatization.provables_impp_trans[OF AX
          AndAxiomatization.provable_andp_elim2[OF A]
          AndAxiomatization.provable_andp_elim2[OF A]])
  have hxy: "\<turnstile>\<^sub>p ((x && (y && z)) \<longrightarrow>\<^sub>p (x && y))"
    by (rule provables_impp_andp_fold[OF AX A hx hy])
  show ?thesis by (rule provables_impp_andp_fold[OF AX A hxy hz])
qed

lemma provable_andp_assoc:
  fixes iffp (infix "<-->" 50)
  assumes I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p (((x && y) && z) <--> (x && (y && z)))"
proof -
  interpret I: IffAxiomatization impp iffp provable by fact
  have forward: "\<turnstile>\<^sub>p (((x && y) && z) \<longrightarrow>\<^sub>p (x && (y && z)))"
    by (rule provable_andp_impp_assoc1)
  have backward: "\<turnstile>\<^sub>p ((x && (y && z)) \<longrightarrow>\<^sub>p ((x && y) && z))"
    by (rule provable_andp_impp_assoc2)
  have intro: "\<turnstile>\<^sub>p ((((x && y) && z) \<longrightarrow>\<^sub>p (x && (y && z))) \<longrightarrow>\<^sub>p (((x && (y && z)) \<longrightarrow>\<^sub>p ((x && y) && z)) \<longrightarrow>\<^sub>p (((x && y) && z) <--> (x && (y && z)))))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p (((x && (y && z)) \<longrightarrow>\<^sub>p ((x && y) && z)) \<longrightarrow>\<^sub>p (((x && y) && z) <--> (x && (y && z))))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

end

lemma provable_andp_truep_derives:
  fixes andp (infixl "&&" 65)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
    and truep ("TT")
  assumes A: "AndAxiomatization impp andp provable"
  shows "\<turnstile>\<^sub>p ((x && TT) \<longrightarrow>\<^sub>p x)"
  by (rule AndAxiomatization.provable_andp_elim1[OF A])

context
  fixes andp impp provable truep
  assumes AX: "MinimumAxiomatization impp provable"
    and A: "AndAxiomatization impp andp provable"
    and T: "TrueAxiomatization truep provable"
begin
notation truep ("TT")

notation andp (infixl "&&" 65)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact

lemma provable_derives_andp_truep:
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x && (TT)))"
proof -
  have self: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  have top: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p truep)"
    by (rule MinimumAxiomatization.aux_minimun_rule00[OF AX TrueAxiomatization.provable_truep_intros[OF T]])
  show ?thesis by (rule provables_impp_andp_fold[OF AX A self top])
qed

lemma provable_andp_truep:
  fixes iffp (infix "<-->" 50)
  assumes I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((x && (TT)) <--> x)"
proof -
  interpret I: IffAxiomatization impp iffp provable by fact
  have forward: "\<turnstile>\<^sub>p ((x && (TT)) \<longrightarrow>\<^sub>p x)"
    by (rule provable_andp_truep_derives[OF A])
  have backward: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x && (TT)))"
    by (rule provable_derives_andp_truep)
  have intro: "\<turnstile>\<^sub>p (((x && (TT)) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (x && (TT))) \<longrightarrow>\<^sub>p ((x && (TT)) <--> x)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (x && (TT))) \<longrightarrow>\<^sub>p ((x && (TT)) <--> x))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

end

lemma provable_truep_andp_derives:
  fixes andp (infixl "&&" 65)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
    and truep ("TT")
  assumes A: "AndAxiomatization impp andp provable"
  shows "\<turnstile>\<^sub>p ((TT && x) \<longrightarrow>\<^sub>p x)"
  by (rule AndAxiomatization.provable_andp_elim2[OF A])

context
  fixes impp provable andp
  assumes AX: "MinimumAxiomatization impp provable"
    and A: "AndAxiomatization impp andp provable"
begin
notation andp (infixl "&&" 65)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact
interpretation A: AndAxiomatization impp andp provable by fact

context
  fixes truep
  assumes T: "TrueAxiomatization truep provable"
begin
notation truep ("TT")


lemma provable_derives_truep_andp:
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((TT) && x))"
proof -
  have top: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p truep)"
    by (rule MinimumAxiomatization.aux_minimun_rule00[OF AX TrueAxiomatization.provable_truep_intros[OF T]])
  have self: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  show ?thesis by (rule provables_impp_andp_fold[OF AX A top self])
qed

lemma provable_truep_andp:
  fixes iffp (infix "<-->" 50)
  assumes I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p (((TT) && x) <--> x)"
proof -
  interpret I: IffAxiomatization impp iffp provable by fact
  have forward: "\<turnstile>\<^sub>p (((TT) && x) \<longrightarrow>\<^sub>p x)"
    by (rule provable_truep_andp_derives[OF A])
  have backward: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((TT) && x))"
    by (rule provable_derives_truep_andp)
  have intro: "\<turnstile>\<^sub>p ((((TT) && x) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p ((TT) && x)) \<longrightarrow>\<^sub>p (((TT) && x) <--> x)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p ((TT) && x)) \<longrightarrow>\<^sub>p (((TT) && x) <--> x))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

end

lemma impp_andp_Adjoint:
  shows "ProofTheoryPatternsP.Adjointness impp provable andp impp"
proof -
  show ?thesis
  proof
    fix x y z
    show "(\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p z)) \<longleftrightarrow> (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)))"
    proof
      assume h: "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p z)"
      show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
        by (rule AX.provables_modus_ponens[OF provable_impp_uncurry[OF AX A] h])
    next
      assume h: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
      show "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p z)"
        by (rule AX.provables_modus_ponens[OF provable_impp_curry[OF AX A] h])
    qed
  qed
qed

lemma andp_Comm:
  shows "ProofTheoryPatternsP.Commutativity impp provable andp"
proof -
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p (y && x))"
      by (rule provable_andp_impp_comm[OF AX A])
  qed
qed

lemma andp_Mono:
  shows "ProofTheoryPatternsP.Monotonicity impp provable andp"
proof -
  have Adj: "ProofTheoryPatternsP.Adjointness impp provable andp impp"
    by (rule impp_andp_Adjoint)
  have Comm: "ProofTheoryPatternsP.Commutativity impp provable andp"
    by (rule andp_Comm)
  show ?thesis by (rule ProofTheoryPatternsP.Adjoint2Mono[OF AX Adj Comm])
qed

context
  fixes truep
  assumes TA: "TrueAxiomatization truep provable"
begin
notation truep ("TT")


lemma andp_LU:
  shows "ProofTheoryPatternsP.LeftUnit impp provable truep andp"
proof
  fix x
  show "\<turnstile>\<^sub>p (((TT) && x) \<longrightarrow>\<^sub>p x)"
    by (rule provable_truep_andp_derives[OF A])
  show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((TT) && x))"
    by (rule provable_derives_truep_andp[OF TA])
qed

lemma andp_RU:
  shows "ProofTheoryPatternsP.RightUnit impp provable truep andp"
proof
  fix x
  show "\<turnstile>\<^sub>p ((x && (TT)) \<longrightarrow>\<^sub>p x)"
    by (rule provable_andp_truep_derives[OF A])
  show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x && (TT)))"
    by (rule provable_derives_andp_truep[OF AX A TA])
qed

end

lemma andp_Assoc:
  shows "ProofTheoryPatternsP.Associativity impp provable andp"
proof
  fix x y z
  show "\<turnstile>\<^sub>p ((x && (y && z)) \<longrightarrow>\<^sub>p ((x && y) && z))"
    by (rule provable_andp_impp_assoc2[OF AX A])
  show "\<turnstile>\<^sub>p (((x && y) && z) \<longrightarrow>\<^sub>p (x && (y && z)))"
    by (rule provable_andp_impp_assoc1[OF AX A])
qed

context
  fixes orp negp
  assumes O: "OrAxiomatization impp orp provable"
    and N: "IntuitionisticNegAxiomatization impp negp provable"
begin
notation negp ("~~ _" [70] 70)
notation orp (infixl "||" 60)

interpretation N: IntuitionisticNegAxiomatization impp negp provable by fact
interpretation O: OrAxiomatization impp orp provable by fact

lemma provable_demorgan_orp_negp:
  shows "\<turnstile>\<^sub>p (((~~ x) || (~~ y)) \<longrightarrow>\<^sub>p (~~ (x && y)))"
proof -
  have nx: "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (~~ (x && y)))"
    by (rule AX.provables_modus_ponens[OF N.provable_contrapositivePP
          A.provable_andp_elim1])
  have ny: "\<turnstile>\<^sub>p ((~~ y) \<longrightarrow>\<^sub>p (~~ (x && y)))"
    by (rule AX.provables_modus_ponens[OF N.provable_contrapositivePP
          A.provable_andp_elim2])
  show ?thesis by (rule provables_orp_impp_fold[OF AX O nx ny])
qed

lemma provable_demorgan_negp_orp:
  fixes iffp (infix "<-->" 50)
  assumes F: "FalseAxiomatization impp falsep provable"
    and I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((~~ (x || y)) <--> ((~~ x) && (~~ y)))"
proof -
  let ?o = "x || y"
  let ?a = "(~~ x) && (~~ y)"
  have no_nx: "\<turnstile>\<^sub>p ((~~ ?o) \<longrightarrow>\<^sub>p (~~ x))"
    by (rule AX.provables_modus_ponens[OF N.provable_contrapositivePP
          O.provable_orp_intros1])
  have no_ny: "\<turnstile>\<^sub>p ((~~ ?o) \<longrightarrow>\<^sub>p (~~ y))"
    by (rule AX.provables_modus_ponens[OF N.provable_contrapositivePP
          O.provable_orp_intros2])
  have forward: "\<turnstile>\<^sub>p ((~~ ?o) \<longrightarrow>\<^sub>p ?a)"
    by (rule provables_impp_andp_fold[OF AX A no_nx no_ny])

  have a_nx: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (~~ x))" by (rule A.provable_andp_elim1)
  have a_ny: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (~~ y))" by (rule A.provable_andp_elim2)
  have nx_xf: "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p falsep))"
    by (rule provable_negp_derives[OF N])
  have ny_yf: "\<turnstile>\<^sub>p ((~~ y) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p falsep))"
    by (rule provable_negp_derives[OF N])
  have a_xf: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p falsep))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX a_nx nx_xf])
  have a_yf: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p falsep))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX a_ny ny_yf])
  have x_af: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p falsep))"
    by (rule AX.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_arg_switch[OF AX] a_xf])
  have y_af: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p falsep))"
    by (rule AX.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_arg_switch[OF AX] a_yf])
  have o_af: "\<turnstile>\<^sub>p (?o \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p falsep))"
    by (rule provables_orp_impp_fold[OF AX O x_af y_af])
  have a_of: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (?o \<longrightarrow>\<^sub>p falsep))"
    by (rule AX.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_arg_switch[OF AX] o_af])
  have of_no: "\<turnstile>\<^sub>p ((?o \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p (~~ ?o))"
    by (rule provable_derives_negp[OF AX N F])
  have lift_no: "\<turnstile>\<^sub>p ((?a \<longrightarrow>\<^sub>p (?o \<longrightarrow>\<^sub>p falsep)) \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p (~~ ?o)))"
    by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX of_no])
  have backward: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (~~ ?o))"
    by (rule AX.provables_modus_ponens[OF lift_no a_of])
  show ?thesis by (rule provables_iffp_intros[OF AX I forward backward])
qed

end


end

lemma provable_truep:
  fixes provable ("\<turnstile>\<^sub>p _" [40] 40)
    and truep ("TT")
  assumes T: "TrueAxiomatization truep provable"
  shows "\<turnstile>\<^sub>p TT"
  by (rule TrueAxiomatization.provable_truep_intros[OF T])

context
  fixes impp provable orp
  assumes AX: "MinimumAxiomatization impp provable"
    and O: "OrAxiomatization impp orp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation orp (infixl "||" 60)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact
interpretation O: OrAxiomatization impp orp provable by fact

lemma provable_orp_impp_comm:
  shows "\<turnstile>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p (y || x))"
  by (rule provables_orp_impp_fold[OF AX O
        OrAxiomatization.provable_orp_intros2[OF O]
        OrAxiomatization.provable_orp_intros1[OF O]])

lemma provables_orp_mono:
  assumes xx: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" and yy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
  shows "\<turnstile>\<^sub>p ((x1 || y1) \<longrightarrow>\<^sub>p (x2 || y2))"
proof -
  have l: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p (x2 || y2))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX xx O.provable_orp_intros1])
  have r: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p (x2 || y2))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX yy O.provable_orp_intros2])
  show ?thesis by (rule provables_orp_impp_fold[OF AX O l r])
qed

context
  fixes iffp
  assumes I: "IffAxiomatization impp iffp provable"
begin
notation iffp (infix "<-->" 50)

interpretation I: IffAxiomatization impp iffp provable by fact

lemma provable_orp_comm:
  shows "\<turnstile>\<^sub>p ((x || y) <--> (y || x))"
  by (rule provables_iffp_intros[OF AX I
        provable_orp_impp_comm
        provable_orp_impp_comm])

lemma provable_orp_assoc:
  shows "\<turnstile>\<^sub>p (((x || y) || z) <--> (x || (y || z)))"
proof -
  have x_r: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x || (y || z)))" by (rule O.provable_orp_intros1)
  have y_yz: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (y || z))" by (rule O.provable_orp_intros1)
  have yz_r: "\<turnstile>\<^sub>p ((y || z) \<longrightarrow>\<^sub>p (x || (y || z)))"
    by (rule O.provable_orp_intros2)
  have y_r: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (x || (y || z)))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX y_yz yz_r])
  have xy_r: "\<turnstile>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p (x || (y || z)))"
    by (rule provables_orp_impp_fold[OF AX O x_r y_r])
  have z_yz: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p (y || z))" by (rule O.provable_orp_intros2)
  have z_r: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p (x || (y || z)))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX z_yz yz_r])
  have forward: "\<turnstile>\<^sub>p (((x || y) || z) \<longrightarrow>\<^sub>p (x || (y || z)))"
    by (rule provables_orp_impp_fold[OF AX O xy_r z_r])
  have x_xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x || y))" by (rule O.provable_orp_intros1)
  have xy_l: "\<turnstile>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p ((x || y) || z))"
    by (rule O.provable_orp_intros1)
  have x_l: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((x || y) || z))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX x_xy xy_l])
  have y_xy: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (x || y))" by (rule O.provable_orp_intros2)
  have y_l: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p ((x || y) || z))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX y_xy xy_l])
  have z_l: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p ((x || y) || z))" by (rule O.provable_orp_intros2)
  have yz_l: "\<turnstile>\<^sub>p ((y || z) \<longrightarrow>\<^sub>p ((x || y) || z))"
    by (rule provables_orp_impp_fold[OF AX O y_l z_l])
  have backward: "\<turnstile>\<^sub>p ((x || (y || z)) \<longrightarrow>\<^sub>p ((x || y) || z))"
    by (rule provables_orp_impp_fold[OF AX O x_l yz_l])
  have intro: "\<turnstile>\<^sub>p ((((x || y) || z) \<longrightarrow>\<^sub>p (x || (y || z))) \<longrightarrow>\<^sub>p (((x || (y || z)) \<longrightarrow>\<^sub>p ((x || y) || z)) \<longrightarrow>\<^sub>p (((x || y) || z) <--> (x || (y || z)))))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p (((x || (y || z)) \<longrightarrow>\<^sub>p ((x || y) || z)) \<longrightarrow>\<^sub>p (((x || y) || z) <--> (x || (y || z))))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

end

lemma or_Comm:
  shows "ProofTheoryPatternsP.Commutativity impp provable orp"
  by standard (rule provable_orp_impp_comm)


lemma orp_Mono:
  shows "ProofTheoryPatternsP.Monotonicity impp provable orp"
  by standard (rule provables_orp_mono)

lemma provable_falsep_orp_derives:
  fixes falsep ("FF")
  assumes F: "FalseAxiomatization impp falsep provable"
  shows "\<turnstile>\<^sub>p ((FF || x) \<longrightarrow>\<^sub>p x)"
  by (rule provables_orp_impp_fold[OF AX O
        FalseAxiomatization.provable_falsep_elim[OF F]
        MinimumAxiomatization.provable_impp_refl[OF AX]])

end

lemma provable_derives_falsep_orp:
  fixes falsep ("FF")
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and orp (infixl "||" 60)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes O: "OrAxiomatization impp orp provable"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (FF || x))"
  by (rule OrAxiomatization.provable_orp_intros2[OF O])

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact

context
  fixes orp falsep iffp
  assumes O: "OrAxiomatization impp orp provable"
    and F: "FalseAxiomatization impp falsep provable"
    and I: "IffAxiomatization impp iffp provable"
begin
notation falsep ("FF")

notation iffp (infix "<-->" 50)
notation orp (infixl "||" 60)

interpretation I: IffAxiomatization impp iffp provable by fact

lemma provable_falsep_orp:
  shows "\<turnstile>\<^sub>p (((FF) || x) <--> x)"
proof -
  have left: "\<turnstile>\<^sub>p (((FF) || x) \<longrightarrow>\<^sub>p x)"
    by (rule provable_falsep_orp_derives[OF AX O F])
  have right: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((FF) || x))"
    by (rule provable_derives_falsep_orp[OF O])
  have intro: "\<turnstile>\<^sub>p ((((FF) || x) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p ((FF) || x)) \<longrightarrow>\<^sub>p (((FF) || x) <--> x)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p ((FF) || x)) \<longrightarrow>\<^sub>p (((FF) || x) <--> x))"
    by (rule AX.provables_modus_ponens[OF intro left])
  show ?thesis by (rule AX.provables_modus_ponens[OF one right])
qed

lemma provable_orp_falsep:
  shows "\<turnstile>\<^sub>p ((x || (FF)) <--> x)"
proof -
  have left: "\<turnstile>\<^sub>p ((x || (FF)) \<longrightarrow>\<^sub>p x)"
    by (rule provables_orp_impp_fold[OF AX O
          MinimumAxiomatization.provable_impp_refl[OF AX]
          FalseAxiomatization.provable_falsep_elim[OF F]])
  have right: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x || (FF)))"
    by (rule OrAxiomatization.provable_orp_intros1[OF O])
  have intro: "\<turnstile>\<^sub>p (((x || (FF)) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (x || (FF))) \<longrightarrow>\<^sub>p ((x || (FF)) <--> x)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (x || (FF))) \<longrightarrow>\<^sub>p ((x || (FF)) <--> x))"
    by (rule AX.provables_modus_ponens[OF intro left])
  show ?thesis by (rule AX.provables_modus_ponens[OF one right])
qed

end

lemma provable_truep_impp:
  fixes iffp (infix "<-->" 50)
    and truep ("TT")
  assumes T: "TrueAxiomatization truep provable"
    and I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((TT \<longrightarrow>\<^sub>p x) <--> x)"
proof -
  interpret T: TrueAxiomatization truep provable by fact
  interpret I: IffAxiomatization impp iffp provable by fact
  have mp: "\<turnstile>\<^sub>p (TT \<longrightarrow>\<^sub>p ((TT \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x))"
    by (rule MinimumAxiomatization.aux_minimun_theorem02[OF AX])
  have forward: "\<turnstile>\<^sub>p ((TT \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)"
    by (rule AX.provables_modus_ponens[OF mp T.provable_truep_intros])
  have backward: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (TT \<longrightarrow>\<^sub>p x))"
    by (rule AX.provable_axiom1)
  have intro: "\<turnstile>\<^sub>p (((TT \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (TT \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p ((TT \<longrightarrow>\<^sub>p x) <--> x)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (TT \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p ((TT \<longrightarrow>\<^sub>p x) <--> x))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

lemma provable_andp_dup:
  fixes andp (infixl "&&" 65)
    and iffp (infix "<-->" 50)
  assumes A: "AndAxiomatization impp andp provable"
    and I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((x && x) <--> x)"
proof -
  interpret A: AndAxiomatization impp andp provable by fact
  interpret I: IffAxiomatization impp iffp provable by fact
  have intro: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (x && x)))"
    by (rule A.provable_andp_intros)
  have distribute: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (x && x))) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (x && x))))"
    by (rule AX.provable_axiom2)
  have one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (x && x)))"
    by (rule AX.provables_modus_ponens[OF distribute intro])
  have right: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x && x))"
    by (rule AX.provables_modus_ponens[OF one MinimumAxiomatization.provable_impp_refl[OF AX]])
  have iff_intro: "\<turnstile>\<^sub>p (((x && x) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (x && x)) \<longrightarrow>\<^sub>p ((x && x) <--> x)))"
    by (rule I.provable_iffp_intros)
  have iff_one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (x && x)) \<longrightarrow>\<^sub>p ((x && x) <--> x))"
    by (rule AX.provables_modus_ponens[OF iff_intro A.provable_andp_elim1])
  show ?thesis by (rule AX.provables_modus_ponens[OF iff_one right])
qed

lemma provable_orp_dup1:
  fixes orp (infixl "||" 60)
  assumes O: "OrAxiomatization impp orp provable"
  shows "\<turnstile>\<^sub>p ((x || x) \<longrightarrow>\<^sub>p x)"
  by (rule provables_orp_impp_fold[OF AX O
        MinimumAxiomatization.provable_impp_refl[OF AX] MinimumAxiomatization.provable_impp_refl[OF AX]])

end

lemma provable_orp_dup2:
  fixes impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and orp (infixl "||" 60)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes O: "OrAxiomatization impp orp provable"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x || x))"
  by (rule OrAxiomatization.provable_orp_intros1[OF O])

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact

context
  fixes iffp
  assumes I: "IffAxiomatization impp iffp provable"
begin
notation iffp (infix "<-->" 50)

interpretation I: IffAxiomatization impp iffp provable by fact

lemma provable_orp_dup:
  fixes orp (infixl "||" 60)
  assumes O: "OrAxiomatization impp orp provable"

  shows "\<turnstile>\<^sub>p ((x || x) <--> x)"
proof -
  have left: "\<turnstile>\<^sub>p ((x || x) \<longrightarrow>\<^sub>p x)" by (rule provable_orp_dup1[OF AX O])
  have right: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x || x))" by (rule provable_orp_dup2[OF O])
  have intro: "\<turnstile>\<^sub>p (((x || x) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (x || x)) \<longrightarrow>\<^sub>p ((x || x) <--> x)))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (x || x)) \<longrightarrow>\<^sub>p ((x || x) <--> x))"
    by (rule AX.provables_modus_ponens[OF intro left])
  show ?thesis by (rule AX.provables_modus_ponens[OF one right])
qed

lemma provable_negp:
  fixes negp ("~~ _" [70] 70)
  assumes F: "FalseAxiomatization impp falsep provable"
  assumes N: "IntuitionisticNegAxiomatization impp negp provable"

  shows "\<turnstile>\<^sub>p ((~~ x) <--> (x \<longrightarrow>\<^sub>p falsep))"
proof -
  have left: "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p falsep))"
    by (rule provable_negp_derives[OF N])
  have right: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p (~~ x))"
    by (rule provable_derives_negp[OF AX N F])
  have intro: "\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p falsep)) \<longrightarrow>\<^sub>p (((x \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p ((~~ x) <--> (x \<longrightarrow>\<^sub>p falsep))))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p (((x \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p ((~~ x) <--> (x \<longrightarrow>\<^sub>p falsep)))"
    by (rule AX.provables_modus_ponens[OF intro left])
  show ?thesis by (rule AX.provables_modus_ponens[OF one right])
qed

lemma provable_iffp:
  fixes andp (infixl "&&" 65)
  assumes A: "AndAxiomatization impp andp provable"

  shows "\<turnstile>\<^sub>p ((x <--> y) <--> ((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)))"
proof -
  have forward: "\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)))"
    by (rule provables_impp_andp_fold[OF AX A I.provable_iffp_elim1 I.provable_iffp_elim2])
  have curry: "\<turnstile>\<^sub>p (((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y))) \<longrightarrow>\<^sub>p (((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p (x <--> y)))"
    by (rule provable_impp_curry[OF AX A])
  have backward: "\<turnstile>\<^sub>p (((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p (x <--> y))"
    by (rule AX.provables_modus_ponens[OF curry I.provable_iffp_intros])
  have intro: "\<turnstile>\<^sub>p (((x <--> y) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x))) \<longrightarrow>\<^sub>p ((((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p (x <--> y)) \<longrightarrow>\<^sub>p ((x <--> y) <--> ((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)))))"
    by (rule I.provable_iffp_intros)
  have one: "\<turnstile>\<^sub>p ((((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p (x <--> y)) \<longrightarrow>\<^sub>p ((x <--> y) <--> ((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x))))"
    by (rule AX.provables_modus_ponens[OF intro forward])
  show ?thesis by (rule AX.provables_modus_ponens[OF one backward])
qed

end


end

lemma provable_neqp_orp_derives:
  fixes impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and negp ("~~ _" [70] 70)
    and orp (infixl "||" 60)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes AX: "MinimumAxiomatization impp provable"
    and OA: "OrAxiomatization impp orp provable"
    and NA: "IntuitionisticNegAxiomatization impp negp provable"
  shows "\<turnstile>\<^sub>p (((~~ x) || y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  by (rule provables_orp_impp_fold[OF AX OA
        IntuitionisticNegAxiomatization.provable_contradiction_elim1[OF NA]
        MinimumAxiomatization.provable_axiom1[OF AX]])

lemma derivable1_orp_comm:
  fixes derivable1 (infix "|--" 40)
    and orp (infixl "||" 60)
  assumes O: "OrDeduction orp derivable1"
  shows "(x || y) |-- (y || x)"
proof -
  interpret O: OrDeduction orp derivable1 by fact
  show ?thesis by (rule O.derivable1_orp_elim[OF
        O.derivable1_orp_intros2 O.derivable1_orp_intros1])
qed

context
  fixes derivable1 orp
  assumes B: "BasicDeduction derivable1"
    and O: "OrDeduction orp derivable1"
begin
notation derivable1 (infix "|--" 40)
notation orp (infixl "||" 60)

interpretation B: BasicDeduction derivable1 by fact
interpretation O: OrDeduction orp derivable1 by fact

lemma derivable1_orp_assoc1:
  shows "((x || y) || z) |-- (x || (y || z))"
proof -
  have bx: "x |-- (x || (y || z))" by (rule O.derivable1_orp_intros1)
  have by0: "y |-- (y || z)" by (rule O.derivable1_orp_intros1)
  have by1: "y |-- (x || (y || z))"
    by (rule B.derivable1_trans[OF by0 O.derivable1_orp_intros2])
  have bxy: "(x || y) |-- (x || (y || z))"
    by (rule O.derivable1_orp_elim[OF bx by1])
  have bz0: "z |-- (y || z)" by (rule O.derivable1_orp_intros2)
  have bz1: "z |-- (x || (y || z))"
    by (rule B.derivable1_trans[OF bz0 O.derivable1_orp_intros2])
  show ?thesis by (rule O.derivable1_orp_elim[OF bxy bz1])
qed

lemma derivable1_orp_mono:
  assumes xx: "x1 |-- x2" and yy: "y1 |-- y2"
  shows "(x1 || y1) |-- (x2 || y2)"
proof -
  have l: "x1 |-- (x2 || y2)"
    by (rule B.derivable1_trans[OF xx O.derivable1_orp_intros1])
  have r: "y1 |-- (x2 || y2)"
    by (rule B.derivable1_trans[OF yy O.derivable1_orp_intros2])
  show ?thesis by (rule O.derivable1_orp_elim[OF l r])
qed

end

lemma derivable1_orp_Comm:
  assumes O: "OrDeduction orp derivable1"
  shows "ProofTheoryPatternsD1.Commutativity derivable1 orp"
  by standard (rule derivable1_orp_comm[OF O])

lemma derivable1_orp_Mono:
  assumes B: "BasicDeduction derivable1"
    and O: "OrDeduction orp derivable1"
  shows "ProofTheoryPatternsD1.Monotonicity derivable1 orp"
  by standard (rule derivable1_orp_mono[OF B O])

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact

lemma logic_equiv_iffp:
  fixes iffp (infix "<-->" 50)
    and logic_equiv (infix "--||--" 39)
  assumes I: "IffAxiomatization impp iffp provable"
    and EP: "EquivProvable impp provable logic_equiv"
  shows "(x --||-- y) \<longleftrightarrow> (\<turnstile>\<^sub>p (x <--> y))"
proof -
  interpret I: IffAxiomatization impp iffp provable by fact
  interpret EP: EquivProvable impp provable logic_equiv by fact
  show ?thesis
  proof
    assume e: "x --||-- y"
    then have xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)"
      unfolding EP.logic_equiv_provable by auto
    have intro: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y)))"
      by (rule I.provable_iffp_intros)
    have one: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y))"
      by (rule AX.provables_modus_ponens[OF intro xy])
    show "\<turnstile>\<^sub>p (x <--> y)" by (rule AX.provables_modus_ponens[OF one yx])
  next
    assume p: "\<turnstile>\<^sub>p (x <--> y)"
    have xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" by (rule provables_iffp_elim1[OF AX I p])
    have yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)" by (rule provables_iffp_elim2[OF AX I p])
    show "x --||-- y" unfolding EP.logic_equiv_provable using xy yx by blast
  qed
qed

lemma provable_derivable1_true:
  fixes derivable1 (infix "|--" 40)
    and truep ("TT")
  assumes T: "TrueDeduction truep derivable1"
    and DP: "Derivable1FromProvable impp provable derivable1"
    and PD: "ProvableFromDerivable1 impp provable derivable1"
  shows "(\<turnstile>\<^sub>p x) \<longleftrightarrow> (TT |-- x)"
proof -
  interpret T: TrueDeduction truep derivable1 by fact
  interpret DP: Derivable1FromProvable impp provable derivable1 by fact
  interpret PD: ProvableFromDerivable1 impp provable derivable1 by fact
  show ?thesis
  proof
    assume p: "\<turnstile>\<^sub>p x"
    show "TT |-- x" by (rule provable_derivable_right[OF DP AX p])
  next
    assume d: "TT |-- x"
    have ptrue: "\<turnstile>\<^sub>p truep"
      using T.derivable1_truep_intros[of "TT \<longrightarrow>\<^sub>p truep"] PD.provable_derivable1 by blast
    have imp: "\<turnstile>\<^sub>p (TT \<longrightarrow>\<^sub>p x)" using d DP.derivable1_provable by blast
    show "\<turnstile>\<^sub>p x" by (rule AX.provables_modus_ponens[OF imp ptrue])
  qed
qed

register_conversion reg_Axiomatization2Deduction_GammaPD1 P2D1_reg_token 1 PD Axiomatization2Deduction_GammaPD1

end

lemma Axiomatization2LogicEquiv_imppE:
  fixes impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and logic_equiv (infix "--||--" 39)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes EP: "EquivProvable impp provable logic_equiv"
    and AX: "MinimumAxiomatization impp provable"
  shows "ImpLogicEquiv impp logic_equiv"
proof -
  interpret EP: EquivProvable impp provable logic_equiv by fact
  show ?thesis
  proof
    fix x1 x2 y1 y2
    assume ex: "x1 --||-- x2" and ey: "y1 --||-- y2"
    from ex have x12: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
      and x21: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)"
      unfolding EP.logic_equiv_provable by auto
    from ey have y12: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
      and y21: "\<turnstile>\<^sub>p (y2 \<longrightarrow>\<^sub>p y1)"
      unfolding EP.logic_equiv_provable by auto
    have forward: "\<turnstile>\<^sub>p ((x1 \<longrightarrow>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<longrightarrow>\<^sub>p y2))"
      by (rule provables_impp_proper_impp[proper_rule, OF AX x21 y12])
    have backward: "\<turnstile>\<^sub>p ((x2 \<longrightarrow>\<^sub>p y2) \<longrightarrow>\<^sub>p (x1 \<longrightarrow>\<^sub>p y1))"
      by (rule provables_impp_proper_impp[proper_rule, OF AX x12 y21])
    show "(x1 \<longrightarrow>\<^sub>p y1) --||-- (x2 \<longrightarrow>\<^sub>p y2)"
      unfolding EP.logic_equiv_provable by (rule conjI[OF forward backward])
  qed
qed

context
  fixes derivable1 logic_equiv
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
    and B: "BasicDeduction derivable1"
begin
notation derivable1 (infix "|--" 40)
notation logic_equiv (infix "--||--" 39)

interpretation ED: EquivDerivable1 derivable1 logic_equiv by fact
interpretation B: BasicDeduction derivable1 by fact

lemma Deduction2LogicEquiv_andpE:
  fixes andp (infixl "&&" 65)
  assumes A: "AndDeduction andp derivable1"
  shows "AndLogicEquiv andp logic_equiv"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  show ?thesis
  proof
    fix x1 x2 y1 y2
    assume ex: "x1 --||-- x2" and ey: "y1 --||-- y2"
    then have x12: "x1 |-- x2" and x21: "x2 |-- x1"
      and y12: "y1 |-- y2" and y21: "y2 |-- y1"
      unfolding ED.logic_equiv_derivable1 by auto
    show "(x1 && y1) --||-- (x2 && y2)"
      unfolding ED.logic_equiv_derivable1
      by (rule conjI[OF derivable1s_andp_mono[OF B A x12 y12]
            derivable1s_andp_mono[OF B A x21 y21]])
  next
    fix x y
    show "(x && y) --||-- (y && x)"
      unfolding ED.logic_equiv_derivable1
      by (rule conjI; rule derivable1_andp_comm[OF A])
  next
    fix x y z
    have forward: "((x && y) && z) |-- (x && (y && z))"
      by (rule derivable1_andp_assoc[OF B A])
    let ?r = "x && (y && z)"
    have dx: "?r |-- x" by (rule A.derivable1_andp_elim1)
    have dyz: "?r |-- (y && z)" by (rule A.derivable1_andp_elim2)
    have dy: "?r |-- y"
      by (rule B.derivable1_trans[OF dyz A.derivable1_andp_elim1])
    have dz: "?r |-- z"
      by (rule B.derivable1_trans[OF dyz A.derivable1_andp_elim2])
    have dxy: "?r |-- (x && y)"
      by (rule A.derivable1s_truep_intros[OF dx dy])
    have backward: "?r |-- ((x && y) && z)"
      by (rule A.derivable1s_truep_intros[OF dxy dz])
    show "((x && y) && z) --||-- (x && (y && z))"
      unfolding ED.logic_equiv_derivable1 by (rule conjI[OF forward backward])
  qed
qed

lemma Deduction2LogicEquiv_orpE:
  fixes orp (infixl "||" 60)
  assumes O: "OrDeduction orp derivable1"
  shows "OrLogicEquiv orp logic_equiv"
proof -
  interpret O: OrDeduction orp derivable1 by fact
  show ?thesis
  proof
    fix x1 x2 y1 y2
    assume ex: "x1 --||-- x2" and ey: "y1 --||-- y2"
    then have x12: "x1 |-- x2" and x21: "x2 |-- x1"
      and y12: "y1 |-- y2" and y21: "y2 |-- y1"
      unfolding ED.logic_equiv_derivable1 by auto
    show "(x1 || y1) --||-- (x2 || y2)"
      unfolding ED.logic_equiv_derivable1
      by (rule conjI[OF derivable1_orp_mono[OF B O x12 y12]
            derivable1_orp_mono[OF B O x21 y21]])
  next
    fix x y
    show "(x || y) --||-- (y || x)"
      unfolding ED.logic_equiv_derivable1
      by (rule conjI; rule derivable1_orp_comm[OF O])
  next
    fix x y z
    have forward: "((x || y) || z) |-- (x || (y || z))"
      by (rule derivable1_orp_assoc1[OF B O])
    have bx: "x |-- ((x || y) || z)"
      by (rule B.derivable1_trans[OF O.derivable1_orp_intros1 O.derivable1_orp_intros1])
    have by0: "y |-- (x || y)" by (rule O.derivable1_orp_intros2)
    have by1: "y |-- ((x || y) || z)"
      by (rule B.derivable1_trans[OF by0 O.derivable1_orp_intros1])
    have bz: "z |-- ((x || y) || z)" by (rule O.derivable1_orp_intros2)
    have byz: "(y || z) |-- ((x || y) || z)"
      by (rule O.derivable1_orp_elim[OF by1 bz])
    have backward: "(x || (y || z)) |-- ((x || y) || z)"
      by (rule O.derivable1_orp_elim[OF bx byz])
    show "((x || y) || z) --||-- (x || (y || z))"
      unfolding ED.logic_equiv_derivable1 by (rule conjI[OF forward backward])
  qed
qed

lemma Deduction2LogicEquiv_truepandpE:
  fixes andp (infixl "&&" 65)
    and truep ("TT")
  assumes A: "AndDeduction andp derivable1"
    and T: "TrueDeduction truep derivable1"
  shows "TrueAndLogicEquiv andp truep logic_equiv"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret T: TrueDeduction truep derivable1 by fact
  show ?thesis
  proof
    fix x
    have backward: "x |-- (x && TT)"
      by (rule A.derivable1s_truep_intros[OF B.derivable1_refl T.derivable1_truep_intros])
    show "(x && TT) --||-- x"
      unfolding ED.logic_equiv_derivable1
      by (rule conjI[OF A.derivable1_andp_elim1 backward])
  next
    fix x
    have backward: "x |-- (TT && x)"
      by (rule A.derivable1s_truep_intros[OF T.derivable1_truep_intros B.derivable1_refl])
    show "(TT && x) --||-- x"
      unfolding ED.logic_equiv_derivable1
      by (rule conjI[OF A.derivable1_andp_elim2 backward])
  qed
qed

lemma logic_equiv_andp_swap:
  fixes andp (infixl "&&" 65)
  assumes A: "AndLogicEquiv andp logic_equiv"
  shows "(x && (y && z)) --||-- (y && (x && z))"
proof -
  interpret E: BasicLogicEquiv logic_equiv
    by (rule Deduction2Equiv_bE[OF ED B])
  interpret A: AndLogicEquiv andp logic_equiv by fact
  have one: "(x && (y && z)) --||-- ((y && z) && x)"
    by (rule A.logic_equiv_andp_comm)
  have two: "((y && z) && x) --||-- (y && (z && x))"
    by (rule A.logic_equiv_andp_assoc)
  have zx: "(z && x) --||-- (x && z)"
    by (rule A.logic_equiv_andp_comm)
  have three: "(y && (z && x)) --||-- (y && (x && z))"
    by (rule A.logic_equiv_andp_congr[OF E.logic_equiv_refl zx])
  have twelve: "(x && (y && z)) --||-- (y && (z && x))"
    by (rule E.logic_equiv_trans[OF one two])
  show ?thesis by (rule E.logic_equiv_trans[OF twelve three])
qed

register_conversion reg_Axiomatization2LogicEquiv_imppE P2E_reg_token 1 imppE Axiomatization2LogicEquiv_imppE

end

text \<open>Isabelle-only conversion helpers for downstream proofs.
  These derive deduction interfaces from axiomatizations; they are not
  additional Rocq declarations or assumptions.\<close>

context
  fixes derivable1 impp provable
  assumes DP: "Derivable1FromProvable impp provable derivable1"
    and Min: "MinimumAxiomatization impp provable"
begin
notation derivable1 (infix "|--" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation DP: Derivable1FromProvable impp provable derivable1 by fact
interpretation Min: MinimumAxiomatization impp provable by fact

lemma isabelle_Axiomatization2Deduction_andD:
  fixes andp (infixl "&&" 65)
  assumes AX: "AndAxiomatization impp andp provable"
  shows "AndDeduction andp derivable1"
proof -
  interpret AX: AndAxiomatization impp andp provable by fact
  show ?thesis
  proof
    fix x y z
    assume xy: "x |-- y" and xz: "x |-- z"
    have pxy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" using xy unfolding DP.derivable1_provable .
    have pxz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)" using xz unfolding DP.derivable1_provable .
    have lifted: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (z \<longrightarrow>\<^sub>p (y && z)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min pxy AX.provable_andp_intros])
    have step: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y && z)))"
      by (rule Min.provables_modus_ponens[OF Min.provable_axiom2 lifted])
    have result: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y && z))"
      by (rule Min.provables_modus_ponens[OF step pxz])
    show "x |-- (y && z)" unfolding DP.derivable1_provable by (rule result)
  next
    fix x y
    show "(x && y) |-- x"
      unfolding DP.derivable1_provable by (rule AX.provable_andp_elim1)
  next
    fix x y
    show "(x && y) |-- y"
      unfolding DP.derivable1_provable by (rule AX.provable_andp_elim2)
  qed
qed

lemma isabelle_Axiomatization2Deduction_orD:
  fixes orp (infixl "||" 60)
  assumes AX: "OrAxiomatization impp orp provable"
  shows "OrDeduction orp derivable1"
proof -
  interpret AX: OrAxiomatization impp orp provable by fact
  show ?thesis
  proof
    fix x y
    show "x |-- (x || y)"
      unfolding DP.derivable1_provable by (rule AX.provable_orp_intros1)
  next
    fix x y
    show "y |-- (x || y)"
      unfolding DP.derivable1_provable by (rule AX.provable_orp_intros2)
  next
    fix x y z
    assume xz: "x |-- z" and yz: "y |-- z"
    have pxz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)" using xz unfolding DP.derivable1_provable .
    have pyz: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z)" using yz unfolding DP.derivable1_provable .
    show "(x || y) |-- z" unfolding DP.derivable1_provable
      by (rule provables_orp_impp_fold[OF Min AX pxz pyz])
  qed
qed

lemma isabelle_Axiomatization2Deduction_trueD:
  fixes truep ("TT")
  assumes AX: "TrueAxiomatization truep provable"
  shows "TrueDeduction truep derivable1"
proof -
  interpret AX: TrueAxiomatization truep provable by fact
  show ?thesis
  proof
    fix x
    show "x |-- TT" unfolding DP.derivable1_provable
      by (rule MinimumAxiomatization.aux_minimun_rule00[OF Min AX.provable_truep_intros])
  qed
qed

end

end
