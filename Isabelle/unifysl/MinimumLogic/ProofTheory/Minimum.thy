theory Minimum
  imports
    "../../GeneralLogic/ProofTheory/BasicSequentCalculus"
    "../../GeneralLogic/ProofTheory/BasicLogicEquiv"
    "./MinimumTheoryOfSequentCalculus"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/ProofTheory/Minimum.v
  Rocq SHA-256: FA9130D66D6296DEFAC550A0DDEA2ECA224404E5E8084919033B14FB1A68D0AB
  Lean: Lean/unifysl/Unifysl/MinimumLogic/ProofTheory/Minimum.lean
  Lean SHA-256: 12AC4F21006A3A09547378099AFAD999556374BBE004AD68FDABEF24A75D440F

  Rocq record fields beginning with two underscores are mapped by removing
  that lexical prefix; all other public declaration names are retained.
\<close>

context MinimumLanguage
begin

definition multi_imp :: "'e list \<Rightarrow> 'e \<Rightarrow> 'e" where
  "multi_imp xs y = foldr impp xs y"

end

locale DerivableFromProvable =
  MinimumLanguage impp + Provable provable + Derivable derivable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"
    and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivable_provable:
    "\<And>\<Phi> y. (\<Phi> |--- y) \<longleftrightarrow>
      (\<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and> (\<turnstile>\<^sub>p multi_imp xs y))"

locale MinimumAxiomatization =
  MinimumLanguage impp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provables_modus_ponens:
      "\<And>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<Longrightarrow> (\<turnstile>\<^sub>p x) \<Longrightarrow> (\<turnstile>\<^sub>p y)"
    and provable_axiom1: "\<And>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x)))"
    and provable_axiom2:
      "\<And>x y z. (\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))))"

locale MinimumSequentCalculus =
  MinimumLanguage impp + Derivable derivable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_modus_ponens:
      "\<And>\<Phi> x y. (\<Phi> |--- x) \<Longrightarrow> (\<Phi> |--- (x \<longrightarrow>\<^sub>p y)) \<Longrightarrow>
        (\<Phi> |--- y)"
    and derivables_impp_intros:
      "\<And>\<Phi> x y. ((insert x \<Phi>) |--- y) \<Longrightarrow> (\<Phi> |--- (x \<longrightarrow>\<^sub>p y))"

locale MinimumDeduction =
  MinimumLanguage impp + Derivable1 derivable1
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1s_modus_ponens:
      "\<And>x y z. (x |-- (y \<longrightarrow>\<^sub>p z)) \<Longrightarrow> (x |-- y) \<Longrightarrow>
        (x |-- z)"
    and derivable1s_impp_intros:
      "\<And>x y z. ((x \<longrightarrow>\<^sub>p y) |-- z) \<Longrightarrow> (x |-- (y \<longrightarrow>\<^sub>p z))"
    and derivable1_impp_refl: "\<And>x y. (x |-- (y \<longrightarrow>\<^sub>p y))"
    and derivable1_axiom1: "\<And>x y. (x |-- (y \<longrightarrow>\<^sub>p x))"
    and derivable1_axiom2:
      "\<And>x y z. ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) |-- ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"

locale Derivable1FromProvable =
  MinimumLanguage impp + Provable provable + Derivable1 derivable1
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_provable:
    "\<And>x y. (x |-- y) \<longleftrightarrow> (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"

locale ProvableFromDerivable =
  Provable provable + Derivable derivable
  for provable :: "'e \<Rightarrow> bool"
    and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes provable_derivable:
    "\<And>x. (\<turnstile>\<^sub>p x) \<longleftrightarrow> (empty_context |--- x)"

locale EquivProvable =
  MinimumLanguage impp + Provable provable + LogicEquiv logic_equiv
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_provable:
    "\<And>x y. (x --||-- y) \<longleftrightarrow>
      (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<and> (\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x))"

locale ProvableFromDerivable1 =
  MinimumLanguage impp + Provable provable + Derivable1 derivable1
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes provable_derivable1:
    "\<And>x. (\<turnstile>\<^sub>p x) \<longleftrightarrow> ((x \<longrightarrow>\<^sub>p x) |-- x)"

lemmas "__derivable_provable" =
  DerivableFromProvable.derivable_provable
lemmas "__derivable1_provable" =
  Derivable1FromProvable.derivable1_provable
lemmas "__provable_derivable" =
  ProvableFromDerivable.provable_derivable
lemmas "__logic_equiv_provable" =
  EquivProvable.logic_equiv_provable
lemmas "__provable_derivable1" =
  ProvableFromDerivable1.provable_derivable1

context MinimumAxiomatization
begin

lemma provable_impp_refl:
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x)"
proof -
  have h2: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p x)))"
    by (rule provable_axiom2)
  have h1a: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x))"
    by (rule provable_axiom1)
  have h1b: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p x))"
    by (rule provable_axiom1)
  have h: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p x))"
    by (rule provables_modus_ponens[OF h2 h1a])
  show ?thesis by (rule provables_modus_ponens[OF h h1b])
qed

lemma provable_impp_refl':
  assumes "x = y"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
  using assms provable_impp_refl by simp

lemma aux_minimun_rule00:
  assumes px: "\<turnstile>\<^sub>p x"
  shows "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)"
proof -
  show ?thesis by (rule provables_modus_ponens[OF provable_axiom1 px])
qed

lemma aux_minimun_theorem00:
  shows "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
proof -
  have p2: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))))"
    by (rule aux_minimun_rule00[OF provable_axiom2])
  have p1: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)))"
    by (rule provable_axiom1)
  have ax: "\<turnstile>\<^sub>p (((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))) \<longrightarrow>\<^sub>p (((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))))"
    by (rule provable_axiom2)
  have step: "\<turnstile>\<^sub>p (((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))))"
    by (rule provables_modus_ponens[OF ax p2])
  show ?thesis by (rule provables_modus_ponens[OF step p1])
qed

lemma aux_minimun_rule01:
  assumes h: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
  shows "\<turnstile>\<^sub>p ((z \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (z \<longrightarrow>\<^sub>p y))"
  by (rule MinimumAxiomatization.provables_modus_ponens[OF MinimumAxiomatization_axioms
      aux_minimun_theorem00 h])

lemma aux_minimun_rule02:
  assumes xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and yz: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z)"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)"
proof -
  have h: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
    by (rule provables_modus_ponens[OF aux_minimun_theorem00 yz])
  show ?thesis by (rule provables_modus_ponens[OF h xy])
qed

lemma aux_minimun_theorem01:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)))"
  by (rule aux_minimun_rule01[OF provable_axiom1])

lemma aux_minimun_theorem02:
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y))"
proof -
  have ax: "\<turnstile>\<^sub>p (((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p (((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y)))"
    by (rule provable_axiom2)
  have refl: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
    by (rule provable_impp_refl)
  have h: "\<turnstile>\<^sub>p (((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y))"
    by (rule provables_modus_ponens[OF ax refl])
  have lifted: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y)))"
    by (rule aux_minimun_rule01[OF h])
  have a1: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x))"
    by (rule provable_axiom1)
  show ?thesis by (rule provables_modus_ponens[OF lifted a1])
qed

lemma aux_minimun_theorem03:
  shows "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
proof -
  have first: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p z))"
    by (rule aux_minimun_theorem02)
  have second: "\<turnstile>\<^sub>p (((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
    by (rule aux_minimun_theorem00)
  show ?thesis
    by (rule aux_minimun_rule02[where x=y and y="(y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p z"
        and z="(x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)", OF first second])
qed

lemma aux_minimun_theorem04:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
proof -
  have ax: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)))"
    by (rule provable_axiom2)
  show ?thesis by (rule provables_modus_ponens[OF ax aux_minimun_theorem02])
qed

lemma provable_impp_arg_switch:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
proof -
  have first: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))))"
    by (rule provable_axiom1)
  have h02: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p z))"
    by (rule aux_minimun_theorem02)
  have h00: "\<turnstile>\<^sub>p (((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
    by (rule aux_minimun_theorem00)
  have pre: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
    by (rule aux_minimun_rule02[where x=y and y="(y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p z"
        and z="(x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)", OF h02 h00])
  have ax: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))))"
    by (rule provable_axiom2)
  have second: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
    by (rule provables_modus_ponens[OF ax pre])
  show ?thesis
    by (rule aux_minimun_rule02[where x="x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)"
        and y="y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))" and z="y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)",
        OF first second])
qed

lemma provable_impp_trans:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
proof -
  have sw: "\<turnstile>\<^sub>p (((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))))"
    by (rule provable_impp_arg_switch)
  show ?thesis by (rule provables_modus_ponens[OF sw aux_minimun_theorem00])
qed

lemma provables_impp_trans:
  assumes xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and yz: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z)"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)"
  by (rule aux_minimun_rule02[OF xy yz])

end

context
  fixes impp :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr"
    and derivable1 :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool"
  assumes BD: "BasicDeduction derivable1"
    and MD: "MinimumDeduction impp derivable1"
begin
notation derivable1 (infix "|--" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)

interpretation B: BasicDeduction derivable1 by fact
interpretation M: MinimumDeduction impp derivable1 by fact

lemma aux_minimun_rule10:
  shows "x |-- (x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p x))"
proof -
  have "(x \<longrightarrow>\<^sub>p x) |-- (x \<longrightarrow>\<^sub>p x)" by (rule B.derivable1_refl)
  then show ?thesis by (rule M.derivable1s_impp_intros)
qed

lemma aux_minimun_rule11:
  shows "((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x) |-- x"
proof -
  have refl: "((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x) |-- ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)"
    by (rule B.derivable1_refl)
  have arg: "((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x) |-- (x \<longrightarrow>\<^sub>p x)"
    by (rule M.derivable1_impp_refl)
  show ?thesis by (rule M.derivable1s_modus_ponens[OF refl arg])
qed

lemma aux_minimun_rule12:
  assumes h: "(z \<longrightarrow>\<^sub>p z) |-- (x \<longrightarrow>\<^sub>p y)"
  shows "x |-- y"
proof -
  have to_z: "((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)) |-- (z \<longrightarrow>\<^sub>p z)"
    by (rule M.derivable1_impp_refl)
  have collapse: "((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)) |-- (x \<longrightarrow>\<^sub>p y)"
    by (rule B.derivable1_trans[OF to_z h])
  have start_xy: "x |-- ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
    by (rule M.derivable1_impp_refl)
  have xy: "x |-- (x \<longrightarrow>\<^sub>p y)"
    by (rule B.derivable1_trans[OF start_xy collapse])
  have self: "x |-- x" by (rule B.derivable1_refl)
  show ?thesis by (rule M.derivable1s_modus_ponens[OF xy self])
qed

end

context
  fixes derivable1 impp provable
  assumes PD: "ProvableFromDerivable1 impp provable derivable1"
    and BD: "BasicDeduction derivable1"
    and MD: "MinimumDeduction impp derivable1"
begin
notation derivable1 (infix "|--" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation P: ProvableFromDerivable1 impp provable derivable1 by fact
interpretation B: BasicDeduction derivable1 by fact
interpretation M: MinimumDeduction impp derivable1 by fact

lemma Deduction2Axiomatization_minAX':
  shows "MinimumAxiomatization impp provable"
proof -
  show ?thesis
  proof
    fix x y
    assume pxy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and px: "\<turnstile>\<^sub>p x"
    let ?t = "x \<longrightarrow>\<^sub>p y"
    have hxy: "(?t \<longrightarrow>\<^sub>p ?t) |-- ?t"
      using pxy unfolding P.provable_derivable1 .
    have hx: "(x \<longrightarrow>\<^sub>p x) |-- x"
      using px unfolding P.provable_derivable1 .
    have base_xx: "(?t \<longrightarrow>\<^sub>p ?t) |-- (x \<longrightarrow>\<^sub>p x)"
      by (rule M.derivable1_impp_refl)
    have base_x: "(?t \<longrightarrow>\<^sub>p ?t) |-- x"
      by (rule B.derivable1_trans[OF base_xx hx])
    have base_y: "(?t \<longrightarrow>\<^sub>p ?t) |-- y"
      by (rule M.derivable1s_modus_ponens[OF hxy base_x])
    have goal_base: "(y \<longrightarrow>\<^sub>p y) |-- (?t \<longrightarrow>\<^sub>p ?t)"
      by (rule M.derivable1_impp_refl)
    have goal_y: "(y \<longrightarrow>\<^sub>p y) |-- y"
      by (rule B.derivable1_trans[OF goal_base base_y])
    show "\<turnstile>\<^sub>p y" using goal_y unfolding P.provable_derivable1 .
  next
    fix x y
    let ?t = "x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x)"
    have start: "(?t \<longrightarrow>\<^sub>p ?t) |-- (x \<longrightarrow>\<^sub>p x)"
      by (rule M.derivable1_impp_refl)
    have a11: "((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x) |-- x"
      by (rule aux_minimun_rule11[OF BD MD])
    have a1: "((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x) |-- (y \<longrightarrow>\<^sub>p x)"
      by (rule B.derivable1_trans[OF a11 M.derivable1_axiom1])
    have lifted: "(x \<longrightarrow>\<^sub>p x) |-- ?t"
      by (rule M.derivable1s_impp_intros[OF a1])
    have goal: "(?t \<longrightarrow>\<^sub>p ?t) |-- ?t"
      by (rule B.derivable1_trans[OF start lifted])
    show "\<turnstile>\<^sub>p ?t" using goal unfolding P.provable_derivable1 .
  next
    fix x y z
    let ?t = "(x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
    have start: "(?t \<longrightarrow>\<^sub>p ?t) |-- ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)))"
      by (rule M.derivable1_impp_refl)
    have a2: "(x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) |-- ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
      by (rule M.derivable1_axiom2)
    have a11: "(((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) |-- (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
      by (rule aux_minimun_rule11[OF BD MD])
    have bridge: "(((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) |-- ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
      by (rule B.derivable1_trans[OF a11 a2])
    have lifted: "((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))) |-- ?t"
      by (rule M.derivable1s_impp_intros[OF bridge])
    have goal: "(?t \<longrightarrow>\<^sub>p ?t) |-- ?t"
      by (rule B.derivable1_trans[OF start lifted])
    show "\<turnstile>\<^sub>p ?t" using goal unfolding P.provable_derivable1 .
  qed
qed

lemma Deduction2Axiomatization_GammaD1P':
  shows "Derivable1FromProvable impp provable derivable1"
proof -
  show ?thesis
  proof
    fix x y
    let ?t = "x \<longrightarrow>\<^sub>p y"
    show "(x |-- y) \<longleftrightarrow> (\<turnstile>\<^sub>p ?t)"
    proof
      assume xy: "x |-- y"
      have start: "(?t \<longrightarrow>\<^sub>p ?t) |-- (x \<longrightarrow>\<^sub>p x)"
        by (rule M.derivable1_impp_refl)
      have a11: "((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x) |-- x"
        by (rule aux_minimun_rule11[OF BD MD])
      have to_y: "((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x) |-- y"
        by (rule B.derivable1_trans[OF a11 xy])
      have lifted: "(x \<longrightarrow>\<^sub>p x) |-- ?t"
        by (rule M.derivable1s_impp_intros[OF to_y])
      have goal: "(?t \<longrightarrow>\<^sub>p ?t) |-- ?t"
        by (rule B.derivable1_trans[OF start lifted])
      show "\<turnstile>\<^sub>p ?t" using goal unfolding P.provable_derivable1 .
    next
      assume pt: "\<turnstile>\<^sub>p ?t"
      have h: "(?t \<longrightarrow>\<^sub>p ?t) |-- ?t"
        using pt unfolding P.provable_derivable1 .
      show "x |-- y" by (rule aux_minimun_rule12[OF BD MD h])
    qed
  qed
qed

end

lemma Deduction2Equiv_bE:
  fixes logic_equiv (infix "--||--" 39)
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
    and BD: "BasicDeduction derivable1"
  shows "BasicLogicEquiv logic_equiv"
proof -
  interpret E: EquivDerivable1 derivable1 logic_equiv by fact
  interpret B: BasicDeduction derivable1 by fact
  show ?thesis
  proof
    show "\<And>x. (x --||-- x)"
      unfolding E.logic_equiv_derivable1 by (simp add: B.derivable1_refl)
    show "\<And>x y. (x --||-- y) \<Longrightarrow> (y --||-- x)"
      unfolding E.logic_equiv_derivable1 by blast
    show "\<And>x y z. (x --||-- y) \<Longrightarrow> (y --||-- z) \<Longrightarrow>
      (x --||-- z)"
      unfolding E.logic_equiv_derivable1 by (blast intro: B.derivable1_trans)
  qed
qed

context MinimumAxiomatization
begin

lemma provable_multi_imp_shrink:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))) \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y)))"
proof (induction xs)
  case Nil
  show ?case unfolding MinimumLanguage.multi_imp_def by (simp, rule aux_minimun_theorem04)
next
  case (Cons a xs)
  have lifted: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y)))) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))))"
    by (rule aux_minimun_rule01[OF Cons.IH])
  have switched: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y)))) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y)))))"
    by (rule provable_impp_arg_switch)
  have goal: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y)))) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))))"
    by (rule aux_minimun_rule02[where
      x="x \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y)))"
      and y="a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y)))"
      and z="a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))", OF switched lifted])
  from goal show ?case unfolding MinimumLanguage.multi_imp_def by simp
qed

lemma provable_multi_imp_arg_switch1:
  shows "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (multi_imp xs y)) \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y)))"
proof (induction xs)
  case Nil
  show ?case unfolding MinimumLanguage.multi_imp_def by (simp, rule provable_impp_refl)
next
  case (Cons a xs)
  have switched: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs y))) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs y))))"
    by (rule provable_impp_arg_switch)
  have lifted: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs y))) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))))"
    by (rule aux_minimun_rule01[OF Cons.IH])
  have goal: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs y))) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))))"
    by (rule aux_minimun_rule02[where
      x="x \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs y))"
      and y="a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs y))"
      and z="a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))", OF switched lifted])
  from goal show ?case unfolding MinimumLanguage.multi_imp_def by simp
qed

lemma provable_multi_imp_arg_switch2:
  shows "\<turnstile>\<^sub>p ((multi_imp xs (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs y)))"
proof (induction xs)
  case Nil
  show ?case unfolding MinimumLanguage.multi_imp_def by (simp, rule provable_impp_refl)
next
  case (Cons a xs)
  have lifted: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs y))))"
    by (rule aux_minimun_rule01[OF Cons.IH])
  have switched: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs y))) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs y))))"
    by (rule provable_impp_arg_switch)
  have goal: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs y))))"
    by (rule aux_minimun_rule02[where
      x="a \<longrightarrow>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))"
      and y="a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs y))"
      and z="x \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs y))", OF lifted switched])
  from goal show ?case unfolding MinimumLanguage.multi_imp_def by simp
qed

lemma provable_multi_imp_weaken:
  assumes xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
  shows "\<turnstile>\<^sub>p ((multi_imp xs x) \<longrightarrow>\<^sub>p (multi_imp xs y))"
proof (induction xs)
  case Nil
  show ?case using xy unfolding MinimumLanguage.multi_imp_def by simp
next
  case (Cons a xs)
  have "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (multi_imp xs x)) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs y)))"
    by (rule aux_minimun_rule01[OF Cons.IH])
  then show ?case unfolding MinimumLanguage.multi_imp_def by simp
qed

lemma provable_multi_imp_split:
  assumes members: "list_all (\<lambda>x. x \<in> \<Phi>1 \<union> \<Phi>2) xs"
    and p: "\<turnstile>\<^sub>p (multi_imp xs y)"
  shows "\<exists>xs1 xs2. list_all (\<lambda>x. x \<in> \<Phi>1) xs1 \<and>
    list_all (\<lambda>x. x \<in> \<Phi>2) xs2 \<and>
    (\<turnstile>\<^sub>p (multi_imp xs1 (multi_imp xs2 y)))"
  using members p
proof (induction xs arbitrary: y)
  case Nil
  have py: "\<turnstile>\<^sub>p y" using Nil.prems(2) unfolding MinimumLanguage.multi_imp_def by simp
  show ?case
    by (intro exI[of _ "[]"] exI[of _ "[]"]) (simp add: py MinimumLanguage.multi_imp_def)
next
  case (Cons x xs)
  have mem: "x \<in> \<Phi>1 \<or> x \<in> \<Phi>2" and tail:
      "list_all (\<lambda>a. a \<in> \<Phi>1 \<union> \<Phi>2) xs"
    using Cons.prems(1) by auto
  have p0: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs y))"
    using Cons.prems(2) unfolding MinimumLanguage.multi_imp_def by simp
  have p1: "\<turnstile>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y))"
    by (rule provables_modus_ponens[OF provable_multi_imp_arg_switch1 p0])
  from Cons.IH[OF tail p1] obtain xs1 xs2 where parts:
    "list_all (\<lambda>a. a \<in> \<Phi>1) xs1"
    "list_all (\<lambda>a. a \<in> \<Phi>2) xs2"
    "\<turnstile>\<^sub>p (multi_imp xs1 (multi_imp xs2 (x \<longrightarrow>\<^sub>p y)))"
    by blast
  have inner: "\<turnstile>\<^sub>p ((multi_imp xs2 (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs2 y)))"
    by (rule provable_multi_imp_arg_switch2)
  have lifted: "\<turnstile>\<^sub>p ((multi_imp xs1 (multi_imp xs2 (x \<longrightarrow>\<^sub>p y))) \<longrightarrow>\<^sub>p (multi_imp xs1 (x \<longrightarrow>\<^sub>p (multi_imp xs2 y))))"
    by (rule provable_multi_imp_weaken[OF inner])
  have arranged: "\<turnstile>\<^sub>p (multi_imp xs1 (x \<longrightarrow>\<^sub>p (multi_imp xs2 y)))"
    by (rule provables_modus_ponens[OF lifted parts(3)])
  from mem show ?case
  proof
    assume xin: "x \<in> \<Phi>1"
    have switch: "\<turnstile>\<^sub>p ((multi_imp xs1 (x \<longrightarrow>\<^sub>p (multi_imp xs2 y))) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs1 (multi_imp xs2 y))))"
      by (rule provable_multi_imp_arg_switch2)
    have goal: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (multi_imp xs1 (multi_imp xs2 y)))"
      by (rule provables_modus_ponens[OF switch arranged])
    show ?case
      apply (rule exI[where x="x # xs1"])
      apply (rule exI[where x=xs2])
      using xin parts goal unfolding MinimumLanguage.multi_imp_def by simp
  next
    assume xin: "x \<in> \<Phi>2"
    show ?case
      apply (rule exI[where x=xs1])
      apply (rule exI[where x="x # xs2"])
      using xin parts arranged unfolding MinimumLanguage.multi_imp_def by simp
  qed
qed

lemma provable_add_multi_imp_left_head:
  shows "\<turnstile>\<^sub>p ((multi_imp xs2 y) \<longrightarrow>\<^sub>p (multi_imp (xs1 @ xs2) y))"
proof (induction xs1)
  case Nil
  show ?case by (simp add: provable_impp_refl)
next
  case (Cons a xs1)
  have step: "\<turnstile>\<^sub>p ((multi_imp (xs1 @ xs2) y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp (xs1 @ xs2) y)))"
    by (rule provable_axiom1)
  have goal: "\<turnstile>\<^sub>p ((multi_imp xs2 y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp (xs1 @ xs2) y)))"
    by (rule aux_minimun_rule02[where x="multi_imp xs2 y"
      and y="multi_imp (xs1 @ xs2) y"
      and z="a \<longrightarrow>\<^sub>p (multi_imp (xs1 @ xs2) y)", OF Cons.IH step])
  from goal show ?case unfolding MinimumLanguage.multi_imp_def by simp
qed

lemma provable_add_multi_imp_left_tail:
  shows "\<turnstile>\<^sub>p ((multi_imp xs1 y) \<longrightarrow>\<^sub>p (multi_imp (xs1 @ xs2) y))"
proof (induction xs1)
  case Nil
  have h: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (multi_imp xs2 y))"
  proof (induction xs2)
    case Nil
    show ?case unfolding MinimumLanguage.multi_imp_def by (simp, rule provable_impp_refl)
  next
    case (Cons b bs)
    have ax: "\<turnstile>\<^sub>p ((multi_imp bs y) \<longrightarrow>\<^sub>p (b \<longrightarrow>\<^sub>p (multi_imp bs y)))"
      by (rule provable_axiom1)
    have step: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (b \<longrightarrow>\<^sub>p (multi_imp bs y)))"
      by (rule aux_minimun_rule02[OF Cons.IH ax])
    from step show ?case unfolding MinimumLanguage.multi_imp_def by simp
  qed
  show ?case using h unfolding MinimumLanguage.multi_imp_def by simp
next
  case (Cons a xs1)
  have h: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (multi_imp xs1 y)) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp (xs1 @ xs2) y)))"
    by (rule aux_minimun_rule01[OF Cons.IH])
  from h show ?case unfolding MinimumLanguage.multi_imp_def by simp
qed

lemma isabelle_provable_impp_lift2:
  assumes xyz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
  shows "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p z)))"
proof -
  have h1: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)))"
    by (rule aux_minimun_rule01[OF xyz])
  have h00: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p z)))"
    by (rule aux_minimun_theorem00)
  have h2: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p z))))"
    by (rule aux_minimun_rule01[OF h00])
  have h3: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p z))))"
    by (rule aux_minimun_rule02[OF h1 h2])
  have sw: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p z))))"
    by (rule provable_impp_arg_switch)
  have h4: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p z))))"
    by (rule aux_minimun_rule02[OF h3 sw])
  have contract: "\<turnstile>\<^sub>p (((a \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p z)))"
    by (rule aux_minimun_rule01[OF aux_minimun_theorem04])
  show ?thesis by (rule aux_minimun_rule02[OF h4 contract])
qed

lemma provable_multi_imp_modus_ponens:
  shows "\<turnstile>\<^sub>p ((multi_imp xs y) \<longrightarrow>\<^sub>p ((multi_imp xs (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p (multi_imp xs z)))"
proof (induction xs)
  case Nil
  show ?case unfolding MinimumLanguage.multi_imp_def by (simp, rule aux_minimun_theorem02)
next
  case (Cons a xs)
  have h: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (multi_imp xs y)) \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p (multi_imp xs (y \<longrightarrow>\<^sub>p z))) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p (multi_imp xs z))))"
    by (rule isabelle_provable_impp_lift2[OF Cons.IH])
  from h show ?case unfolding MinimumLanguage.multi_imp_def by simp
qed

end

context
  fixes derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool"
    and impp :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> 'e expr"
    and provable :: "'e expr \<Rightarrow> bool"
  assumes DP: "DerivableFromProvable impp provable derivable"
begin
notation derivable (infix "|---" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation Language: MinimumLanguage impp .
interpretation DP: DerivableFromProvable impp provable derivable by fact

lemma Axiomatization2SequentCalculus_GammaPD:
  shows "ProvableFromDerivable provable derivable"
proof -
  show ?thesis
  proof
    fix x
    show "(\<turnstile>\<^sub>p x) \<longleftrightarrow> (empty_context |--- x)"
    proof
      assume px: "\<turnstile>\<^sub>p x"
      have rhs: "\<exists>xs. list_all (\<lambda>a. a \<in> empty_context) xs \<and>
          (\<turnstile>\<^sub>p (Language.multi_imp xs x))"
        by (rule exI[where x="[]"]) (simp add: px MinimumLanguage.multi_imp_def)
      show "empty_context |--- x"
        by (rule iffD2[OF DP.derivable_provable[of empty_context x] rhs])
    next
      assume dx: "empty_context |--- x"
      from dx obtain xs where
        all: "list_all (\<lambda>a. a \<in> empty_context) xs" and p: "\<turnstile>\<^sub>p (Language.multi_imp xs x)"
        unfolding DP.derivable_provable by blast
      have "xs = []" using all by (cases xs) (auto simp: empty_context_def)
      with p show "\<turnstile>\<^sub>p x" unfolding MinimumLanguage.multi_imp_def by simp
    qed
  qed
qed

lemma Axiomatization2SequentCalculus_fwSC:
  shows "FiniteWitnessedSequentCalculus derivable"
proof -
  show ?thesis
  proof
    fix \<Phi> y
    assume d: "\<Phi> |--- y"
    from d obtain xs where xs:
      "list_all (\<lambda>x. x \<in> \<Phi>) xs" "\<turnstile>\<^sub>p (Language.multi_imp xs y)"
      unfolding DP.derivable_provable by blast
    have self: "list_all (\<lambda>x. x \<in> set xs) xs"
      by (simp add: list_all_iff)
    have rhs_set: "\<exists>ys. list_all (\<lambda>x. x \<in> set xs) ys \<and>
        (\<turnstile>\<^sub>p (Language.multi_imp ys y))"
      by (rule exI[where x=xs]) (rule conjI[OF self xs(2)])
    have dset: "(set xs) |--- y"
      by (rule iffD2[OF DP.derivable_provable[of "set xs" y] rhs_set])
    show "\<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and> ((set xs) |--- y)"
      by (rule exI[where x=xs]) (rule conjI[OF xs(1) dset])
  qed
qed

context
  assumes AX: "MinimumAxiomatization impp provable"
begin
interpretation A: MinimumAxiomatization impp provable by fact

lemma Axiomatization2SequentCalculus_minSC:
  shows "MinimumSequentCalculus impp derivable"
proof -
  have singleton_right:
    "list_all (\<lambda>a. a \<in> {x}) xs \<Longrightarrow>
      (\<turnstile>\<^sub>p ((Language.multi_imp xs y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)))"
    for xs x y
  proof (induction xs)
    case Nil
    show ?case unfolding MinimumLanguage.multi_imp_def by (simp, rule MinimumAxiomatization.provable_axiom1[OF AX])
  next
    case (Cons a xs)
    have ax: "a = x" and tail: "list_all (\<lambda>a. a \<in> {x}) xs"
      using Cons.prems by auto
    have ih: "\<turnstile>\<^sub>p ((Language.multi_imp xs y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (rule Cons.IH[OF tail])
    have lifted: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (Language.multi_imp xs y)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)))"
      by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX ih])
    have contracted: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (rule MinimumAxiomatization.aux_minimun_theorem04[OF AX])
    have result: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (Language.multi_imp xs y)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX lifted contracted])
    from result ax show ?case unfolding MinimumLanguage.multi_imp_def by simp
  qed
  show ?thesis
  proof
    fix \<Phi> x y
    assume dx: "\<Phi> |--- x" and dxy: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
    from dx obtain xs1 where xs1:
      "list_all (\<lambda>a. a \<in> \<Phi>) xs1" "\<turnstile>\<^sub>p (Language.multi_imp xs1 x)"
      unfolding DP.derivable_provable by blast
    from dxy obtain xs2 where xs2:
      "list_all (\<lambda>a. a \<in> \<Phi>) xs2"
      "\<turnstile>\<^sub>p (Language.multi_imp xs2 (x \<longrightarrow>\<^sub>p y))"
      unfolding DP.derivable_provable by blast
    have left: "\<turnstile>\<^sub>p (Language.multi_imp (xs1 @ xs2) x)"
      by (rule A.provables_modus_ponens[OF MinimumAxiomatization.provable_add_multi_imp_left_tail[OF AX] xs1(2)])
    have right: "\<turnstile>\<^sub>p (Language.multi_imp (xs1 @ xs2) (x \<longrightarrow>\<^sub>p y))"
      by (rule A.provables_modus_ponens[OF MinimumAxiomatization.provable_add_multi_imp_left_head[OF AX] xs2(2)])
    have mp: "\<turnstile>\<^sub>p ((Language.multi_imp (xs1 @ xs2) x) \<longrightarrow>\<^sub>p ((Language.multi_imp (xs1 @ xs2) (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p (Language.multi_imp (xs1 @ xs2) y)))"
      by (rule MinimumAxiomatization.provable_multi_imp_modus_ponens[OF AX])
    have mid: "\<turnstile>\<^sub>p ((Language.multi_imp (xs1 @ xs2) (x \<longrightarrow>\<^sub>p y)) \<longrightarrow>\<^sub>p (Language.multi_imp (xs1 @ xs2) y))"
      by (rule A.provables_modus_ponens[OF mp left])
    have py: "\<turnstile>\<^sub>p (Language.multi_imp (xs1 @ xs2) y)"
      by (rule A.provables_modus_ponens[OF mid right])
    have all: "list_all (\<lambda>a. a \<in> \<Phi>) (xs1 @ xs2)"
      by (simp add: xs1(1) xs2(1))
    have rhs_y: "\<exists>xs. list_all (\<lambda>a. a \<in> \<Phi>) xs \<and>
        (\<turnstile>\<^sub>p (Language.multi_imp xs y))"
      by (rule exI[where x="xs1 @ xs2"]) (rule conjI[OF all py])
    show "\<Phi> |--- y"
      by (rule iffD2[OF DP.derivable_provable[of \<Phi> y] rhs_y])
  next
    fix \<Phi> x y
    assume d: "(insert x \<Phi>) |--- y"
    from d obtain xs where xs:
      "list_all (\<lambda>a. a \<in> insert x \<Phi>) xs" "\<turnstile>\<^sub>p (Language.multi_imp xs y)"
      unfolding DP.derivable_provable by blast
    have union: "insert x \<Phi> = \<Phi> \<union> {x}" by auto
    have all_union: "list_all (\<lambda>a. a \<in> \<Phi> \<union> {x}) xs"
      using xs(1) unfolding union .
    from MinimumAxiomatization.provable_multi_imp_split[OF AX all_union xs(2)] obtain xs1 xs2 where parts:
      "list_all (\<lambda>a. a \<in> \<Phi>) xs1"
      "list_all (\<lambda>a. a \<in> {x}) xs2"
      "\<turnstile>\<^sub>p (Language.multi_imp xs1 (Language.multi_imp xs2 y))" by auto
    have single: "\<turnstile>\<^sub>p ((Language.multi_imp xs2 y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (rule singleton_right[OF parts(2)])
    have lifted: "\<turnstile>\<^sub>p ((Language.multi_imp xs1 (Language.multi_imp xs2 y)) \<longrightarrow>\<^sub>p (Language.multi_imp xs1 (x \<longrightarrow>\<^sub>p y)))"
      by (rule MinimumAxiomatization.provable_multi_imp_weaken[OF AX single])
    have p: "\<turnstile>\<^sub>p (Language.multi_imp xs1 (x \<longrightarrow>\<^sub>p y))"
      by (rule A.provables_modus_ponens[OF lifted parts(3)])
    have rhs_imp: "\<exists>zs. list_all (\<lambda>a. a \<in> \<Phi>) zs \<and>
        (\<turnstile>\<^sub>p (Language.multi_imp zs (x \<longrightarrow>\<^sub>p y)))"
      by (rule exI[where x=xs1]) (rule conjI[OF parts(1) p])
    show "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
      by (rule iffD2[OF DP.derivable_provable[of \<Phi> "x \<longrightarrow>\<^sub>p y"] rhs_imp])
  qed
qed

lemma Axiomatization2SequentCalculus_bSC:
  shows "BasicSequentCalculus derivable"
proof -
  have W: "Derivable.DeductionWeaken derivable"
    unfolding Derivable.DeductionWeaken_def DP.derivable_provable list_all_iff
    by blast
  have F: "Derivable.DerivableFiniteWitnessed derivable"
    using FiniteWitnessedSequentCalculus.derivable_finite_witnessed
      [OF Axiomatization2SequentCalculus_fwSC]
    unfolding Derivable.DerivableFiniteWitnessed_def by blast
  have CF: "Derivable.ContextualDerivableFiniteWitnessed derivable"
    by (rule Derivable.DeductionWeaken_DerivableFiniteWitnessed_2_ContextualDerivableFiniteWitnessed[OF W F])
  interpret M: MinimumSequentCalculus impp derivable
    by (rule Axiomatization2SequentCalculus_minSC)
  have I: "DeductionImpIntro derivable impp"
    unfolding DeductionImpIntro_def
    by (blast intro: M.derivables_impp_intros)
  have MP: "DeductionMP derivable impp"
    unfolding DeductionMP_def
    by (blast intro: M.derivables_modus_ponens)
  have S1: "Derivable.DeductionSubst1 derivable"
    by (rule DeductionImpIntro_DeductionMP_2_DeductionSubst1[OF I MP])
  have S: "Derivable.DeductionSubst derivable"
    by (rule Derivable.DeductionWeaken_ContextualDerivableFiniteWitnessed_DeductionSubst1_2_DeductionSubst[OF W CF S1])
  show ?thesis
  proof
    show "\<And>\<Phi> \<Psi> y. \<Phi> \<subseteq> \<Psi> \<Longrightarrow> (\<Phi> |--- y) \<Longrightarrow> (\<Psi> |--- y)"
      using W unfolding Derivable.DeductionWeaken_def by blast
    show "\<And>\<Phi> x. x \<in> \<Phi> \<Longrightarrow> (\<Phi> |--- x)"
    proof -
      fix \<Phi> :: "'e logic_context" and x :: "'e expr"
      assume xin: "x \<in> \<Phi>"
      have p: "\<turnstile>\<^sub>p (Language.multi_imp [x] x)"
        using MinimumAxiomatization.provable_impp_refl[OF AX] unfolding MinimumLanguage.multi_imp_def by simp
      show "\<Phi> |--- x"
        unfolding DP.derivable_provable
        by (rule exI[where x="[x]"]) (simp add: xin p)
    qed
    show "\<And>\<Phi> \<Psi> y. (\<And>x. x \<in> \<Psi> \<Longrightarrow> (\<Phi> |--- x)) \<Longrightarrow>
      ((\<Phi> \<union> \<Psi>) |--- y) \<Longrightarrow> (\<Phi> |--- y)"
      using S unfolding Derivable.DeductionSubst_def by blast
  qed
qed

end

end

context
  fixes derivable
  assumes B: "BasicSequentCalculus derivable"
begin
notation derivable (infix "|---" 40)

interpretation B: BasicSequentCalculus derivable by fact

lemma derivables_weaken0:
  fixes provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes PD: "ProvableFromDerivable provable derivable"
    and p: "\<turnstile>\<^sub>p y"
  shows "\<Phi> |--- y"
proof -
  interpret PD: ProvableFromDerivable provable derivable by fact
  have empty: "empty_context |--- y" using p PD.provable_derivable by blast
  have subset: "empty_context \<subseteq> \<Phi>" by (simp add: empty_context_def)
  show ?thesis by (rule B.deduction_weaken[OF subset empty])
qed

context
  fixes impp
  assumes M: "MinimumSequentCalculus impp derivable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)

interpretation M: MinimumSequentCalculus impp derivable by fact

lemma derivables_impp_elim:
  assumes h: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
  shows "(insert x \<Phi>) |--- y"
proof -
  have dx: "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
  have di: "(insert x \<Phi>) |--- (x \<longrightarrow>\<^sub>p y)"
    by (rule B.deduction_weaken[OF _ h]) auto
  show ?thesis by (rule M.derivables_modus_ponens[OF dx di])
qed

lemma derivables_impp_theorem:
  shows "((insert x \<Phi>) |--- y) \<longleftrightarrow> (\<Phi> |--- (x \<longrightarrow>\<^sub>p y))"
proof
  assume "(insert x \<Phi>) |--- y"
  then show "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)" by (rule M.derivables_impp_intros)
next
  assume "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
  then show "(insert x \<Phi>) |--- y"
    by (rule derivables_impp_elim)
qed

theorem derivables_multi_impp_theorem:
  shows "((\<Phi> \<union> set xs) |--- y) \<longleftrightarrow>
    (\<Phi> |--- MinimumLanguage.multi_imp impp xs y)"
proof (induction xs arbitrary: \<Phi> y rule: rev_induct)
  case Nil
  then show ?case by (simp add: MinimumLanguage.multi_imp_def)
next
  case (snoc a xs)
  have intro: "((insert a (\<Phi> \<union> set xs)) |--- y) \<longleftrightarrow>
      ((\<Phi> \<union> set xs) |--- (a \<longrightarrow>\<^sub>p y))"
    by (rule derivables_impp_theorem)
  have rest: "((\<Phi> \<union> set xs) |--- (a \<longrightarrow>\<^sub>p y)) \<longleftrightarrow>
      (\<Phi> |--- MinimumLanguage.multi_imp impp xs (a \<longrightarrow>\<^sub>p y))"
    by (rule snoc.IH)
  show ?case
    using intro rest
    by (simp add: MinimumLanguage.multi_imp_def Un_commute Un_left_commute Un_assoc)
qed

lemma derivable_impp_refl:
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p x)"
proof -
  have "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
  then show ?thesis using derivables_impp_theorem by blast
qed

lemma derivables_impp_intros_l:
  assumes hx: "\<Phi> |--- x"
  shows "\<Phi> |--- (y \<longrightarrow>\<^sub>p x)"
proof -
  have "(insert y \<Phi>) |--- x" by (rule B.deduction_weaken[OF _ hx]) auto
  then show ?thesis using derivables_impp_theorem by blast
qed

lemma derivable_axiom1:
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
proof -
  have dx: "(insert y (insert x \<Phi>)) |--- x"
    by (rule B.derivable_assum) simp
  have one: "(insert x \<Phi>) |--- (y \<longrightarrow>\<^sub>p x)"
    using derivables_impp_theorem[ of y "insert x \<Phi>" x] dx by blast
  show ?thesis using derivables_impp_theorem[ of x \<Phi> "y \<longrightarrow>\<^sub>p x"] one by blast
qed

lemma derivable_axiom2:
  shows "\<Phi> |--- ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
proof -
  let ?A = "x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)"
  let ?B = "x \<longrightarrow>\<^sub>p y"
  let ?C = "insert x (insert ?B (insert ?A \<Phi>))"
  have dA: "?C |--- ?A" by (rule B.derivable_assum) simp
  have dB: "?C |--- ?B" by (rule B.derivable_assum) simp
  have dx: "?C |--- x" by (rule B.derivable_assum) simp
  have dyz: "?C |--- (y \<longrightarrow>\<^sub>p z)" by (rule M.derivables_modus_ponens[OF dx dA])
  have dy: "?C |--- y" by (rule M.derivables_modus_ponens[OF dx dB])
  have dz: "?C |--- z" by (rule M.derivables_modus_ponens[OF dy dyz])
  have i1: "(insert ?B (insert ?A \<Phi>)) |--- (x \<longrightarrow>\<^sub>p z)"
    using M.derivables_impp_intros[OF dz] by simp
  have i2: "(insert ?A \<Phi>) |--- (?B \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
    using M.derivables_impp_intros[OF i1] by simp
  have i3: "\<Phi> |--- (?A \<longrightarrow>\<^sub>p (?B \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
    using M.derivables_impp_intros[OF i2] by simp
  show ?thesis by (rule i3)
qed

lemma derivable_modus_ponens:
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y))"
proof -
  let ?C = "insert (x \<longrightarrow>\<^sub>p y) (insert x \<Phi>)"
  have dx: "?C |--- x" by (rule B.derivable_assum) simp
  have di: "?C |--- (x \<longrightarrow>\<^sub>p y)" by (rule B.derivable_assum) simp
  have dy: "?C |--- y" by (rule M.derivables_modus_ponens[OF dx di])
  have i1: "(insert x \<Phi>) |--- ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y)"
    using M.derivables_impp_intros[OF dy] by simp
  have i2: "\<Phi> |--- (x \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y))"
    using M.derivables_impp_intros[OF i1] by simp
  show ?thesis by (rule i2)
qed

lemma derivables_impp_trans:
  assumes xy: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)" and yz: "\<Phi> |--- (y \<longrightarrow>\<^sub>p z)"
  shows "\<Phi> |--- (x \<longrightarrow>\<^sub>p z)"
proof -
  have dx: "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
  have dxy: "(insert x \<Phi>) |--- (x \<longrightarrow>\<^sub>p y)"
    by (rule B.deduction_weaken[OF _ xy]) auto
  have dy: "(insert x \<Phi>) |--- y" by (rule M.derivables_modus_ponens[OF dx dxy])
  have dyz: "(insert x \<Phi>) |--- (y \<longrightarrow>\<^sub>p z)"
    by (rule B.deduction_weaken[OF _ yz]) auto
  have dz: "(insert x \<Phi>) |--- z" by (rule M.derivables_modus_ponens[OF dy dyz])
  show ?thesis by (rule M.derivables_impp_intros[OF dz])
qed

lemma derivables_impp_arg_switch:
  assumes h: "\<Phi> |--- (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
  shows "\<Phi> |--- (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
proof -
  let ?C = "insert x (insert y \<Phi>)"
  have dx: "?C |--- x" by (rule B.derivable_assum) simp
  have dy: "?C |--- y" by (rule B.derivable_assum) simp
  have dh: "?C |--- (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z))"
    by (rule B.deduction_weaken[OF _ h]) auto
  have dyz: "?C |--- (y \<longrightarrow>\<^sub>p z)" by (rule M.derivables_modus_ponens[OF dx dh])
  have dz: "?C |--- z" by (rule M.derivables_modus_ponens[OF dy dyz])
  have i1: "(insert y \<Phi>) |--- (x \<longrightarrow>\<^sub>p z)"
    using M.derivables_impp_intros[OF dz] by simp
  have i2: "\<Phi> |--- (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
    using M.derivables_impp_intros[OF i1] by simp
  show ?thesis by (rule i2)
qed

end

end

lemma provable_derivable_right:
  fixes derivable1 (infix "|--" 40)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes DP: "Derivable1FromProvable impp provable derivable1"
    and AX: "MinimumAxiomatization impp provable"
    and px: "\<turnstile>\<^sub>p x"
  shows "y |-- x"
proof -
  interpret DP: Derivable1FromProvable impp provable derivable1 by fact
  have "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.aux_minimun_rule00[OF AX px])
  then show ?thesis using DP.derivable1_provable by blast
qed

context
  fixes derivable impp provable
  assumes PD: "ProvableFromDerivable provable derivable"
    and B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
begin
notation derivable (infix "|---" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation PD: ProvableFromDerivable provable derivable by fact
interpretation M: MinimumSequentCalculus impp derivable by fact
interpretation B: BasicSequentCalculus derivable by fact

theorem SequentCalculus2Axiomatization_minAX:
  shows "MinimumAxiomatization impp provable"
proof -
  show ?thesis
  proof
    fix x y
    assume pxy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and px: "\<turnstile>\<^sub>p x"
    have dxy: "empty_context |--- (x \<longrightarrow>\<^sub>p y)" using pxy PD.provable_derivable by blast
    have dx: "empty_context |--- x" using px PD.provable_derivable by blast
    have "empty_context |--- y" by (rule M.derivables_modus_ponens[OF dx dxy])
    then show "\<turnstile>\<^sub>p y" using PD.provable_derivable by blast
  next
    fix x y
    have "empty_context |--- (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
      by (rule derivable_axiom1[OF B M])
    then show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))" using PD.provable_derivable by blast
  next
    fix x y z
    have "empty_context |--- ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
      by (rule derivable_axiom2[OF B M])
    then show "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
      using PD.provable_derivable by blast
  qed
qed

theorem SequentCalculus2Axiomatization_GammaDP:
  assumes FW: "FiniteWitnessedSequentCalculus derivable"
  shows "DerivableFromProvable impp provable derivable"
proof -
  interpret FW: FiniteWitnessedSequentCalculus derivable by fact
  show ?thesis
  proof
    fix \<Phi> y
    show "(\<Phi> |--- y) \<longleftrightarrow>
      (\<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and>
        (\<turnstile>\<^sub>p (MinimumLanguage.multi_imp impp xs y)))"
    proof
      assume d: "\<Phi> |--- y"
      obtain xs where inside: "list_all (\<lambda>x. x \<in> \<Phi>) xs"
        and dxs: "(set xs) |--- y"
        using FW.derivable_finite_witnessed[OF d] by blast
      have dm: "empty_context |--- (MinimumLanguage.multi_imp impp xs y)"
        using derivables_multi_impp_theorem[OF B M, of empty_context xs y] dxs
        by (simp add: empty_context_def)
      have pm: "\<turnstile>\<^sub>p (MinimumLanguage.multi_imp impp xs y)"
        using dm PD.provable_derivable by blast
      show "\<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and>
        (\<turnstile>\<^sub>p (MinimumLanguage.multi_imp impp xs y))" using inside pm by blast
    next
      assume "\<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and>
        (\<turnstile>\<^sub>p (MinimumLanguage.multi_imp impp xs y))"
      then obtain xs where inside: "list_all (\<lambda>x. x \<in> \<Phi>) xs"
        and pm: "\<turnstile>\<^sub>p (MinimumLanguage.multi_imp impp xs y)" by blast
      have dm: "empty_context |--- (MinimumLanguage.multi_imp impp xs y)"
        using pm PD.provable_derivable by blast
      have dxs: "(set xs) |--- y"
        using derivables_multi_impp_theorem[OF B M, of empty_context xs y] dm
        by (simp add: empty_context_def)
      have subset: "set xs \<subseteq> \<Phi>" using inside by (induction xs) auto
      show "\<Phi> |--- y" by (rule B.deduction_weaken[OF subset dxs])
    qed
  qed
qed

end

context
  fixes derivable1 impp provable
  assumes DP: "Derivable1FromProvable impp provable derivable1"
begin
interpretation DP: Derivable1FromProvable impp provable derivable1 by fact

lemma Axiomatization2Deduction_GammaED1:
  assumes EP: "EquivProvable impp provable logic_equiv"
  shows "EquivDerivable1 derivable1 logic_equiv"
proof -
  interpret EP: EquivProvable impp provable logic_equiv by fact
  show ?thesis
    by unfold_locales
      (simp add: EP.logic_equiv_provable DP.derivable1_provable)
qed

lemma Deduction2Axiomatization_GammaEP:
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
  shows "EquivProvable impp provable logic_equiv"
proof -
  interpret ED: EquivDerivable1 derivable1 logic_equiv by fact
  show ?thesis
    by unfold_locales
      (simp add: ED.logic_equiv_derivable1 DP.derivable1_provable)
qed

end

locale MinimumProvable_Operations = MinimumLanguage impp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"

begin

definition Provable2Derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" where
  "Provable2Derivable \<Phi> y \<longleftrightarrow>
    (\<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and> (\<turnstile>\<^sub>p (multi_imp xs y)))"

lemma Provable2Derivable_Normal:
  "DerivableFromProvable impp provable Provable2Derivable"
  unfolding Provable2Derivable_def by unfold_locales simp

end

context Derivable
begin

definition Derivable2Provable :: "'e expr \<Rightarrow> bool" where
  "Derivable2Provable x \<longleftrightarrow>empty_context |--- x"

lemma Derivable2Provable_Normal:
  "ProvableFromDerivable Derivable2Provable derivable"
  unfolding Derivable2Provable_def by unfold_locales simp

end

context MinimumProvable_Operations
begin

definition Provable2Derivable1 :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool" where
  "Provable2Derivable1 x y \<longleftrightarrow>\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"

lemma Provable2Derivable1_Normal:
  "Derivable1FromProvable impp provable Provable2Derivable1"
  unfolding Provable2Derivable1_def by unfold_locales simp


definition Provable2Equiv :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool" where
  "Provable2Equiv x y \<longleftrightarrow>
    (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<and> (\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x))"

lemma Provable2Equiv_Normal:
  "EquivProvable impp provable Provable2Equiv"
  unfolding Provable2Equiv_def by unfold_locales simp

end

context Derivable1
begin

definition Derivable12Equiv :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool" where
  "Derivable12Equiv x y \<longleftrightarrow>
    (x |-- y) \<and> (y |-- x)"

lemma Derivable12Equiv_Normal:
  "EquivDerivable1 derivable1 Derivable12Equiv"
  unfolding Derivable12Equiv_def by unfold_locales simp

end

locale MinimumDerivable1_Operations = MinimumLanguage impp + Derivable1 derivable1
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool"

context MinimumDerivable1_Operations
begin

definition Derivable12Provable :: "'e expr \<Rightarrow> bool" where
  "Derivable12Provable x \<longleftrightarrow>(x \<longrightarrow>\<^sub>p x) |-- x"

lemma Derivable12Provable_Normal:
  "ProvableFromDerivable1 impp Derivable12Provable derivable1"
  unfolding Derivable12Provable_def by unfold_locales simp

end

end
