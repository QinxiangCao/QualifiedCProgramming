theory Interface
  imports
    "../../lib/PTree"
    "../../lib/Relation_ext"
    "../../GeneralLogic/Base"
    "../../GeneralLogic/ProofTheory/BasicSequentCalculus"
    "../../GeneralLogic/ProofTheory/BasicDeduction"
    "../../GeneralLogic/ProofTheory/TheoryOfSequentCalculus"
    "../../GeneralLogic/ProofTheory/BasicLogicEquiv"
    "../../GeneralLogic/ShallowEmbedded/ModelLanguage"
    "../../GeneralLogic/ShallowEmbedded/PredicateAsLang"
    "../../MinimumLogic/Syntax"
    "../../MinimumLogic/ProofTheory/Minimum"
    "../../MinimumLogic/ProofTheory/RewriteClass"
    "../../MinimumLogic/ProofTheory/TheoryOfJudgement"
    "../../MinimumLogic/ShallowEmbedded/ModelLanguageMinimumLogic"
    "../../PropositionalLogic/PropositionalSyntax"
    "../../PropositionalLogic/ProofTheory/Intuitionistic"
    "../../PropositionalLogic/ProofTheory/DeMorgan"
    "../../PropositionalLogic/ProofTheory/GodelDummett"
    "../../PropositionalLogic/ProofTheory/Classical"
    "../../PropositionalLogic/ProofTheory/PropositionalRewriteClass"
    "../../PropositionalLogic/ProofTheory/PropositionalProofTheoryPatterns"
    "../../PropositionalLogic/ProofTheory/TheoryOfIteratedConnectives"
    "../../PropositionalLogic/ProofTheory/TheoryOfClassicalAxioms"
    "../../PropositionalLogic/ProofTheory/TheoryOfPropositionalConnectives"
    "../../PropositionalLogic/ShallowEmbedded/ModelLanguagePropositionalLogic"
    "../../MetaLogicInj/MetaLogicInjSyntax"
    "../../MetaLogicInj/ProofTheory/ProofRules"
    "../../MetaLogicInj/ShallowEmbedded/ModelLanguageMetaLogic"
    "../../SeparationLogic/SeparationLogicSyntax"
    "../../SeparationLogic/Model/SeparationAlgebra"
    "../../SeparationLogic/ProofTheory/SeparationLogic"
    "../../SeparationLogic/ProofTheory/SeparationRewriteClass"
    "../../SeparationLogic/ProofTheory/DerivedRules"
    "../../SeparationLogic/ProofTheory/TheoryOfCancel"
    "../../SeparationLogic/ProofTheory/TheoryOfSeparationAxioms"
    "../../SeparationLogic/ProofTheory/IterSepcon"
    "../../SeparationLogic/ProofTheory/Corable"
    "../../SeparationLogic/ProofTheory/Deduction"
    "../../SeparationLogic/ShallowEmbedded/ModelLanguageSeparationLogic"
    "../../ShallowQuantifierLogic/ModelConstrEX"
    "../../ShallowQuantifierLogic/ModelConstrALL"
    "../../ShallowQuantifierLogic/ShallowQuantifierSyntax"
    "../../ShallowQuantifierLogic/ProofTheory"
    "../../SeparationLogic/ShallowEmbedded/PredicateSeparationLogic"
begin

text \<open>
  Rocq: Rocq/unifysl/LogicGenerator/demo932/Interface.v
  Rocq SHA-256: C4A1BF38812DE9D3DD9A21D57481D0590BAEE8EA61A29C4394B4168468173E96
  Lean: Lean/unifysl/Unifysl/LogicGenerator/demo932/Interface.lean
  Lean SHA-256: 227639FFAB51017A708EA838BEECF5BFD0964B6B17D793A0248A559BA2579FF2

  LogicTheoremSig adds no assumptions to PrimitiveRuleSig.  Its source fields
  are exported below as proved theorems in source order.  This is the Isabelle
  counterpart of a Rocq module satisfying the signature, not an axiomatized
  copy of that signature.
\<close>

named_theorems demo932_instances

locale LanguageSig =
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"

locale DerivedNamesSig = LanguageSig join is_unit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
begin

definition sepcon :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "sepcon x y = {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> x \<and> m2 \<in> y}"

definition wand :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "wand x y = {m. \<forall>m1 m2. join m m1 m2 \<longrightarrow> m1 \<in> x \<longrightarrow> m2 \<in> y}"

definition orp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "orp x y = {m. m \<in> x \<or> m \<in> y}"

definition andp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "andp x y = {m. m \<in> x \<and> m \<in> y}"

definition impp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "impp x y = {m. m \<in> x \<longrightarrow> m \<in> y}"

definition exp :: "('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L" where
  "exp x = {m. \<exists>a. m \<in> x a}"

definition allp :: "('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L" where
  "allp x = {m. \<forall>a. m \<in> x a}"

definition emp :: "'m Model_L" where
  "emp = {m. is_unit m}"

definition coq_prop :: "bool \<Rightarrow> 'm Model_L" where
  "coq_prop P = {m. P}"

definition truep :: "'m Model_L" where
  "truep = UNIV"

notation sepcon (infixl "\<star>\<^sub>p" 65)
notation wand (infixr "-\<star>\<^sub>p" 55)
notation andp (infixl "&&" 65)
notation orp (infixl "||" 60)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation truep ("TT")

definition multi_imp :: "'m Model_L list \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "multi_imp xs y = foldr (\<longrightarrow>\<^sub>p) xs y"

definition iter_sepcon :: "'m Model_L list \<Rightarrow> 'm Model_L" where
  "iter_sepcon xs = foldl (\<star>\<^sub>p) emp xs"

definition iffp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "iffp x y = (x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x)"

notation iffp (infix "<-->" 50)

definition derivable1 :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool" where
  "derivable1 x y \<longleftrightarrow> (\<forall>m. m \<in> x \<longrightarrow> m \<in> y)"

notation derivable1 (infix "|--" 40)

definition provable :: "'m Model_L \<Rightarrow> bool" where
  "provable x \<longleftrightarrow> (x \<longrightarrow>\<^sub>p x) |-- x"

notation provable ("\<turnstile>\<^sub>p _" [40] 40)

definition logic_equiv :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool" where
  "logic_equiv x y \<longleftrightarrow> x |-- y \<and> y |-- x"

notation logic_equiv (infix "--||--" 39)

end

type_synonym 'm tree_pos = "('m Model_L) TheoryOfCancel.tree_pos"

locale PrimitiveRuleSig = DerivedNamesSig join is_unit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool" +
  assumes unit_join:
      "\<And>n. \<exists>u. is_unit u \<and> join n u n"
    and unit_spec:
      "\<And>n m u. is_unit u \<Longrightarrow> join n u m \<Longrightarrow> n = m"
    and join_comm:
      "\<And>m1 m2 m. join m1 m2 m \<Longrightarrow> join m2 m1 m"
    and join_assoc:
      "\<And>mx my mz mxy mxyz. join mx my mxy \<Longrightarrow> join mxy mz mxyz \<Longrightarrow>
        \<exists>myz. join my mz myz \<and> join mx myz mxyz"

locale LogicTheoremSig = PrimitiveRuleSig join is_unit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"

context LogicTheoremSig
begin

unbundle unifysl_relation_syntax

lemma derivable1s_coq_prop_r:
  "P \<Longrightarrow> x |-- \<lceil>P\<rceil>\<^sub>p"
  unfolding derivable1_def coq_prop_def by blast

lemma derivable1s_coq_prop_l:
  "(P \<Longrightarrow> TT |-- x) \<Longrightarrow> \<lceil>P\<rceil>\<^sub>p |-- x"
  unfolding derivable1_def coq_prop_def truep_def by blast

lemma derivable1_iter_sepcon_l:
  "iter_sepcon xs |-- foldl (\<star>\<^sub>p) emp xs"
  unfolding derivable1_def iter_sepcon_def by blast

lemma derivable1_iter_sepcon_r:
  "foldl (\<star>\<^sub>p) emp xs |-- iter_sepcon xs"
  unfolding derivable1_def iter_sepcon_def by blast

lemma derivable1s_allp_r:
  "(\<And>x. P |-- Q x) \<Longrightarrow> P |-- allp Q"
  unfolding derivable1_def allp_def by blast

lemma derivable1s_allp_l:
  "P x |-- Q \<Longrightarrow> allp P |-- Q"
  unfolding derivable1_def allp_def by blast

lemma derivable1s_exp_r:
  "P |-- Q x \<Longrightarrow> P |-- exp Q"
  unfolding derivable1_def exp_def by blast

lemma derivable1s_exp_l:
  "(\<And>x. P x |-- Q) \<Longrightarrow> exp P |-- Q"
  unfolding derivable1_def exp_def by blast

lemma "__derivable1_provable":
  "x |-- y \<longleftrightarrow> \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
  unfolding derivable1_def provable_def impp_def by blast

lemma logic_equiv_sepcon_emp:
  "x \<star>\<^sub>p emp --||-- x"
proof (unfold logic_equiv_def derivable1_def sepcon_def emp_def, intro conjI allI impI)
  fix m
  assume "m \<in> {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> x \<and> m2 \<in> {m. is_unit m}}"
  then obtain m1 m2 where j: "join m1 m2 m" and x1: "m1 \<in> x" and u2: "is_unit m2"
    by auto
  from unit_spec[OF u2 j] x1 show "m \<in> x" by simp
next
  fix m
  assume xm: "m \<in> x"
  from unit_join[of m] obtain u where uu: "is_unit u" and ju: "join m u m" by blast
  show "m \<in> {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> x \<and> m2 \<in> {m. is_unit m}}"
    using ju xm uu by blast
qed

lemma logic_equiv_andp_truep:
  "x && TT --||-- x"
  unfolding logic_equiv_def derivable1_def andp_def truep_def by blast

lemma logic_equiv_truep_andp:
  "TT && x --||-- x"
  unfolding logic_equiv_def derivable1_def andp_def truep_def by blast

lemma logic_equiv_sepcon_comm:
  "x \<star>\<^sub>p y --||-- y \<star>\<^sub>p x"
  unfolding logic_equiv_def derivable1_def sepcon_def
  by (blast intro: join_comm)

lemma isabelle_sepcon_assoc_right_to_left:
  "x \<star>\<^sub>p (y \<star>\<^sub>p z) |-- (x \<star>\<^sub>p y) \<star>\<^sub>p z"
proof (unfold derivable1_def sepcon_def, intro allI impI)
  fix m
  assume "m \<in> {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> x \<and>
      m2 \<in> {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> y \<and> m2 \<in> z}}"
  then obtain mx myz my mz where
    jx: "join mx myz m" and hx: "mx \<in> x" and
    jy: "join my mz myz" and hy: "my \<in> y" and hz: "mz \<in> z"
    by blast
  have jzy: "join mz my myz" by (rule join_comm[OF jy])
  have jyx: "join myz mx m" by (rule join_comm[OF jx])
  from join_assoc[OF jzy jyx] obtain myx where
    jmyx: "join my mx myx" and jz: "join mz myx m" by blast
  have jxy: "join mx my myx" by (rule join_comm[OF jmyx])
  have jout: "join myx mz m" by (rule join_comm[OF jz])
  show "m \<in> {m. \<exists>m1 m2. join m1 m2 m \<and>
      m1 \<in> {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> x \<and> m2 \<in> y} \<and> m2 \<in> z}"
    using jout jxy hx hy hz by blast
qed

lemma isabelle_sepcon_assoc_left_to_right:
  "(x \<star>\<^sub>p y) \<star>\<^sub>p z |-- x \<star>\<^sub>p (y \<star>\<^sub>p z)"
proof (unfold derivable1_def sepcon_def, intro allI impI)
  fix m
  assume "m \<in> {m. \<exists>m1 m2. join m1 m2 m \<and>
      m1 \<in> {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> x \<and> m2 \<in> y} \<and> m2 \<in> z}"
  then obtain mxy mz mx my where
    jout: "join mxy mz m" and jxy: "join mx my mxy" and
    hx: "mx \<in> x" and hy: "my \<in> y" and hz: "mz \<in> z"
    by blast
  from join_assoc[OF jxy jout] obtain myz where
    jyz: "join my mz myz" and jx: "join mx myz m" by blast
  show "m \<in> {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> x \<and>
      m2 \<in> {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> y \<and> m2 \<in> z}}"
    using jx jyz hx hy hz by blast
qed

lemma logic_equiv_sepcon_assoc:
  "x \<star>\<^sub>p (y \<star>\<^sub>p z) --||-- (x \<star>\<^sub>p y) \<star>\<^sub>p z"
  unfolding logic_equiv_def
  using isabelle_sepcon_assoc_right_to_left isabelle_sepcon_assoc_left_to_right by blast

lemma logic_equiv_orp_congr:
  "x1 --||-- x2 \<Longrightarrow> y1 --||-- y2 \<Longrightarrow>
    x1 || y1 --||-- x2 || y2"
  unfolding logic_equiv_def derivable1_def orp_def by blast

lemma logic_equiv_orp_comm:
  "x || y --||-- y || x"
  unfolding logic_equiv_def derivable1_def orp_def by blast

lemma logic_equiv_orp_assoc:
  "(x || y) || z --||-- x || (y || z)"
  unfolding logic_equiv_def derivable1_def orp_def by blast

lemma logic_equiv_andp_congr:
  "x1 --||-- x2 \<Longrightarrow> y1 --||-- y2 \<Longrightarrow>
    x1 && y1 --||-- x2 && y2"
  unfolding logic_equiv_def derivable1_def andp_def by blast

lemma logic_equiv_andp_comm:
  "x && y --||-- y && x"
  unfolding logic_equiv_def derivable1_def andp_def by blast

lemma logic_equiv_andp_assoc:
  "(x && y) && z --||-- x && (y && z)"
  unfolding logic_equiv_def derivable1_def andp_def by blast

lemma logic_equiv_refl:
  "x --||-- x"
  unfolding logic_equiv_def derivable1_def by blast

lemma logic_equiv_symm:
  "x --||-- y \<Longrightarrow> y --||-- x"
  unfolding logic_equiv_def by blast

lemma logic_equiv_trans:
  "x --||-- y \<Longrightarrow> y --||-- z \<Longrightarrow> x --||-- z"
  unfolding logic_equiv_def derivable1_def by blast

lemma derivable1_orp_sepcon_l:
  "(x || y) \<star>\<^sub>p z |-- x \<star>\<^sub>p z || y \<star>\<^sub>p z"
  unfolding derivable1_def sepcon_def orp_def by blast

lemma derivable1_sepcon_emp_l:
  "x \<star>\<^sub>p emp |-- x"
  using logic_equiv_sepcon_emp unfolding logic_equiv_def by blast

lemma derivable1_sepcon_emp_r:
  "x |-- x \<star>\<^sub>p emp"
  using logic_equiv_sepcon_emp unfolding logic_equiv_def by blast

lemma derivable1s_wand_sepcon_adjoint:
  "x \<star>\<^sub>p y |-- z \<longleftrightarrow> x |-- y -\<star>\<^sub>p z"
  unfolding derivable1_def sepcon_def wand_def by blast

lemma derivable1_sepcon_comm:
  "x \<star>\<^sub>p y |-- y \<star>\<^sub>p x"
  using logic_equiv_sepcon_comm unfolding logic_equiv_def by blast

lemma derivable1_sepcon_assoc1:
  "x \<star>\<^sub>p (y \<star>\<^sub>p z) |-- (x \<star>\<^sub>p y) \<star>\<^sub>p z"
  by (rule isabelle_sepcon_assoc_right_to_left)

lemma derivable1_sepcon_mono:
  "x1 |-- x2 \<Longrightarrow> y1 |-- y2 \<Longrightarrow>
    x1 \<star>\<^sub>p y1 |-- x2 \<star>\<^sub>p y2"
  unfolding derivable1_def sepcon_def by blast

lemma derivable1_iffp_intros:
  "x \<longrightarrow>\<^sub>p y |-- (y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y)"
  unfolding derivable1_def impp_def iffp_def andp_def by blast

lemma derivable1_iffp_elim1:
  "x <--> y |-- x \<longrightarrow>\<^sub>p y"
  unfolding derivable1_def iffp_def andp_def impp_def by blast

lemma derivable1_iffp_elim2:
  "x <--> y |-- y \<longrightarrow>\<^sub>p x"
  unfolding derivable1_def iffp_def andp_def impp_def by blast

lemma derivable1_truep_intros:
  "x |-- TT"
  unfolding derivable1_def truep_def by blast

lemma derivable1_orp_intros1:
  "x |-- x || y"
  unfolding derivable1_def orp_def by blast

lemma derivable1_orp_intros2:
  "y |-- x || y"
  unfolding derivable1_def orp_def by blast

lemma derivable1_orp_elim:
  "x |-- z \<Longrightarrow> y |-- z \<Longrightarrow> x || y |-- z"
  unfolding derivable1_def orp_def by blast

lemma derivable1s_truep_intros:
  "x |-- y \<Longrightarrow> x |-- z \<Longrightarrow> x |-- y && z"
  unfolding derivable1_def andp_def by blast

lemma derivable1_andp_elim1:
  "x && y |-- x"
  unfolding derivable1_def andp_def by blast

lemma derivable1_andp_elim2:
  "x && y |-- y"
  unfolding derivable1_def andp_def by blast

lemma derivable1s_impp_andp_adjoint:
  "x |-- y \<longrightarrow>\<^sub>p z \<longleftrightarrow> x && y |-- z"
  unfolding derivable1_def impp_def andp_def by blast

lemma derivable1s_modus_ponens:
  "x |-- y \<longrightarrow>\<^sub>p z \<Longrightarrow> x |-- y \<Longrightarrow> x |-- z"
  unfolding derivable1_def impp_def by blast

lemma derivable1s_impp_intros:
  "x \<longrightarrow>\<^sub>p y |-- z \<Longrightarrow> x |-- y \<longrightarrow>\<^sub>p z"
  unfolding derivable1_def impp_def by blast

lemma derivable1_impp_refl:
  "x |-- y \<longrightarrow>\<^sub>p y"
  unfolding derivable1_def impp_def by blast

lemma derivable1_axiom1:
  "x |-- y \<longrightarrow>\<^sub>p x"
  unfolding derivable1_def impp_def by blast

lemma derivable1_axiom2:
  "x \<longrightarrow>\<^sub>p y \<longrightarrow>\<^sub>p z |--
    (x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x \<longrightarrow>\<^sub>p z"
  unfolding derivable1_def impp_def by blast

lemma derivable1_refl:
  "x |-- x"
  unfolding derivable1_def by blast

lemma derivable1_trans:
  "x |-- y \<Longrightarrow> y |-- z \<Longrightarrow> x |-- z"
  unfolding derivable1_def by blast

lemma provable_iter_sepcon_derives:
  "\<turnstile>\<^sub>p (iter_sepcon xs \<longrightarrow>\<^sub>p foldl (\<star>\<^sub>p) emp xs)"
  unfolding provable_def derivable1_def impp_def iter_sepcon_def by blast

lemma provable_derives_iter_sepcon:
  "\<turnstile>\<^sub>p (foldl (\<star>\<^sub>p) emp xs \<longrightarrow>\<^sub>p iter_sepcon xs)"
  unfolding provable_def derivable1_def impp_def iter_sepcon_def by blast

lemma provable_sepcon_comm_impp:
  "\<turnstile>\<^sub>p (x \<star>\<^sub>p y \<longrightarrow>\<^sub>p y \<star>\<^sub>p x)"
  using derivable1_sepcon_comm
  unfolding provable_def derivable1_def impp_def by blast

lemma provable_sepcon_assoc1:
  "\<turnstile>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z) \<longrightarrow>\<^sub>p
    (x \<star>\<^sub>p y) \<star>\<^sub>p z)"
  using derivable1_sepcon_assoc1
  unfolding provable_def derivable1_def impp_def by blast

lemma provable_sepcon_mono:
  "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2) \<Longrightarrow>
    \<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2) \<Longrightarrow>
    \<turnstile>\<^sub>p (x1 \<star>\<^sub>p y1 \<longrightarrow>\<^sub>p x2 \<star>\<^sub>p y2)"
  unfolding provable_def derivable1_def impp_def sepcon_def by blast

lemma provables_coq_prop_intros:
  "P \<Longrightarrow> \<turnstile>\<^sub>p \<lceil>P\<rceil>\<^sub>p"
  unfolding provable_def derivable1_def impp_def coq_prop_def by blast

lemma provables_coq_prop_elim:
  "(P \<Longrightarrow> \<turnstile>\<^sub>p x) \<Longrightarrow>
    \<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p \<longrightarrow>\<^sub>p x)"
  unfolding provable_def derivable1_def impp_def coq_prop_def by blast

lemma provable_iffp_intros:
  "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p
    (y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y))"
  unfolding provable_def derivable1_def impp_def iffp_def andp_def by blast

lemma provable_iffp_elim1:
  "\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p x \<longrightarrow>\<^sub>p y)"
  unfolding provable_def derivable1_def impp_def iffp_def andp_def by blast

lemma provable_iffp_elim2:
  "\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p y \<longrightarrow>\<^sub>p x)"
  unfolding provable_def derivable1_def impp_def iffp_def andp_def by blast

lemma provable_orp_intros1:
  "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x || y)"
  unfolding provable_def derivable1_def impp_def orp_def by blast

lemma provable_orp_intros2:
  "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x || y)"
  unfolding provable_def derivable1_def impp_def orp_def by blast

lemma provable_orp_elim:
  "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p
    (y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p (x || y) \<longrightarrow>\<^sub>p z)"
  unfolding provable_def derivable1_def impp_def orp_def by blast

lemma provable_andp_intros:
  "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y \<longrightarrow>\<^sub>p x && y)"
  unfolding provable_def derivable1_def impp_def andp_def by blast

lemma provable_andp_elim1:
  "\<turnstile>\<^sub>p (x && y \<longrightarrow>\<^sub>p x)"
  unfolding provable_def derivable1_def impp_def andp_def by blast

lemma provable_andp_elim2:
  "\<turnstile>\<^sub>p (x && y \<longrightarrow>\<^sub>p y)"
  unfolding provable_def derivable1_def impp_def andp_def by blast

lemma provables_modus_ponens:
  "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y) \<Longrightarrow>
    \<turnstile>\<^sub>p x \<Longrightarrow> \<turnstile>\<^sub>p y"
  unfolding provable_def derivable1_def impp_def by blast

lemma provable_axiom1:
  "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y \<longrightarrow>\<^sub>p x)"
  unfolding provable_def derivable1_def impp_def by blast

lemma provable_axiom2:
  "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p
    (x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x \<longrightarrow>\<^sub>p z)"
  unfolding provable_def derivable1_def impp_def by blast

lemma isabelle_MinimumAxiomatization:
  "MinimumAxiomatization impp provable"
proof
  fix x y
  assume "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and "\<turnstile>\<^sub>p x"
  then show "\<turnstile>\<^sub>p y" by (rule provables_modus_ponens)
next
  fix x y
  show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))" by (rule provable_axiom1)
next
  fix x y z
  show "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z)))"
    by (rule provable_axiom2)
qed

lemma provable_impp_refl:
  "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x)"
  unfolding provable_def derivable1_def impp_def by blast

lemma provable_impp_refl':
  "x = y \<Longrightarrow> \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
  unfolding provable_def derivable1_def impp_def by blast

lemma provable_impp_arg_switch:
  "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p
    y \<longrightarrow>\<^sub>p x \<longrightarrow>\<^sub>p z)"
  unfolding provable_def derivable1_def impp_def by blast

lemma provable_impp_trans:
  "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p
    (y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p x \<longrightarrow>\<^sub>p z)"
  unfolding provable_def derivable1_def impp_def by blast

lemma provable_multi_imp_shrink:
  "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p multi_imp xs (x \<longrightarrow>\<^sub>p y))
    \<longrightarrow>\<^sub>p multi_imp xs (x \<longrightarrow>\<^sub>p y))"
proof -
  have AX: "MinimumAxiomatization impp provable"
    by (rule isabelle_MinimumAxiomatization)
  from Minimum.MinimumAxiomatization.provable_multi_imp_shrink[OF AX, of x xs y]
  show ?thesis unfolding multi_imp_def MinimumLanguage.multi_imp_def .
qed

lemma provable_multi_imp_arg_switch1:
  "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p multi_imp xs y)
    \<longrightarrow>\<^sub>p multi_imp xs (x \<longrightarrow>\<^sub>p y))"
proof -
  have AX: "MinimumAxiomatization impp provable"
    by (rule isabelle_MinimumAxiomatization)
  from Minimum.MinimumAxiomatization.provable_multi_imp_arg_switch1[OF AX, of x xs y]
  show ?thesis unfolding multi_imp_def MinimumLanguage.multi_imp_def .
qed

lemma provable_multi_imp_arg_switch2:
  "\<turnstile>\<^sub>p (multi_imp xs (x \<longrightarrow>\<^sub>p y)
    \<longrightarrow>\<^sub>p x \<longrightarrow>\<^sub>p multi_imp xs y)"
proof -
  have AX: "MinimumAxiomatization impp provable"
    by (rule isabelle_MinimumAxiomatization)
  from Minimum.MinimumAxiomatization.provable_multi_imp_arg_switch2[OF AX, of xs x y]
  show ?thesis unfolding multi_imp_def MinimumLanguage.multi_imp_def .
qed

lemma provable_add_multi_imp_left_head:
  "\<turnstile>\<^sub>p (multi_imp xs2 y \<longrightarrow>\<^sub>p multi_imp (xs1 @ xs2) y)"
proof -
  have AX: "MinimumAxiomatization impp provable"
    by (rule isabelle_MinimumAxiomatization)
  from Minimum.MinimumAxiomatization.provable_add_multi_imp_left_head[OF AX, of xs2 y xs1]
  show ?thesis unfolding multi_imp_def MinimumLanguage.multi_imp_def .
qed

lemma provable_add_multi_imp_left_tail:
  "\<turnstile>\<^sub>p (multi_imp xs1 y \<longrightarrow>\<^sub>p multi_imp (xs1 @ xs2) y)"
proof -
  have AX: "MinimumAxiomatization impp provable"
    by (rule isabelle_MinimumAxiomatization)
  from Minimum.MinimumAxiomatization.provable_add_multi_imp_left_tail[OF AX, of xs1 y xs2]
  show ?thesis unfolding multi_imp_def MinimumLanguage.multi_imp_def .
qed

lemma provable_multi_imp_modus_ponens:
  "\<turnstile>\<^sub>p (multi_imp xs y \<longrightarrow>\<^sub>p
    multi_imp xs (y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p multi_imp xs z)"
proof -
  have AX: "MinimumAxiomatization impp provable"
    by (rule isabelle_MinimumAxiomatization)
  from Minimum.MinimumAxiomatization.provable_multi_imp_modus_ponens[OF AX, of xs y z]
  show ?thesis unfolding multi_imp_def MinimumLanguage.multi_imp_def .
qed

lemma provable_multi_imp_weaken:
  "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y) \<Longrightarrow>
    \<turnstile>\<^sub>p (multi_imp xs x \<longrightarrow>\<^sub>p multi_imp xs y)"
proof -
  assume xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
  have AX: "MinimumAxiomatization impp provable"
    by (rule isabelle_MinimumAxiomatization)
  from Minimum.MinimumAxiomatization.provable_multi_imp_weaken[OF AX xy, of xs]
  show ?thesis unfolding multi_imp_def MinimumLanguage.multi_imp_def .
qed

lemma provable_impp_refl_instance:
  "Reflexive (\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  unfolding Reflexive_def by (rule allI, rule provable_impp_refl)

lemma provable_proper_impp:
  "Proper ((\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<Rightarrow>\<^sub>r (\<longrightarrow>)) provable"
  unfolding Proper_def respectful_def
  by (blast intro: provables_modus_ponens)

lemma provables_impp_proper_impp:
  "Proper
    ((\<lambda>x y. \<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)) \<Rightarrow>\<^sub>r
      (\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<Rightarrow>\<^sub>r
        (\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) impp"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def by blast

lemma provable_andp_comm:
  "\<turnstile>\<^sub>p (x && y <--> y && x)"
  unfolding provable_def derivable1_def impp_def iffp_def andp_def by blast

lemma provable_andp_assoc:
  "\<turnstile>\<^sub>p ((x && y) && z <--> x && (y && z))"
  unfolding provable_def derivable1_def impp_def iffp_def andp_def by blast

lemma provable_orp_comm:
  "\<turnstile>\<^sub>p (x || y <--> y || x)"
  unfolding provable_def derivable1_def impp_def iffp_def andp_def orp_def by blast

lemma provable_orp_dup:
  "\<turnstile>\<^sub>p (x || x <--> x)"
  unfolding provable_def derivable1_def impp_def iffp_def andp_def orp_def by blast

lemma provable_impp_curry:
  "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y \<longrightarrow>\<^sub>p z)
    \<longrightarrow>\<^sub>p x && y \<longrightarrow>\<^sub>p z)"
  unfolding provable_def derivable1_def impp_def andp_def by blast

lemma provable_impp_uncurry:
  "\<turnstile>\<^sub>p ((x && y \<longrightarrow>\<^sub>p z)
    \<longrightarrow>\<^sub>p x \<longrightarrow>\<^sub>p y \<longrightarrow>\<^sub>p z)"
  unfolding provable_def derivable1_def impp_def andp_def by blast

lemma provables_impp_trans:
  "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y) \<Longrightarrow>
    \<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z) \<Longrightarrow>
    \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)"
  unfolding provable_def derivable1_def impp_def by blast

lemma provables_andp_proper_impp:
  "Proper
    ((\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<Rightarrow>\<^sub>r
      (\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<Rightarrow>\<^sub>r
        (\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) andp"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def andp_def by blast

lemma provables_orp_proper_impp:
  "Proper
    ((\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<Rightarrow>\<^sub>r
      (\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<Rightarrow>\<^sub>r
        (\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) orp"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def orp_def by blast

lemma provable_iffp_equiv:
  "Equivalence (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y))"
  unfolding Equivalence_def Reflexive_def Symmetric_def Transitive_def
    provable_def derivable1_def impp_def iffp_def andp_def by blast

lemma provable_proper_iffp:
  "Proper ((\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
    (\<lambda>p q. p \<longleftrightarrow> q)) provable"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def iffp_def andp_def
  by blast

lemma provables_impp_proper_iffp:
  "Proper
    ((\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
      (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
        (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y))) impp"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def iffp_def andp_def
  by blast

lemma provables_andp_proper_iffp:
  "Proper
    ((\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
      (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
        (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y))) andp"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def iffp_def andp_def
  by blast

lemma provables_orp_proper_iffp:
  "Proper
    ((\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
      (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
        (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y))) orp"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def iffp_def andp_def orp_def
  by blast

lemma provables_iffp_proper_iffp:
  "Proper
    ((\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
      (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
        (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y))) iffp"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def iffp_def andp_def
  by blast

lemma provables_coq_prop_andp_derives:
  "(P \<Longrightarrow> \<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p R)) \<Longrightarrow>
    \<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p && Q \<longrightarrow>\<^sub>p R)"
  unfolding provable_def derivable1_def impp_def andp_def coq_prop_def by blast

lemma provables_andp_coq_prop_derives:
  "(P \<Longrightarrow> \<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p R)) \<Longrightarrow>
    \<turnstile>\<^sub>p (Q && \<lceil>P\<rceil>\<^sub>p \<longrightarrow>\<^sub>p R)"
  unfolding provable_def derivable1_def impp_def andp_def coq_prop_def by blast

lemma provables_impp_coq_prop:
  "P \<Longrightarrow> \<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p \<lceil>P\<rceil>\<^sub>p)"
  unfolding provable_def derivable1_def impp_def coq_prop_def by blast

lemma provable_coq_prop_or:
  "\<turnstile>\<^sub>p (\<lceil>P \<or> Q\<rceil>\<^sub>p <--> \<lceil>P\<rceil>\<^sub>p || \<lceil>Q\<rceil>\<^sub>p)"
  unfolding provable_def derivable1_def impp_def iffp_def andp_def coq_prop_def orp_def
  by blast

lemma logic_equiv_sepcon_orp_distr:
  "x \<star>\<^sub>p (y || z) --||-- x \<star>\<^sub>p y || x \<star>\<^sub>p z"
  unfolding logic_equiv_def derivable1_def sepcon_def orp_def by blast

lemma logic_equiv_orp_sepcon_distr:
  "(x || y) \<star>\<^sub>p z --||-- x \<star>\<^sub>p z || y \<star>\<^sub>p z"
  unfolding logic_equiv_def derivable1_def sepcon_def orp_def by blast

lemma provables_sepcon_impp_unfold:
  assumes xyz: "\<turnstile>\<^sub>p (x \<star>\<^sub>p y \<longrightarrow>\<^sub>p z)"
  shows "\<turnstile>\<^sub>p ((u \<star>\<^sub>p x) \<star>\<^sub>p y \<longrightarrow>\<^sub>p u \<star>\<^sub>p z)"
proof -
  have dxyz: "(x \<star>\<^sub>p y) |-- z"
    using xyz unfolding provable_def derivable1_def impp_def by blast
  have du: "u |-- u" by (rule derivable1_refl)
  have step: "(u \<star>\<^sub>p (x \<star>\<^sub>p y)) |-- (u \<star>\<^sub>p z)"
    by (rule derivable1_sepcon_mono[OF du dxyz])
  have assoc: "((u \<star>\<^sub>p x) \<star>\<^sub>p y) |-- (u \<star>\<^sub>p (x \<star>\<^sub>p y))"
    by (rule isabelle_sepcon_assoc_left_to_right)
  have "((u \<star>\<^sub>p x) \<star>\<^sub>p y) |-- (u \<star>\<^sub>p z)"
    by (rule derivable1_trans[OF assoc step])
  then show ?thesis unfolding provable_def derivable1_def impp_def by blast
qed

lemma provables_sepcon_sepcon_unfold:
  assumes h: "\<turnstile>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z) \<longrightarrow>\<^sub>p w \<star>\<^sub>p v)"
  shows "\<turnstile>\<^sub>p ((y \<star>\<^sub>p x) \<star>\<^sub>p z \<longrightarrow>\<^sub>p w \<star>\<^sub>p v)"
proof -
  have inner: "(y \<star>\<^sub>p x) |-- (x \<star>\<^sub>p y)" by (rule derivable1_sepcon_comm)
  have dz: "z |-- z" by (rule derivable1_refl)
  have mono: "((y \<star>\<^sub>p x) \<star>\<^sub>p z) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
    by (rule derivable1_sepcon_mono[OF inner dz])
  have assoc: "((x \<star>\<^sub>p y) \<star>\<^sub>p z) |-- (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
    by (rule isabelle_sepcon_assoc_left_to_right)
  have tail: "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- (w \<star>\<^sub>p v)"
    using h unfolding provable_def derivable1_def impp_def by blast
  have "((y \<star>\<^sub>p x) \<star>\<^sub>p z) |-- (w \<star>\<^sub>p v)"
    by (rule derivable1_trans[OF mono derivable1_trans[OF assoc tail]])
  then show ?thesis unfolding provable_def derivable1_def impp_def by blast
qed

lemma provables_sepcon_assoc:
  assumes h: "\<turnstile>\<^sub>p ((y \<star>\<^sub>p x) \<star>\<^sub>p z \<longrightarrow>\<^sub>p w)"
  shows "\<turnstile>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z) \<longrightarrow>\<^sub>p w)"
proof -
  have assoc: "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
    by (rule derivable1_sepcon_assoc1)
  have inner: "(x \<star>\<^sub>p y) |-- (y \<star>\<^sub>p x)" by (rule derivable1_sepcon_comm)
  have dz: "z |-- z" by (rule derivable1_refl)
  have mono: "((x \<star>\<^sub>p y) \<star>\<^sub>p z) |-- ((y \<star>\<^sub>p x) \<star>\<^sub>p z)"
    by (rule derivable1_sepcon_mono[OF inner dz])
  have tail: "((y \<star>\<^sub>p x) \<star>\<^sub>p z) |-- w"
    using h unfolding provable_def derivable1_def impp_def by blast
  have "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- w"
    by (rule derivable1_trans[OF assoc derivable1_trans[OF mono tail]])
  then show ?thesis unfolding provable_def derivable1_def impp_def by blast
qed

lemma provables_sepcon_proper_impp:
  "Proper
    ((\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<Rightarrow>\<^sub>r
      (\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<Rightarrow>\<^sub>r
        (\<lambda>x y. \<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) sepcon"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def sepcon_def by blast

lemma provables_sepcon_proper_iffp:
  "Proper
    ((\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
      (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y)) \<Rightarrow>\<^sub>r
        (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y))) sepcon"
  unfolding Proper_def respectful_def provable_def derivable1_def impp_def iffp_def andp_def
    sepcon_def by blast

lemma logic_equiv_sepcon_proper:
  "Proper (logic_equiv \<Rightarrow>\<^sub>r logic_equiv \<Rightarrow>\<^sub>r logic_equiv) sepcon"
  unfolding Proper_def respectful_def logic_equiv_def derivable1_def sepcon_def by blast

lemma logic_equiv_refl_instance:
  "Reflexive logic_equiv"
  unfolding Reflexive_def by (rule allI, rule logic_equiv_refl)

lemma logic_equiv_symm_instance:
  "Symmetric logic_equiv"
  unfolding Symmetric_def by (blast intro: logic_equiv_symm)

lemma logic_equiv_trans_instance:
  "Transitive logic_equiv"
  unfolding Transitive_def by (blast intro: logic_equiv_trans)

lemma provable_sepcon_emp_logic_equiv:
  "x \<star>\<^sub>p emp --||-- x"
  by (rule logic_equiv_sepcon_emp)

lemma derivable1_exp_andp_l:
  "exp P && Q |-- exp (\<lambda>x. P x && Q)"
  unfolding derivable1_def andp_def exp_def by blast

lemma derivable1_andp_exp_l:
  "P && exp Q |-- exp (\<lambda>x. P && Q x)"
  unfolding derivable1_def andp_def exp_def by blast

lemma derivable1_exp_sepcon_l:
  "exp P \<star>\<^sub>p Q |-- exp (\<lambda>x. P x \<star>\<^sub>p Q)"
  unfolding derivable1_def sepcon_def exp_def by blast

lemma derivable1_sepcon_exp_l:
  "P \<star>\<^sub>p exp Q |-- exp (\<lambda>x. P \<star>\<^sub>p Q x)"
  unfolding derivable1_def sepcon_def exp_def by blast

lemma isabelle_BasicDeduction:
  "BasicDeduction derivable1"
proof
  fix x
  show "x |-- x" by (rule derivable1_refl)
next
  fix x y z
  assume "x |-- y" and "y |-- z"
  then show "x |-- z" by (rule derivable1_trans)
qed

lemma isabelle_SepconDeduction:
  "SepconDeduction sepcon derivable1"
proof
  fix x y
  show "(x \<star>\<^sub>p y) |-- (y \<star>\<^sub>p x)" by (rule derivable1_sepcon_comm)
next
  fix x y z
  show "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
    by (rule derivable1_sepcon_assoc1)
next
  fix x1 x2 y1 y2
  assume "x1 |-- x2" and "y1 |-- y2"
  then show "(x1 \<star>\<^sub>p y1) |-- (x2 \<star>\<^sub>p y2)"
    by (rule derivable1_sepcon_mono)
qed

lemma isabelle_EmpDeduction:
  "EmpDeduction sepcon emp derivable1"
proof
  fix x
  show "(x \<star>\<^sub>p emp) |-- x" by (rule derivable1_sepcon_emp_l)
next
  fix x
  show "x |-- (x \<star>\<^sub>p emp)" by (rule derivable1_sepcon_emp_r)
qed

lemma isabelle_IterSepconDeduction_left:
  "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
proof
  fix xs
  show "(iter_sepcon xs) |-- (foldl sepcon emp xs)"
    by (rule derivable1_iter_sepcon_l)
next
  fix xs
  show "(foldl sepcon emp xs) |-- (iter_sepcon xs)"
    by (rule derivable1_iter_sepcon_r)
qed

lemma derivable1_iter_sepcon_flatten:
  "iter_sepcon (xs1 @ (iter_sepcon xs2 # xs3)) |--
    iter_sepcon (xs1 @ xs2 @ xs3)"
  by (rule ProofTheory.itersepcon_flatten_
      [OF isabelle_BasicDeduction isabelle_SepconDeduction
        isabelle_EmpDeduction isabelle_IterSepconDeduction_left])

lemma derivable1_sepcon_coq_prop_andp_l:
  "P \<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p && R) |--
    \<lceil>Q\<rceil>\<^sub>p && (P \<star>\<^sub>p R)"
  unfolding derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma derivable1_sepcon_coq_prop_andp_r:
  "\<lceil>Q\<rceil>\<^sub>p && (P \<star>\<^sub>p R) |--
    P \<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p && R)"
  unfolding derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma derivable1_sepcon_andp_coq_prop_l:
  "P \<star>\<^sub>p (Q && \<lceil>R\<rceil>\<^sub>p) |--
    \<lceil>R\<rceil>\<^sub>p && (P \<star>\<^sub>p Q)"
  unfolding derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma derivable1_sepcon_andp_coq_prop_r:
  "\<lceil>R\<rceil>\<^sub>p && (P \<star>\<^sub>p Q) |--
    P \<star>\<^sub>p (Q && \<lceil>R\<rceil>\<^sub>p)"
  unfolding derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma derivable1_coq_prop_andp_sepcon_l:
  "(\<lceil>P\<rceil>\<^sub>p && Q) \<star>\<^sub>p R |--
    \<lceil>P\<rceil>\<^sub>p && (Q \<star>\<^sub>p R)"
  unfolding derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma derivable1_coq_prop_andp_sepcon_r:
  "\<lceil>P\<rceil>\<^sub>p && (Q \<star>\<^sub>p R) |--
    (\<lceil>P\<rceil>\<^sub>p && Q) \<star>\<^sub>p R"
  unfolding derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma derivable1_andp_coq_prop_sepcon_l:
  "(P && \<lceil>Q\<rceil>\<^sub>p) \<star>\<^sub>p R |--
    \<lceil>Q\<rceil>\<^sub>p && (P \<star>\<^sub>p R)"
  unfolding derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma derivable1_andp_coq_prop_sepcon_r:
  "\<lceil>Q\<rceil>\<^sub>p && (P \<star>\<^sub>p R) |--
    (P && \<lceil>Q\<rceil>\<^sub>p) \<star>\<^sub>p R"
  unfolding derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma isabelle_AndDeduction:
  "AndDeduction andp derivable1"
proof
  fix x y z
  assume "x |-- y" and "x |-- z"
  then show "x |-- (y && z)" by (rule derivable1s_truep_intros)
next
  fix x y
  show "(x && y) |-- x" by (rule derivable1_andp_elim1)
next
  fix x y
  show "(x && y) |-- y" by (rule derivable1_andp_elim2)
qed

lemma isabelle_sepcon_andp_prop:
  "sepcon_andp_prop sepcon andp coq_prop derivable1"
proof
  fix P Q R
  show "(P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R)) |-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R))"
    by (rule derivable1_sepcon_coq_prop_andp_l)
next
  fix P Q R
  show "((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)) |-- (P \<star>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) && R))"
    by (rule derivable1_sepcon_coq_prop_andp_r)
qed

lemma isabelle_sepcon_andp_prop_ext:
  "sepcon_andp_prop_ext sepcon andp coq_prop derivable1"
proof
  fix P Q R
  show "(P \<star>\<^sub>p (Q && (\<lceil>R\<rceil>\<^sub>p))) |-- ((\<lceil>R\<rceil>\<^sub>p) && (P \<star>\<^sub>p Q))"
    by (rule derivable1_sepcon_andp_coq_prop_l)
next
  fix P Q R
  show "((\<lceil>R\<rceil>\<^sub>p) && (P \<star>\<^sub>p Q)) |-- (P \<star>\<^sub>p (Q && (\<lceil>R\<rceil>\<^sub>p)))"
    by (rule derivable1_sepcon_andp_coq_prop_r)
next
  fix P Q R
  show "(((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R) |-- ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R))"
    by (rule derivable1_coq_prop_andp_sepcon_l)
next
  fix P Q R
  show "((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)) |-- (((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R)"
    by (rule derivable1_coq_prop_andp_sepcon_r)
next
  fix P Q R
  show "((P && (\<lceil>Q\<rceil>\<^sub>p)) \<star>\<^sub>p R) |-- ((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R))"
    by (rule derivable1_andp_coq_prop_sepcon_l)
next
  fix P Q R
  show "((\<lceil>Q\<rceil>\<^sub>p) && (P \<star>\<^sub>p R)) |-- ((P && (\<lceil>Q\<rceil>\<^sub>p)) \<star>\<^sub>p R)"
    by (rule derivable1_andp_coq_prop_sepcon_r)
qed

lemma derivable1_iter_sepcon_coq_prop_andp_l:
  "iter_sepcon (xs1 @ ((\<lceil>P\<rceil>\<^sub>p && x2) # xs3)) |--
    \<lceil>P\<rceil>\<^sub>p && iter_sepcon (xs1 @ (x2 # xs3))"
  by (rule ProofTheory.derivable1_iter_sepcon_coq_prop_andp_l_
      [OF isabelle_BasicDeduction isabelle_AndDeduction isabelle_SepconDeduction
        isabelle_EmpDeduction isabelle_IterSepconDeduction_left
        isabelle_sepcon_andp_prop isabelle_sepcon_andp_prop_ext])

lemma derivable1_proper_derivable1:
  "Proper ((\<lambda>x y. y |-- x) \<Rightarrow>\<^sub>r derivable1 \<Rightarrow>\<^sub>r (\<longrightarrow>)) derivable1"
  unfolding Proper_def respectful_def derivable1_def by blast

lemma logic_equiv_proper_logic_equiv:
  "Proper (logic_equiv \<Rightarrow>\<^sub>r logic_equiv \<Rightarrow>\<^sub>r (\<longrightarrow>)) logic_equiv"
  unfolding Proper_def respectful_def logic_equiv_def derivable1_def by blast

lemma logic_equiv_proper_derivable1:
  "Proper (logic_equiv \<Rightarrow>\<^sub>r logic_equiv \<Rightarrow>\<^sub>r (\<longrightarrow>)) derivable1"
  unfolding Proper_def respectful_def logic_equiv_def derivable1_def by blast

lemma derivable1s_andp_proper:
  "Proper (derivable1 \<Rightarrow>\<^sub>r derivable1 \<Rightarrow>\<^sub>r derivable1) andp"
  unfolding Proper_def respectful_def derivable1_def andp_def by blast

lemma derivable1s_orp_proper:
  "Proper (derivable1 \<Rightarrow>\<^sub>r derivable1 \<Rightarrow>\<^sub>r derivable1) orp"
  unfolding Proper_def respectful_def derivable1_def orp_def by blast

lemma derivable1s_sepcon_proper:
  "Proper (derivable1 \<Rightarrow>\<^sub>r derivable1 \<Rightarrow>\<^sub>r derivable1) sepcon"
  unfolding Proper_def respectful_def derivable1_def sepcon_def by blast

lemma logic_equiv_wand_proper:
  "Proper (logic_equiv \<Rightarrow>\<^sub>r logic_equiv \<Rightarrow>\<^sub>r logic_equiv) wand"
  unfolding Proper_def respectful_def logic_equiv_def derivable1_def wand_def by blast

lemma derivable1s_wand_proper:
  "Proper ((\<lambda>x y. y |-- x) \<Rightarrow>\<^sub>r derivable1 \<Rightarrow>\<^sub>r derivable1) wand"
  unfolding Proper_def respectful_def derivable1_def wand_def by blast

lemma logic_equiv_coq_prop_or:
  "\<lceil>P \<or> Q\<rceil>\<^sub>p --||-- \<lceil>P\<rceil>\<^sub>p || \<lceil>Q\<rceil>\<^sub>p"
  unfolding logic_equiv_def derivable1_def coq_prop_def orp_def by blast

lemma logic_equiv_coq_prop_and:
  "\<lceil>P \<and> Q\<rceil>\<^sub>p --||-- \<lceil>P\<rceil>\<^sub>p && \<lceil>Q\<rceil>\<^sub>p"
  unfolding logic_equiv_def derivable1_def coq_prop_def andp_def by blast

lemma derivable1s_coq_prop_andp_l:
  "(P \<Longrightarrow> Q |-- R) \<Longrightarrow> \<lceil>P\<rceil>\<^sub>p && Q |-- R"
  unfolding derivable1_def coq_prop_def andp_def by blast

lemma derivable1s_coq_prop_andp_r:
  "R |-- Q \<Longrightarrow> P \<Longrightarrow> R |-- \<lceil>P\<rceil>\<^sub>p && Q"
  unfolding derivable1_def coq_prop_def andp_def by blast

lemma logic_equiv_coq_prop_andp2:
  "P \<Longrightarrow> \<lceil>P\<rceil>\<^sub>p && Q --||-- Q"
  unfolding logic_equiv_def derivable1_def coq_prop_def andp_def by blast

lemma derivables_coq_prop_imply:
  "(P \<Longrightarrow> Q) \<Longrightarrow> \<lceil>P\<rceil>\<^sub>p |-- \<lceil>Q\<rceil>\<^sub>p"
  unfolding derivable1_def coq_prop_def by blast

lemma derivables_false_coq_prop:
  "(P \<Longrightarrow> False) \<Longrightarrow> \<lceil>P\<rceil>\<^sub>p |-- Q"
  unfolding derivable1_def coq_prop_def by blast

lemma derivable1_sepcon_orp_l:
  "z \<star>\<^sub>p (x || y) |-- z \<star>\<^sub>p x || z \<star>\<^sub>p y"
  unfolding derivable1_def sepcon_def orp_def by blast

lemma derivable1_orp_sepcon_r:
  "x \<star>\<^sub>p z || y \<star>\<^sub>p z |-- (x || y) \<star>\<^sub>p z"
  unfolding derivable1_def sepcon_def orp_def by blast

lemma derivable1_sepcon_orp_r:
  "z \<star>\<^sub>p x || z \<star>\<^sub>p y |-- z \<star>\<^sub>p (x || y)"
  unfolding derivable1_def sepcon_def orp_def by blast

lemma logic_equiv_orp_sepcon:
  "(x || y) \<star>\<^sub>p z --||-- x \<star>\<^sub>p z || y \<star>\<^sub>p z"
  by (rule logic_equiv_orp_sepcon_distr)

lemma logic_equiv_sepcon_orp:
  "z \<star>\<^sub>p (x || y) --||-- z \<star>\<^sub>p x || z \<star>\<^sub>p y"
  by (rule logic_equiv_sepcon_orp_distr)

lemma logic_equiv_andp_swap:
  "x && (y && z) --||-- y && (x && z)"
  unfolding logic_equiv_def derivable1_def andp_def by blast

lemma derivable1s_andp_mono:
  "x1 |-- x2 \<Longrightarrow> y1 |-- y2 \<Longrightarrow> x1 && y1 |-- x2 && y2"
  unfolding derivable1_def andp_def by blast

lemma logic_equiv_sepcon_swap:
  "x \<star>\<^sub>p (y \<star>\<^sub>p z) --||-- y \<star>\<^sub>p (x \<star>\<^sub>p z)"
proof -
  have xy: "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- (y \<star>\<^sub>p (x \<star>\<^sub>p z))"
  proof -
    have a1: "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
      by (rule derivable1_sepcon_assoc1)
    have c: "(x \<star>\<^sub>p y) |-- (y \<star>\<^sub>p x)" by (rule derivable1_sepcon_comm)
    have rz: "z |-- z" by (rule derivable1_refl)
    have a2: "((x \<star>\<^sub>p y) \<star>\<^sub>p z) |-- ((y \<star>\<^sub>p x) \<star>\<^sub>p z)"
      by (rule derivable1_sepcon_mono[OF c rz])
    have a3: "((y \<star>\<^sub>p x) \<star>\<^sub>p z) |-- (y \<star>\<^sub>p (x \<star>\<^sub>p z))"
      by (rule isabelle_sepcon_assoc_left_to_right)
    show ?thesis by (rule derivable1_trans[OF a1], rule derivable1_trans[OF a2 a3])
  qed
  have yx: "(y \<star>\<^sub>p (x \<star>\<^sub>p z)) |-- (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
  proof -
    have a1: "(y \<star>\<^sub>p (x \<star>\<^sub>p z)) |-- ((y \<star>\<^sub>p x) \<star>\<^sub>p z)"
      by (rule derivable1_sepcon_assoc1)
    have c: "(y \<star>\<^sub>p x) |-- (x \<star>\<^sub>p y)" by (rule derivable1_sepcon_comm)
    have rz: "z |-- z" by (rule derivable1_refl)
    have a2: "((y \<star>\<^sub>p x) \<star>\<^sub>p z) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
      by (rule derivable1_sepcon_mono[OF c rz])
    have a3: "((x \<star>\<^sub>p y) \<star>\<^sub>p z) |-- (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
      by (rule isabelle_sepcon_assoc_left_to_right)
    show ?thesis by (rule derivable1_trans[OF a1], rule derivable1_trans[OF a2 a3])
  qed
  show ?thesis unfolding logic_equiv_def using xy yx by blast
qed

lemma logic_equiv_coq_prop_andp1:
  "P |-- \<lceil>Q\<rceil>\<^sub>p \<Longrightarrow> P --||-- \<lceil>Q\<rceil>\<^sub>p && P"
  unfolding logic_equiv_def derivable1_def coq_prop_def andp_def by blast

lemma derivable1s_emp_l_unfold:
  assumes ey: "emp |-- y"
  shows "x |-- x \<star>\<^sub>p y"
proof (unfold derivable1_def sepcon_def, intro allI impI)
  fix m
  assume xm: "m \<in> x"
  from unit_join[of m] obtain u where uu: "is_unit u" and j: "join m u m" by blast
  have "u \<in> y" using ey uu unfolding derivable1_def emp_def by blast
  with j xm show "m \<in> {m. \<exists>m1 m2. join m1 m2 m \<and> m1 \<in> x \<and> m2 \<in> y}"
    by blast
qed

lemma derivable1s_emp_sepcon_unfold:
  "x |-- z \<Longrightarrow> emp |-- y \<Longrightarrow> x |-- z \<star>\<^sub>p y"
  by (blast intro: derivable1_trans derivable1s_emp_l_unfold derivable1_sepcon_mono
      derivable1_refl)

lemma logic_equiv_sepcon_coq_prop_andp:
  "P \<star>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p && R) --||--
    (\<lceil>Q\<rceil>\<^sub>p && P) \<star>\<^sub>p R"
  unfolding logic_equiv_def derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma logic_equiv_coq_prop_andp_sepcon:
  "(\<lceil>P\<rceil>\<^sub>p && Q) \<star>\<^sub>p R --||--
    \<lceil>P\<rceil>\<^sub>p && (Q \<star>\<^sub>p R)"
  unfolding logic_equiv_def derivable1_def sepcon_def andp_def coq_prop_def by blast

lemma logic_equiv_coq_prop_andp_sepcon_truep:
  "P \<star>\<^sub>p \<lceil>Q\<rceil>\<^sub>p --||--
    (\<lceil>Q\<rceil>\<^sub>p && P) \<star>\<^sub>p TT"
  unfolding logic_equiv_def derivable1_def sepcon_def andp_def coq_prop_def truep_def
  by blast

lemma derivable1s_ex_l_unfold:
  "(\<exists>x. P x |-- Q) \<Longrightarrow> allp P |-- Q"
  unfolding derivable1_def allp_def by blast

lemma derivable1_exp_allp_swap:
  "exp (\<lambda>x. allp (\<lambda>y. P x y)) |--
    allp (\<lambda>y. exp (\<lambda>x. P x y))"
  unfolding derivable1_def exp_def allp_def by blast

lemma derivable1_allp_allp_swap:
  "allp (\<lambda>x. allp (\<lambda>y. P x y)) |--
    allp (\<lambda>y. allp (\<lambda>x. P x y))"
  unfolding derivable1_def allp_def by blast

lemma logic_equiv_exp_andp:
  "exp P && Q --||-- exp (\<lambda>x. P x && Q)"
  unfolding logic_equiv_def derivable1_def andp_def exp_def by blast

lemma logic_equiv_exp_sepcon:
  "exp P \<star>\<^sub>p Q --||-- exp (\<lambda>x. P x \<star>\<^sub>p Q)"
  unfolding logic_equiv_def derivable1_def sepcon_def exp_def by blast

lemma logic_equiv_wand:
  "x --||-- x' \<Longrightarrow> y --||-- y' \<Longrightarrow>
    x -\<star>\<^sub>p y --||-- x' -\<star>\<^sub>p y'"
  unfolding logic_equiv_def derivable1_def wand_def by blast

lemma derivable1_wand_elim1:
  "(x -\<star>\<^sub>p y) \<star>\<^sub>p x |-- y"
  unfolding derivable1_def sepcon_def wand_def by blast

lemma derivable1_wand_elim2:
  "x \<star>\<^sub>p (x -\<star>\<^sub>p y) |-- y"
  unfolding derivable1_def sepcon_def wand_def by (blast intro: join_comm)

lemma logic_equiv_orp_proper:
  "Proper (logic_equiv \<Rightarrow>\<^sub>r logic_equiv \<Rightarrow>\<^sub>r logic_equiv) orp"
  unfolding Proper_def respectful_def logic_equiv_def derivable1_def orp_def by blast

lemma logic_equiv_andp_proper:
  "Proper (logic_equiv \<Rightarrow>\<^sub>r logic_equiv \<Rightarrow>\<^sub>r logic_equiv) andp"
  unfolding Proper_def respectful_def logic_equiv_def derivable1_def andp_def by blast

lemma provable_iffp_rewrite:
  "RewriteRelation (\<lambda>x y. \<turnstile>\<^sub>p (x <--> y))"
  unfolding RewriteRelation_def by simp

lemma derivable1s_impp_proper:
  "Proper ((\<lambda>x y. y |-- x) \<Rightarrow>\<^sub>r derivable1 \<Rightarrow>\<^sub>r derivable1) impp"
  unfolding Proper_def respectful_def derivable1_def impp_def by blast

lemma Derivable_impp_rewrite:
  "RewriteRelation derivable1"
  unfolding RewriteRelation_def by simp

lemma derivable1_refl_instance:
  "Reflexive derivable1"
  unfolding Reflexive_def by (rule allI, rule derivable1_refl)

lemma derivable1_trans_instance:
  "Transitive derivable1"
  unfolding Transitive_def by (blast intro: derivable1_trans)

lemma derivable1_sepcon_iter_sepcon1:
  "iter_sepcon xs \<star>\<^sub>p iter_sepcon ys |-- iter_sepcon (xs @ ys)"
  by (rule ProofTheory.itersepcon_app1
      [OF isabelle_BasicDeduction isabelle_SepconDeduction
        isabelle_EmpDeduction isabelle_IterSepconDeduction_left])

lemma derivable1_sepcon_iter_sepcon2:
  "iter_sepcon (xs @ ys) |-- iter_sepcon xs \<star>\<^sub>p iter_sepcon ys"
  by (rule ProofTheory.itersepcon_app2
      [OF isabelle_BasicDeduction isabelle_SepconDeduction
        isabelle_EmpDeduction isabelle_IterSepconDeduction_left])

lemmas [demo932_instances] =
  provable_impp_refl_instance
  provable_proper_impp
  provables_impp_proper_impp
  provables_andp_proper_impp
  provables_orp_proper_impp
  provable_iffp_equiv
  provable_proper_iffp
  provables_impp_proper_iffp
  provables_andp_proper_iffp
  provables_orp_proper_iffp
  provables_iffp_proper_iffp
  provables_sepcon_proper_impp
  provables_sepcon_proper_iffp
  logic_equiv_sepcon_proper
  logic_equiv_refl_instance
  logic_equiv_symm_instance
  logic_equiv_trans_instance
  derivable1_proper_derivable1
  logic_equiv_proper_logic_equiv
  logic_equiv_proper_derivable1
  derivable1s_andp_proper
  derivable1s_orp_proper
  derivable1s_sepcon_proper
  logic_equiv_wand_proper
  derivable1s_wand_proper
  logic_equiv_orp_proper
  logic_equiv_andp_proper
  provable_iffp_rewrite
  derivable1s_impp_proper
  Derivable_impp_rewrite
  derivable1_refl_instance
  derivable1_trans_instance

end

locale LogicTheoremSig' = LogicTheoremSig join is_unit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"

context LogicTheoremSig'
begin

text \<open>
  Rocq's M and L instances package associated types; J, U, the language
  instances, and GammaD1/GammaP/GammaE package operations without laws.
  HOL passes the carriers as @{typ 'm} and @{typ "'m Model_L"}, while the
  operations are already the locale parameters and definitions above.  The
  payload-free term wrappers are retained as transparent source-named
  definitions.  Associated-type witnesses M and L remain abbreviations because
  HOL carries those source fields as types.  Instances with observable laws
  remain as source-named locale facts.
\<close>

abbreviation M where "M \<equiv> TYPE('m)"
abbreviation L where "L \<equiv> TYPE('m Model_L)"
definition J where "J = join"
definition U where "U = is_unit"
definition sepconL where "sepconL = sepcon"
definition wandL where "wandL = wand"
definition orpL where "orpL = orp"
definition andpL where "andpL = andp"
definition minL where "minL = impp"
definition expL where "expL = exp"
definition allpL where "allpL = allp"
definition empL where "empL = emp"
definition coq_prop_L where "coq_prop_L = coq_prop"
definition truepL where "truepL = TT"
definition iter_sepcon_L where "iter_sepcon_L = iter_sepcon"
definition iffpL where "iffpL = iffp"
definition GammaD1 where "GammaD1 = derivable1"
definition GammaP where "GammaP = provable"
definition GammaE where "GammaE = logic_equiv"

lemmas demo932_instance_unfolds =
  J_def U_def sepconL_def wandL_def orpL_def andpL_def minL_def expL_def
  allpL_def empL_def coq_prop_L_def truepL_def iter_sepcon_L_def iffpL_def
  GammaD1_def GammaP_def GammaE_def

lemma J_SA: "SeparationAlgebra join"
proof
  fix m1 m2 m
  assume "join m1 m2 m"
  then show "join m2 m1 m" by (rule join_comm)
next
  fix mx my mz mxy mxyz
  assume "join mx my mxy" and "join mxy mz mxyz"
  then show "\<exists>myz. join my mz myz \<and> join mx myz mxyz"
    by (rule join_assoc)
qed


sublocale J_SA: SeparationAlgebra "join"
  by (rule J_SA)





lemma UJR: "UnitJoinRelation is_unit join"
proof
  fix n
  show "\<exists>u. is_unit u \<and> join n u n" by (rule unit_join)
next
  fix n m u
  assume "is_unit u" and "join n u m"
  then show "n = m" by (rule unit_spec)
qed


sublocale UJR: UnitJoinRelation "is_unit" "join"
  by (rule UJR)





lemma sepconDef_join:
  "SepconDefinition_Join join sepcon"
  by standard (simp add: DerivedNamesSig.sepcon_def WeakSemantics_sepcon_def)


sublocale sepconDef_join: SepconDefinition_Join "join" "sepcon"
  by (rule sepconDef_join)



lemma wandDef_join:
  "WandDefinition_Join join wand"
  by standard (simp add: DerivedNamesSig.wand_def WeakSemantics_wand_def)


sublocale wandDef_join: WandDefinition_Join "join" "wand"
  by (rule wandDef_join)



lemma orpDef_model:
  "OrpDefinition_Model orp"
  by standard (simp add: DerivedNamesSig.orp_def)


sublocale orpDef_model: OrpDefinition_Model "orp"
  by (rule orpDef_model)



lemma andpDef_model:
  "AndpDefinition_Model andp"
  by standard (simp add: DerivedNamesSig.andp_def)


sublocale andpDef_model: AndpDefinition_Model "andp"
  by (rule andpDef_model)



lemma imppDef_model:
  "ImppDefinition_Model impp"
  by standard (simp add: DerivedNamesSig.impp_def)


sublocale imppDef_model: ImppDefinition_Model "impp"
  by (rule imppDef_model)



lemma expDef_model:
  "ExpDefinition_Model (exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by standard (simp add: DerivedNamesSig.exp_def)


sublocale expDef_model: ExpDefinition_Model "(exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by (rule expDef_model)



lemma allpDef_model:
  "AllpDefinition_Model (allp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by standard (simp add: DerivedNamesSig.allp_def)


sublocale allpDef_model: AllpDefinition_Model "(allp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by (rule allpDef_model)



lemma empDef_unit:
  "EmpDefinition_Unit is_unit emp"
  by standard (simp add: DerivedNamesSig.emp_def EmpSemantics_emp_def)


sublocale empDef_unit: EmpDefinition_Unit "is_unit" "emp"
  by (rule empDef_unit)



lemma coqpropDef_model:
  "CoqPropDefinition_Model coq_prop"
  by standard (simp add: DerivedNamesSig.coq_prop_def)


sublocale coqpropDef_model: CoqPropDefinition_Model "coq_prop"
  by (rule coqpropDef_model)



lemma truepDef_model:
  "TrueDefinition_Model truep"
  by standard (simp add: DerivedNamesSig.truep_def)


sublocale truepDef_model: TrueDefinition_Model "truep"
  by (rule truepDef_model)



lemma iter_sepcon_DL:
  "IterSepconDefinition_left sepcon emp iter_sepcon"
  by standard (simp add: DerivedNamesSig.iter_sepcon_def)


sublocale iter_sepcon_DL: IterSepconDefinition_left "sepcon" "emp" "iter_sepcon"
  by (rule iter_sepcon_DL)



lemma iffpDef:
  "IffDefinition_And_Imp iffp andp impp"
proof (rule IffDefinition_And_Imp.intro)
  fix x y
  show "(x <--> y) = ((x \<longrightarrow>\<^sub>p y) && (y \<longrightarrow>\<^sub>p x))"
    by (simp add: DerivedNamesSig.iffp_def)
qed


sublocale iffpDef: IffDefinition_And_Imp "iffp" "andp" "impp"
  by (rule iffpDef)





lemma derivable1Def_model:
  "Derivable1Definition_Model derivable1"
  by standard (simp add: DerivedNamesSig.derivable1_def)


sublocale derivable1Def_model: Derivable1Definition_Model "derivable1"
  by (rule derivable1Def_model)



lemma GammaPD1:
  "ProvableFromDerivable1 impp provable derivable1"
  by standard (simp add: DerivedNamesSig.provable_def)


sublocale GammaPD1: ProvableFromDerivable1 "impp" "provable" "derivable1"
  by (rule GammaPD1)



lemma GammaED1:
  "EquivDerivable1 derivable1 logic_equiv"
  by standard (simp add: DerivedNamesSig.logic_equiv_def)


sublocale GammaED1: EquivDerivable1 "derivable1" "logic_equiv"
  by (rule GammaED1)



lemma sepconD:
  "SepconDeduction sepcon derivable1"
  by (rule isabelle_SepconDeduction)


sublocale sepconD: SepconDeduction "sepcon" "derivable1"
  by (rule sepconD)



lemma wandD:
  "WandDeduction sepcon wand derivable1"
  by standard (rule derivable1s_wand_sepcon_adjoint)


sublocale wandD: WandDeduction "sepcon" "wand" "derivable1"
  by (rule wandD)



lemma adjD:
  "ImpAndAdjointDeduction impp andp derivable1"
  by standard (rule derivable1s_impp_andp_adjoint)


sublocale adjD: ImpAndAdjointDeduction "impp" "andp" "derivable1"
  by (rule adjD)



lemma andpD:
  "AndDeduction andp derivable1"
  by (rule isabelle_AndDeduction)


sublocale andpD: AndDeduction "andp" "derivable1"
  by (rule andpD)



lemma expD:
  "ShallowExistsDeduction (exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L) derivable1"
proof
  fix P Q x
  assume "P |-- (Q x)"
  then show "P |-- (exp Q)" by (rule derivable1s_exp_r)
next
  fix P Q
  assume "\<And>x. ((P x) |-- Q)"
  then show "(exp P) |-- Q" by (rule derivable1s_exp_l)
qed


sublocale expD: ShallowExistsDeduction "(exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)" "derivable1"
  by (rule expD)





lemma allpD:
  "ShallowForallDeduction (allp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L) derivable1"
proof
  fix P Q
  assume "\<And>x. (P |-- (Q x))"
  then show "P |-- (allp Q)" by (rule derivable1s_allp_r)
next
  fix P Q x
  assume "(P x) |-- Q"
  then show "(allp P) |-- Q" by (rule derivable1s_allp_l)
qed


sublocale allpD: ShallowForallDeduction "(allp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)" "derivable1"
  by (rule allpD)





lemma bD:
  "BasicDeduction derivable1"
  by (rule isabelle_BasicDeduction)


sublocale bD: BasicDeduction "derivable1"
  by (rule bD)



lemma exp_andpD:
  "deduction_exp_and (exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L) andp derivable1"
proof
  fix P Q
  show "((exp P) && Q) |-- (exp (\<lambda>x. ((P x) && Q)))"
    by (rule derivable1_exp_andp_l)
next
  fix P Q
  show "(P && (exp Q)) |-- (exp (\<lambda>x. (P && (Q x))))"
    by (rule derivable1_andp_exp_l)
qed


sublocale exp_andpD: deduction_exp_and "(exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)" "andp" "derivable1"
  by (rule exp_andpD)





lemma iter_sepcon_D1L:
  "IterSepconDeduction_left sepcon emp iter_sepcon derivable1"
  by (rule isabelle_IterSepconDeduction_left)


sublocale iter_sepcon_D1L: IterSepconDeduction_left "sepcon" "emp" "iter_sepcon" "derivable1"
  by (rule iter_sepcon_D1L)



lemma exp_sepconD:
  "deduction_exp_sepcon (exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)
    sepcon derivable1"
proof
  fix P Q
  show "((exp P) \<star>\<^sub>p Q) |-- (exp (\<lambda>x. ((P x) \<star>\<^sub>p Q)))"
    by (rule derivable1_exp_sepcon_l)
next
  fix P Q
  show "(P \<star>\<^sub>p (exp Q)) |-- (exp (\<lambda>x. (P \<star>\<^sub>p (Q x))))"
    by (rule derivable1_sepcon_exp_l)
qed


sublocale exp_sepconD: deduction_exp_sepcon "(exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)" "sepcon" "derivable1"
  by (rule exp_sepconD)





lemma minD:
  "MinimumDeduction impp derivable1"
proof
  fix x y z
  assume "x |-- (y \<longrightarrow>\<^sub>p z)" and "x |-- y"
  then show "x |-- z" by (rule derivable1s_modus_ponens)
next
  fix x y z
  assume "(x \<longrightarrow>\<^sub>p y) |-- z"
  then show "x |-- (y \<longrightarrow>\<^sub>p z)" by (rule derivable1s_impp_intros)
next
  fix x y
  show "x |-- (y \<longrightarrow>\<^sub>p y)" by (rule derivable1_impp_refl)
next
  fix x y
  show "x |-- (y \<longrightarrow>\<^sub>p x)" by (rule derivable1_axiom1)
next
  fix x y z
  show "(x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p z)) |-- ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p z))"
    by (rule derivable1_axiom2)
qed


sublocale minD: MinimumDeduction "impp" "derivable1"
  by (rule minD)





lemma empD:
  "EmpDeduction sepcon emp derivable1"
  by (rule isabelle_EmpDeduction)


sublocale empD: EmpDeduction "sepcon" "emp" "derivable1"
  by (rule empD)



lemma iter_sepcon_f:
  "IterSepconFlatten iter_sepcon derivable1"
  by standard (rule derivable1_iter_sepcon_flatten)


sublocale iter_sepcon_f: IterSepconFlatten "iter_sepcon" "derivable1"
  by (rule iter_sepcon_f)



lemma coq_prop_D:
  "CoqPropDeduction truep coq_prop derivable1"
proof
  fix P x
  assume P
  then show "x |-- (\<lceil>P\<rceil>\<^sub>p)" by (rule derivable1s_coq_prop_r)
next
  fix P x
  assume "P \<Longrightarrow> ((TT) |-- x)"
  then show "(\<lceil>P\<rceil>\<^sub>p) |-- x" by (rule derivable1s_coq_prop_l)
qed


sublocale coq_prop_D: CoqPropDeduction "truep" "coq_prop" "derivable1"
  by (rule coq_prop_D)





lemma truepD:
  "TrueDeduction truep derivable1"
  by standard (rule derivable1_truep_intros)


sublocale truepD: TrueDeduction "truep" "derivable1"
  by (rule truepD)



lemma sap:
  "sepcon_andp_prop sepcon andp coq_prop derivable1"
  by (rule isabelle_sepcon_andp_prop)


sublocale sap: sepcon_andp_prop "sepcon" "andp" "coq_prop" "derivable1"
  by (rule sap)



lemma sap_ext:
  "sepcon_andp_prop_ext sepcon andp coq_prop derivable1"
  by (rule isabelle_sepcon_andp_prop_ext)


sublocale sap_ext: sepcon_andp_prop_ext "sepcon" "andp" "coq_prop" "derivable1"
  by (rule sap_ext)



lemma isap:
  "Iter_sepcon_andp_prop iter_sepcon andp coq_prop derivable1"
  by standard (rule derivable1_iter_sepcon_coq_prop_andp_l)


sublocale isap: Iter_sepcon_andp_prop "iter_sepcon" "andp" "coq_prop" "derivable1"
  by (rule isap)



lemma bE:
  "BasicLogicEquiv logic_equiv"
proof
  fix x
  show "x --||-- x" by (rule logic_equiv_refl)
next
  fix x y
  assume "x --||-- y"
  then show "y --||-- x" by (rule logic_equiv_symm)
next
  fix x y z
  assume "x --||-- y" and "y --||-- z"
  then show "x --||-- z" by (rule logic_equiv_trans)
qed


sublocale bE: BasicLogicEquiv "logic_equiv"
  by (rule bE)





lemma orpD:
  "OrDeduction orp derivable1"
proof
  fix x y
  show "x |-- (x || y)" by (rule derivable1_orp_intros1)
next
  fix x y
  show "y |-- (x || y)" by (rule derivable1_orp_intros2)
next
  fix x y z
  assume "x |-- z" and "y |-- z"
  then show "(x || y) |-- z" by (rule derivable1_orp_elim)
qed


sublocale orpD: OrDeduction "orp" "derivable1"
  by (rule orpD)





lemma iffpD:
  "IffDeduction impp iffp derivable1"
proof
  fix x y
  show "(x \<longrightarrow>\<^sub>p y) |-- ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y))"
    by (rule derivable1_iffp_intros)
next
  fix x y
  show "(x <--> y) |-- (x \<longrightarrow>\<^sub>p y)" by (rule derivable1_iffp_elim1)
next
  fix x y
  show "(x <--> y) |-- (y \<longrightarrow>\<^sub>p x)" by (rule derivable1_iffp_elim2)
qed


sublocale iffpD: IffDeduction "impp" "iffp" "derivable1"
  by (rule iffpD)





lemma sepcon_orp_D:
  "SepconOrDeduction orp sepcon derivable1"
  by standard (rule derivable1_orp_sepcon_l)


sublocale sepcon_orp_D: SepconOrDeduction "orp" "sepcon" "derivable1"
  by (rule sepcon_orp_D)



lemma andpE:
  "AndLogicEquiv andp logic_equiv"
proof
  fix x1 x2 y1 y2
  assume "x1 --||-- x2" and "y1 --||-- y2"
  then show "(x1 && y1) --||-- (x2 && y2)"
    by (rule logic_equiv_andp_congr)
next
  fix x y
  show "(x && y) --||-- (y && x)" by (rule logic_equiv_andp_comm)
next
  fix x y z
  show "((x && y) && z) --||-- (x && (y && z))"
    by (rule logic_equiv_andp_assoc)
qed


sublocale andpE: AndLogicEquiv "andp" "logic_equiv"
  by (rule andpE)





lemma orpE:
  "OrLogicEquiv orp logic_equiv"
proof
  fix x1 x2 y1 y2
  assume "x1 --||-- x2" and "y1 --||-- y2"
  then show "(x1 || y1) --||-- (x2 || y2)"
    by (rule logic_equiv_orp_congr)
next
  fix x y
  show "(x || y) --||-- (y || x)" by (rule logic_equiv_orp_comm)
next
  fix x y z
  show "((x || y) || z) --||-- (x || (y || z))"
    by (rule logic_equiv_orp_assoc)
qed


sublocale orpE: OrLogicEquiv "orp" "logic_equiv"
  by (rule orpE)





lemma sepconE:
  "SepconLogicEquiv_weak_iffp sepcon logic_equiv"
proof
  fix x y
  show "(x \<star>\<^sub>p y) --||-- (y \<star>\<^sub>p x)" by (rule logic_equiv_sepcon_comm)
next
  fix x y z
  show "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) --||-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
    by (rule logic_equiv_sepcon_assoc)
qed


sublocale sepconE: SepconLogicEquiv_weak_iffp "sepcon" "logic_equiv"
  by (rule sepconE)





lemma truepandpE:
  "TrueAndLogicEquiv andp truep logic_equiv"
proof
  fix x
  show "(x && (TT)) --||-- x" by (rule logic_equiv_andp_truep)
next
  fix x
  show "((TT) && x) --||-- x" by (rule logic_equiv_truep_andp)
qed


sublocale truepandpE: TrueAndLogicEquiv "andp" "truep" "logic_equiv"
  by (rule truepandpE)





lemma empE:
  "EmpLogicEquiv_iffp sepcon emp logic_equiv"
  by standard (rule logic_equiv_sepcon_emp)


sublocale empE: EmpLogicEquiv_iffp "sepcon" "emp" "logic_equiv"
  by (rule empE)



lemma GammaD1P:
  "Derivable1FromProvable impp provable derivable1"
proof
  fix x y
  show "(x |-- y) \<longleftrightarrow> (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
    by (rule "__derivable1_provable")
qed


sublocale GammaD1P: Derivable1FromProvable "impp" "provable" "derivable1"
  by (rule GammaD1P)





lemma minAX:
  "MinimumAxiomatization impp provable"
  by (rule isabelle_MinimumAxiomatization)


sublocale minAX: MinimumAxiomatization "impp" "provable"
  by (rule minAX)



lemma iter_sepcon_AXL:
  "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
proof
  fix xs
  show "\<turnstile>\<^sub>p ((iter_sepcon xs) \<longrightarrow>\<^sub>p (foldl sepcon emp xs))"
    by (rule provable_iter_sepcon_derives)
next
  fix xs
  show "\<turnstile>\<^sub>p ((foldl sepcon emp xs) \<longrightarrow>\<^sub>p (iter_sepcon xs))"
    by (rule provable_derives_iter_sepcon)
qed


sublocale iter_sepcon_AXL: IterSepconAxiomatization_left "impp" "sepcon" "emp" "iter_sepcon" "provable"
  by (rule iter_sepcon_AXL)





lemma andpAX:
  "AndAxiomatization impp andp provable"
proof
  fix x y
  show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x && y)))" by (rule provable_andp_intros)
next
  fix x y
  show "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p x)" by (rule provable_andp_elim1)
next
  fix x y
  show "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p y)" by (rule provable_andp_elim2)
qed


sublocale andpAX: AndAxiomatization "impp" "andp" "provable"
  by (rule andpAX)





lemma iffpAX:
  "IffAxiomatization impp iffp provable"
proof
  fix x y
  show "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (x <--> y)))"
    by (rule provable_iffp_intros)
next
  fix x y
  show "\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))" by (rule provable_iffp_elim1)
next
  fix x y
  show "\<turnstile>\<^sub>p ((x <--> y) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))" by (rule provable_iffp_elim2)
qed


sublocale iffpAX: IffAxiomatization "impp" "iffp" "provable"
  by (rule iffpAX)





lemma orpAX:
  "OrAxiomatization impp orp provable"
proof
  fix x y
  show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x || y))" by (rule provable_orp_intros1)
next
  fix x y
  show "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p (x || y))" by (rule provable_orp_intros2)
next
  fix x y z
  show "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((y \<longrightarrow>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<longrightarrow>\<^sub>p z)))"
    by (rule provable_orp_elim)
qed


sublocale orpAX: OrAxiomatization "impp" "orp" "provable"
  by (rule orpAX)





lemma sepconAX:
  "SepconAxiomatization impp sepcon provable"
proof
  fix x y
  show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p x))"
    by (rule provable_sepcon_comm_impp)
next
  fix x y z
  show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
    by (rule provable_sepcon_assoc1)
next
  fix x1 x2 y1 y2
  assume "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" and "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
  then show "\<turnstile>\<^sub>p ((x1 \<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<star>\<^sub>p y2))"
    by (rule provable_sepcon_mono)
qed


sublocale sepconAX: SepconAxiomatization "impp" "sepcon" "provable"
  by (rule sepconAX)





lemma coq_prop_AX:
  "CoqPropAxiomatization impp coq_prop provable"
proof
  fix P
  assume P
  then show "\<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p)" by (rule provables_coq_prop_intros)
next
  fix P x
  assume "P \<Longrightarrow> (\<turnstile>\<^sub>p x)"
  then show "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p x)" by (rule provables_coq_prop_elim)
qed


sublocale coq_prop_AX: CoqPropAxiomatization "impp" "coq_prop" "provable"
  by (rule coq_prop_AX)





end

end






















































