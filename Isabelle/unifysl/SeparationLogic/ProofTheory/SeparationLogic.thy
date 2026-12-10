theory SeparationLogic
  imports
    "../../MetaLogicInj/ProofTheory/ProofRules"
    "../../GeneralLogic/ProofTheory/ProofTheoryPatternsD1"
    "../../PropositionalLogic/ProofTheory/Intuitionistic"
    "../SeparationLogicSyntax"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ProofTheory/SeparationLogic.v
  Rocq SHA-256: 03A0E09C2D0E5C14DB6A7689278B4B5667814C6FB593DB51BA4727CE66E19DF8
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ProofTheory/SeparationLogic.lean
  Lean SHA-256: B7293EF6813D63C8205A5CE66395665D22136B5AC1C1D7707670684C70B360BB

  The source proof-system classes are kept as independent locales.  This
  first declaration block follows the Rocq order; derived rules follow it.
\<close>

locale SepconAxiomatization =
  MinimumLanguage impp + SepconLanguage sepcon + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_sepcon_comm_impp: "\<And>x y. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p x)))"
    and provable_sepcon_assoc1:
      "\<And>x y z. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z)))"
    and provable_sepcon_mono:
      "\<And>x1 x2 y1 y2. (\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)) \<Longrightarrow> (\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)) \<Longrightarrow>
        (\<turnstile>\<^sub>p ((x1 \<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<star>\<^sub>p y2)))"

locale SepconOrAxiomatization =
  MinimumLanguage impp + OrLanguage orp + SepconLanguage sepcon + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool" +
  assumes provable_orp_sepcon_derives:
    "\<And>x y z. (\<turnstile>\<^sub>p (((x || y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z))))"

locale SepconCoqPropAxiomatization =
  MinimumLanguage impp + AndLanguage andp + IffLanguage iffp + CoqPropLanguage coq_prop + SepconLanguage sepcon + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and coq_prop :: "bool \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool" +
  assumes provable_coq_prop_andp_sepcon1:
    "\<And>P Q R. (\<turnstile>\<^sub>p ((((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R) <--> ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R))))"

locale SepconFalseAxiomatization =
  MinimumLanguage impp + FalseLanguage falsep + SepconLanguage sepcon + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and falsep :: 'e
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool" +
  assumes provable_falsep_sepcon_derives: "\<And>x. (\<turnstile>\<^sub>p ((FF \<star>\<^sub>p x) \<longrightarrow>\<^sub>p FF))"

locale EmpAxiomatization =
  MinimumLanguage impp + SepconLanguage sepcon + EmpLanguage emp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e and provable :: "'e \<Rightarrow> bool" +
  assumes provable_sepcon_emp_derives: "\<And>x. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p x))"
    and provable_derives_sepcon_emp: "\<And>x. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<star>\<^sub>p emp)))"

locale WandAxiomatization =
  MinimumLanguage impp + SepconLanguage sepcon + WandLanguage wand + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and wand :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool" +
  assumes provables_wand_sepcon_adjoint:
    "\<And>x y z. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p z)) \<longleftrightarrow> (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (y -\<star>\<^sub>p z)))"

locale ExtSeparationLogic =
  MinimumLanguage impp + TrueLanguage truep + SepconLanguage sepcon + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and truep :: 'e
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool" +
  assumes provable_derives_sepcon_truep: "\<And>x. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<star>\<^sub>p TT)))"

locale NonsplitEmpSeparationLogic =
  MinimumLanguage impp + AndLanguage andp + TrueLanguage truep + SepconLanguage sepcon + EmpLanguage emp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and truep :: 'e and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and emp :: 'e
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_sepcon_truep_andp_emp_derives:
    "\<And>x. (\<turnstile>\<^sub>p (((x \<star>\<^sub>p TT) && emp) \<longrightarrow>\<^sub>p x))"

locale DupEmpSeparationLogic =
  MinimumLanguage impp + AndLanguage andp + SepconLanguage sepcon + EmpLanguage emp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and emp :: 'e
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_emp_dup: "\<And>x. (\<turnstile>\<^sub>p ((x && emp) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p x)))"

locale MallocFreeSeparationLogic =
  MinimumLanguage impp + AndLanguage andp + TrueLanguage truep + SepconLanguage sepcon + EmpLanguage emp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and truep :: 'e and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and emp :: 'e
    and provable :: "'e \<Rightarrow> bool" +
  assumes MallocFreeSeparationLogic_NonsplitEmpSeparationLogic:
      "NonsplitEmpSeparationLogic impp andp truep sepcon emp provable"
    and MallocFreeSeparationLogic_DupEmpSeparationLogic:
      "DupEmpSeparationLogic impp andp sepcon emp provable"

locale GarbageCollectSeparationLogic =
  MinimumLanguage impp + SepconLanguage sepcon + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_sepcon_elim1: "\<And>x y. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p x))"

locale SepconDeduction =
  SepconLanguage sepcon + Derivable1 derivable1
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_sepcon_comm: "\<And>x y. ((x \<star>\<^sub>p y) |-- (y \<star>\<^sub>p x))"
    and derivable1_sepcon_assoc1:
      "\<And>x y z. ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
    and derivable1_sepcon_mono:
      "\<And>x1 x2 y1 y2. (x1 |-- x2) \<Longrightarrow> (y1 |-- y2) \<Longrightarrow>
        ((x1 \<star>\<^sub>p y1) |-- (x2 \<star>\<^sub>p y2))"

locale SepconOrDeduction =
  OrLanguage orp + SepconLanguage sepcon + Derivable1 derivable1
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_orp_sepcon_l:
    "\<And>x y z. (((x || y) \<star>\<^sub>p z) |-- ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z)))"

locale SepconFalseDeduction =
  FalseLanguage falsep + SepconLanguage sepcon + Derivable1 derivable1
  for falsep :: 'e and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_falsep_sepcon_l: "\<And>x. ((FF \<star>\<^sub>p x) |-- FF)"

locale EmpDeduction =
  SepconLanguage sepcon + EmpLanguage emp + Derivable1 derivable1
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and emp :: 'e
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_sepcon_emp_l: "\<And>x. ((x \<star>\<^sub>p emp) |-- x)"
    and derivable1_sepcon_emp_r: "\<And>x. (x |-- (x \<star>\<^sub>p emp))"

locale WandDeduction =
  SepconLanguage sepcon + WandLanguage wand + Derivable1 derivable1
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and wand :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1s_wand_sepcon_adjoint:
    "\<And>x y z. ((x \<star>\<^sub>p y) |-- z) \<longleftrightarrow> (x |-- (y -\<star>\<^sub>p z))"

locale ExtSeparationLogicDeduction =
  TrueLanguage truep + SepconLanguage sepcon + Derivable1 derivable1
  for truep :: 'e and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_sepcon_truep_r: "\<And>x. (x |-- (x \<star>\<^sub>p TT))"

locale NonsplitEmpSeparationLogicDeduction =
  AndLanguage andp + TrueLanguage truep + SepconLanguage sepcon + EmpLanguage emp + Derivable1 derivable1
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and truep :: 'e
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and emp :: 'e
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_sepcon_truep_andp_emp_l:
    "\<And>x. (((x \<star>\<^sub>p TT) && emp) |-- x)"

locale DupEmpSeparationLogicDeduction =
  AndLanguage andp + SepconLanguage sepcon + EmpLanguage emp + Derivable1 derivable1
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_emp_dup: "\<And>x. ((x && emp) |-- (x \<star>\<^sub>p x))"

locale GarbageCollectSeparationLogicDeduction =
  SepconLanguage sepcon + Derivable1 derivable1
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_sepcon_elim1: "\<And>x y. ((x \<star>\<^sub>p y) |-- x)"

context
  fixes derivable1 sepcon
  assumes S: "SepconDeduction sepcon derivable1"
begin
interpretation S: SepconDeduction sepcon derivable1 by fact

lemma derivable1_sepcon_Comm:
  shows "ProofTheoryPatternsD1.Commutativity derivable1 sepcon"
proof -
  show ?thesis by standard (rule S.derivable1_sepcon_comm)
qed

lemma derivable1_sepcon_Mono:
  shows "ProofTheoryPatternsD1.Monotonicity derivable1 sepcon"
proof -
  show ?thesis by standard (rule S.derivable1_sepcon_mono)
qed

end

context
  fixes derivable1 sepcon
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
begin
notation derivable1 (infix "|--" 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)

interpretation S: SepconDeduction sepcon derivable1 by fact
interpretation B: BasicDeduction derivable1 by fact

lemma derivable1_sepcon_Assoc:
  shows "ProofTheoryPatternsD1.Associativity derivable1 sepcon"
proof -
  have C: "ProofTheoryPatternsD1.Commutativity derivable1 sepcon"
    by (rule derivable1_sepcon_Comm[OF S])
  have M: "ProofTheoryPatternsD1.Monotonicity derivable1 sepcon"
    by (rule derivable1_sepcon_Mono[OF S])
  show ?thesis
    by (rule ProofTheoryPatternsD1.Build_Associativity1[OF B C M])
      (rule S.derivable1_sepcon_assoc1)
qed

lemma derivable1_sepcon_assoc2:
  shows "((x \<star>\<^sub>p y) \<star>\<^sub>p z) |-- (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
proof -
  interpret A: ProofTheoryPatternsD1.Associativity derivable1 sepcon
    by (rule derivable1_sepcon_Assoc)
  show ?thesis by (rule A.prodp_assoc2)
qed

lemma orp_sepcon_right:
  fixes orp (infixl "||" 60)
  assumes O: "OrDeduction orp derivable1"
  shows "((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z)) |-- ((x || y) \<star>\<^sub>p z)"
proof -
  interpret O: OrDeduction orp derivable1 by fact
  have l: "(x \<star>\<^sub>p z) |-- ((x || y) \<star>\<^sub>p z)"
    by (rule S.derivable1_sepcon_mono[OF O.derivable1_orp_intros1 B.derivable1_refl])
  have r: "(y \<star>\<^sub>p z) |-- ((x || y) \<star>\<^sub>p z)"
    by (rule S.derivable1_sepcon_mono[OF O.derivable1_orp_intros2 B.derivable1_refl])
  show ?thesis by (rule O.derivable1_orp_elim[OF l r])
qed

end

lemmas derivable1_orp_sepcon_r = orp_sepcon_right

context
  fixes derivable1 orp sepcon
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and O: "OrDeduction orp derivable1"
begin
notation derivable1 (infix "|--" 40)
notation orp (infixl "||" 60)
notation sepcon (infixl "\<star>\<^sub>p" 65)

interpretation B: BasicDeduction derivable1 by fact
interpretation S: SepconDeduction sepcon derivable1 by fact
interpretation O: OrDeduction orp derivable1 by fact

lemma derivable1_sepcon_orp_l:
  assumes SO: "SepconOrDeduction orp sepcon derivable1"
  shows "(z \<star>\<^sub>p (x || y)) |-- ((z \<star>\<^sub>p x) || (z \<star>\<^sub>p y))"
proof -
  interpret SO: SepconOrDeduction orp sepcon derivable1 by fact
  have first: "(z \<star>\<^sub>p (x || y)) |-- ((x || y) \<star>\<^sub>p z)"
    by (rule S.derivable1_sepcon_comm)
  have distr: "((x || y) \<star>\<^sub>p z) |-- ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z))"
    by (rule SO.derivable1_orp_sepcon_l)
  have xl: "(x \<star>\<^sub>p z) |-- ((z \<star>\<^sub>p x) || (z \<star>\<^sub>p y))"
    by (rule B.derivable1_trans[OF S.derivable1_sepcon_comm O.derivable1_orp_intros1])
  have yl: "(y \<star>\<^sub>p z) |-- ((z \<star>\<^sub>p x) || (z \<star>\<^sub>p y))"
    by (rule B.derivable1_trans[OF S.derivable1_sepcon_comm O.derivable1_orp_intros2])
  have mapped: "((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z)) |-- ((z \<star>\<^sub>p x) || (z \<star>\<^sub>p y))"
    by (rule O.derivable1_orp_elim[OF xl yl])
  have mid: "(z \<star>\<^sub>p (x || y)) |-- ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z))"
    by (rule B.derivable1_trans[OF first distr])
  show ?thesis by (rule B.derivable1_trans[OF mid mapped])
qed

lemma derivable1_sepcon_orp_r:
  shows "((z \<star>\<^sub>p x) || (z \<star>\<^sub>p y)) |-- (z \<star>\<^sub>p (x || y))"
proof -
  have l: "(z \<star>\<^sub>p x) |-- (z \<star>\<^sub>p (x || y))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl O.derivable1_orp_intros1])
  have r: "(z \<star>\<^sub>p y) |-- (z \<star>\<^sub>p (x || y))"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl O.derivable1_orp_intros2])
  show ?thesis by (rule O.derivable1_orp_elim[OF l r])
qed

end

context
  fixes derivable1 logic_equiv orp sepcon
  assumes E: "EquivDerivable1 derivable1 logic_equiv"
    and B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and O: "OrDeduction orp derivable1"
    and SO: "SepconOrDeduction orp sepcon derivable1"
begin
notation derivable1 (infix "|--" 40)
notation logic_equiv (infix "--||--" 39)
notation orp (infixl "||" 60)
notation sepcon (infixl "\<star>\<^sub>p" 65)

interpretation E: EquivDerivable1 derivable1 logic_equiv by fact
interpretation SO: SepconOrDeduction orp sepcon derivable1 by fact

lemma logic_equiv_sepcon_orp:
  shows "(z \<star>\<^sub>p (x || y)) --||-- ((z \<star>\<^sub>p x) || (z \<star>\<^sub>p y))"
proof -
  show ?thesis unfolding E.logic_equiv_derivable1
    by (rule conjI)
      (rule derivable1_sepcon_orp_l[OF B S O SO], rule derivable1_sepcon_orp_r[OF B S O])
qed

lemma logic_equiv_orp_sepcon:
  shows "((x || y) \<star>\<^sub>p z) --||-- ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z))"
proof -
  show ?thesis unfolding E.logic_equiv_derivable1
  proof (rule conjI)
    show "((x || y) \<star>\<^sub>p z) |-- ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z))"
      by (rule SO.derivable1_orp_sepcon_l)
    show "((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z)) |-- ((x || y) \<star>\<^sub>p z)"
      by (rule orp_sepcon_right[OF B S O])
  qed
qed

end

lemma falsep_sepcon_right:
  fixes derivable1 (infix "|--" 40)
    and falsep ("FF")
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes F: "FalseDeduction falsep derivable1"
  shows "FF |-- (FF \<star>\<^sub>p x)"
proof -
  interpret F: FalseDeduction falsep derivable1 by fact
  show ?thesis by (rule F.derivable1_falsep_elim)
qed

lemmas derivable1_falsep_sepcon_r = falsep_sepcon_right

lemma derivable1_sepcon_LU:
  fixes derivable1 (infix "|--" 40)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and E: "EmpDeduction sepcon emp derivable1"
  shows "ProofTheoryPatternsD1.LeftUnit derivable1 emp sepcon"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret S: SepconDeduction sepcon derivable1 by fact
  interpret E: EmpDeduction sepcon emp derivable1 by fact
  show ?thesis
  proof
    fix x
    show "(emp \<star>\<^sub>p x) |-- x"
      by (rule B.derivable1_trans[OF S.derivable1_sepcon_comm E.derivable1_sepcon_emp_l])
    show "x |-- (emp \<star>\<^sub>p x)"
      by (rule B.derivable1_trans[OF E.derivable1_sepcon_emp_r S.derivable1_sepcon_comm])
  qed
qed

lemma derivable1_sepcon_RU:
  assumes E: "EmpDeduction sepcon emp derivable1"
  shows "ProofTheoryPatternsD1.RightUnit derivable1 emp sepcon"
proof -
  interpret E: EmpDeduction sepcon emp derivable1 by fact
  show ?thesis by standard
    (rule E.derivable1_sepcon_emp_l, rule E.derivable1_sepcon_emp_r)
qed

lemma "__logic_equiv_sepcon_comm":
  fixes logic_equiv (infix "--||--" 39)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes E: "EquivDerivable1 derivable1 logic_equiv"
    and S: "SepconDeduction sepcon derivable1"
  shows "(x \<star>\<^sub>p y) --||-- (y \<star>\<^sub>p x)"
proof -
  interpret E: EquivDerivable1 derivable1 logic_equiv by fact
  interpret S: SepconDeduction sepcon derivable1 by fact
  show ?thesis unfolding E.logic_equiv_derivable1
    by (rule conjI; rule S.derivable1_sepcon_comm)
qed

lemma "__logic_equiv_sepcon_assoc":
  fixes logic_equiv (infix "--||--" 39)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and E: "EquivDerivable1 derivable1 logic_equiv"
    and S: "SepconDeduction sepcon derivable1"
  shows "((x \<star>\<^sub>p y) \<star>\<^sub>p z) --||-- (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
proof -
  interpret E: EquivDerivable1 derivable1 logic_equiv by fact
  interpret S: SepconDeduction sepcon derivable1 by fact
  show ?thesis unfolding E.logic_equiv_derivable1
    by (rule conjI)
      (rule derivable1_sepcon_assoc2[OF B S], rule S.derivable1_sepcon_assoc1)
qed

lemma provable_sepcon_emp_logic_equiv:
  fixes derivable1 (infix "|--" 40)
    and logic_equiv (infix "--||--" 39)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes E: "EquivDerivable1 derivable1 logic_equiv"
    and Emp: "EmpDeduction sepcon emp derivable1"
  shows "(x \<star>\<^sub>p emp) --||-- x"
proof -
  interpret E: EquivDerivable1 derivable1 logic_equiv by fact
  interpret Emp: EmpDeduction sepcon emp derivable1 by fact
  show ?thesis unfolding E.logic_equiv_derivable1
  proof (rule conjI)
    show "(x \<star>\<^sub>p emp) |-- x" by (rule Emp.derivable1_sepcon_emp_l)
    show "x |-- (x \<star>\<^sub>p emp)" by (rule Emp.derivable1_sepcon_emp_r)
  qed
qed

context
  fixes derivable1
  assumes B: "BasicDeduction derivable1"
begin
notation derivable1 (infix "|--" 40)

interpretation B: BasicDeduction derivable1 by fact

lemma emp_sepcon_logic_equiv:
  fixes logic_equiv (infix "--||--" 39)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes E: "EquivDerivable1 derivable1 logic_equiv"
    and S: "SepconDeduction sepcon derivable1"
    and Emp: "EmpDeduction sepcon emp derivable1"
  shows "(emp \<star>\<^sub>p x) --||-- x"
proof -
  interpret E: EquivDerivable1 derivable1 logic_equiv by fact
  interpret L: ProofTheoryPatternsD1.LeftUnit derivable1 emp sepcon
    by (rule derivable1_sepcon_LU[OF B S Emp])
  show ?thesis unfolding E.logic_equiv_derivable1
  proof (rule conjI)
    show "(emp \<star>\<^sub>p x) |-- x" by (rule L.left_unit1)
    show "x |-- (emp \<star>\<^sub>p x)" by (rule L.left_unit2)
  qed
qed

lemma derivable1_sepcon_orp_RDistr:
  fixes orp (infixl "||" 60)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes S: "SepconDeduction sepcon derivable1"
    and O: "OrDeduction orp derivable1"
    and SO: "SepconOrDeduction orp sepcon derivable1"
  shows "ProofTheoryPatternsD1.RightDistr derivable1 sepcon orp"
proof -
  interpret SO: SepconOrDeduction orp sepcon derivable1 by fact
  show ?thesis
  proof
    fix x y z
    show "((y || z) \<star>\<^sub>p x) |-- ((y \<star>\<^sub>p x) || (z \<star>\<^sub>p x))"
      by (rule SO.derivable1_orp_sepcon_l)
    show "((y \<star>\<^sub>p x) || (z \<star>\<^sub>p x)) |-- ((y || z) \<star>\<^sub>p x)"
      by (rule derivable1_orp_sepcon_r[OF B S O])
  qed
qed

lemma derivable1_sepcon_orp_LDistr:
  assumes S: "SepconDeduction sepcon derivable1"
    and O: "OrDeduction orp derivable1"
    and SO: "SepconOrDeduction orp sepcon derivable1"
  shows "ProofTheoryPatternsD1.LeftDistr derivable1 sepcon orp"
proof -
  interpret O: OrDeduction orp derivable1 by fact
  have C: "ProofTheoryPatternsD1.Commutativity derivable1 sepcon"
    by (rule derivable1_sepcon_Comm[OF S])
  have M: "ProofTheoryPatternsD1.Monotonicity derivable1 orp"
    by (rule derivable1_orp_Mono[OF B O])
  have R: "ProofTheoryPatternsD1.RightDistr derivable1 sepcon orp"
    by (rule derivable1_sepcon_orp_RDistr[OF S O SO])
  show ?thesis
    by (rule ProofTheoryPatternsD1.RightDistr2LeftDistr[OF B C M R])
qed

end

context
  fixes derivable1 logic_equiv
  assumes E: "EquivDerivable1 derivable1 logic_equiv"
begin
notation derivable1 (infix "|--" 40)
notation logic_equiv (infix "--||--" 39)

interpretation E: EquivDerivable1 derivable1 logic_equiv by fact

lemma logic_equiv_orp_sepcon_distr:
  fixes orp (infixl "||" 60)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and O: "OrDeduction orp derivable1"
    and SO: "SepconOrDeduction orp sepcon derivable1"
  shows "((x || y) \<star>\<^sub>p z) --||-- ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z))"
proof -
  interpret R: ProofTheoryPatternsD1.RightDistr derivable1 sepcon orp
    by (rule derivable1_sepcon_orp_RDistr[OF B S O SO])
  show ?thesis unfolding E.logic_equiv_derivable1
  proof (rule conjI)
    show "((x || y) \<star>\<^sub>p z) |-- ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z))" by (rule R.right_distr1)
    show "((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z)) |-- ((x || y) \<star>\<^sub>p z)" by (rule R.right_distr2)
  qed
qed

lemma logic_equiv_sepcon_orp_distr:
  fixes orp (infixl "||" 60)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and O: "OrDeduction orp derivable1"
    and SO: "SepconOrDeduction orp sepcon derivable1"
  shows "(x \<star>\<^sub>p (y || z)) --||-- ((x \<star>\<^sub>p y) || (x \<star>\<^sub>p z))"
proof -
  interpret L: ProofTheoryPatternsD1.LeftDistr derivable1 sepcon orp
    by (rule derivable1_sepcon_orp_LDistr[OF B S O SO])
  show ?thesis unfolding E.logic_equiv_derivable1
  proof (rule conjI)
    show "(x \<star>\<^sub>p (y || z)) |-- ((x \<star>\<^sub>p y) || (x \<star>\<^sub>p z))" by (rule L.left_distr1)
    show "((x \<star>\<^sub>p y) || (x \<star>\<^sub>p z)) |-- (x \<star>\<^sub>p (y || z))" by (rule L.left_distr2)
  qed
qed

lemma logic_equiv_falsep_sepcon:
  fixes falsep ("FF")
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes F: "FalseDeduction falsep derivable1"
    and SF: "SepconFalseDeduction falsep sepcon derivable1"
  shows "(FF \<star>\<^sub>p x) --||-- FF"
proof -
  interpret SF: SepconFalseDeduction falsep sepcon derivable1 by fact
  show ?thesis unfolding E.logic_equiv_derivable1
    by (rule conjI)
      (rule SF.derivable1_falsep_sepcon_l, rule derivable1_falsep_sepcon_r[OF F])
qed

lemma logic_equiv_sepcon_falsep:
  fixes falsep ("FF")
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and F: "FalseDeduction falsep derivable1"
    and SF: "SepconFalseDeduction falsep sepcon derivable1"
  shows "(x \<star>\<^sub>p FF) --||-- FF"
proof -
  interpret S: SepconDeduction sepcon derivable1 by fact
  interpret SF: SepconFalseDeduction falsep sepcon derivable1 by fact
  have xf: "(x \<star>\<^sub>p FF) |-- (FF \<star>\<^sub>p x)"
    by (rule S.derivable1_sepcon_comm)
  have lf: "(FF \<star>\<^sub>p x) |-- FF"
    by (rule SF.derivable1_falsep_sepcon_l)
  interpret B: BasicDeduction derivable1 by fact
  show ?thesis unfolding E.logic_equiv_derivable1
  proof (rule conjI)
    show "(x \<star>\<^sub>p FF) |-- FF"
      by (rule B.derivable1_trans[OF xf lf])
    show "FF |-- (x \<star>\<^sub>p FF)"
      by (rule FalseDeduction.derivable1_falsep_elim[OF F])
  qed
qed


end

lemma derivable1_wand_sepcon_Adj:
  assumes W: "WandDeduction sepcon wand derivable1"
  shows "ProofTheoryPatternsD1.Adjointness derivable1 sepcon wand"
proof -
  interpret W: WandDeduction sepcon wand derivable1 by fact
  show ?thesis by standard (rule W.derivable1s_wand_sepcon_adjoint)
qed

context
  fixes derivable1
  assumes B: "BasicDeduction derivable1"
begin
notation derivable1 (infix "|--" 40)

interpretation B: BasicDeduction derivable1 by fact

lemma derivable1_wand_elim1:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes W: "WandDeduction sepcon wand derivable1"
  shows "((x -\<star>\<^sub>p y) \<star>\<^sub>p x) |-- y"
  by (rule ProofTheoryPatternsD1.adjoint_modus_ponens
      [OF B derivable1_wand_sepcon_Adj[OF W]])

lemma derivable1_wand_elim2:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes S: "SepconDeduction sepcon derivable1"
    and W: "WandDeduction sepcon wand derivable1"
  shows "(x \<star>\<^sub>p (x -\<star>\<^sub>p y)) |-- y"
proof -
  interpret S: SepconDeduction sepcon derivable1 by fact
  have comm: "(x \<star>\<^sub>p (x -\<star>\<^sub>p y)) |-- ((x -\<star>\<^sub>p y) \<star>\<^sub>p x)"
    by (rule S.derivable1_sepcon_comm)
  show ?thesis
    by (rule B.derivable1_trans[OF comm derivable1_wand_elim1[OF W]])
qed

lemma derivable1_wand_mono:
  fixes wand (infixr "-\<star>\<^sub>p" 55)
  assumes S: "SepconDeduction sepcon derivable1"
    and W: "WandDeduction sepcon wand derivable1"
    and xx: "x2 |-- x1" and yy: "y1 |-- y2"
  shows "(x1 -\<star>\<^sub>p y1) |-- (x2 -\<star>\<^sub>p y2)"
proof -
  have A: "ProofTheoryPatternsD1.Adjointness derivable1 sepcon wand"
    by (rule derivable1_wand_sepcon_Adj[OF W])
  have M: "ProofTheoryPatternsD1.Monotonicity derivable1 sepcon"
    by (rule derivable1_sepcon_Mono[OF S])
  show ?thesis by (rule ProofTheoryPatternsD1.funcp_mono[OF B A M xx yy])
qed

end

context
  fixes derivable1 logic_equiv sepcon wand
  assumes E: "EquivDerivable1 derivable1 logic_equiv"
    and B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and W: "WandDeduction sepcon wand derivable1"
begin
notation derivable1 (infix "|--" 40)
notation logic_equiv (infix "--||--" 39)
notation sepcon (infixl "\<star>\<^sub>p" 65)
notation wand (infixr "-\<star>\<^sub>p" 55)

interpretation E: EquivDerivable1 derivable1 logic_equiv by fact
interpretation B: BasicDeduction derivable1 by fact
interpretation S: SepconDeduction sepcon derivable1 by fact
interpretation W: WandDeduction sepcon wand derivable1 by fact

lemma logic_equiv_wand:
  assumes xx: "x --||-- x'" and yy: "y --||-- y'"
  shows "(x -\<star>\<^sub>p y) --||-- (x' -\<star>\<^sub>p y')"
proof -
  have xx1: "x' |-- x"
    using xx unfolding E.logic_equiv_derivable1 by blast
  have xx2: "x |-- x'"
    using xx unfolding E.logic_equiv_derivable1 by blast
  have yy1: "y |-- y'"
    using yy unfolding E.logic_equiv_derivable1 by blast
  have yy2: "y' |-- y"
    using yy unfolding E.logic_equiv_derivable1 by blast
  have fwd: "(x -\<star>\<^sub>p y) |-- (x' -\<star>\<^sub>p y')"
    by (rule derivable1_wand_mono[OF B S W xx1 yy1])
  have bwd: "(x' -\<star>\<^sub>p y') |-- (x -\<star>\<^sub>p y)"
    by (rule derivable1_wand_mono[OF B S W xx2 yy2])
  show ?thesis unfolding E.logic_equiv_derivable1 using fwd bwd by simp
qed

lemma logic_equiv_provable_wand_andp:
  fixes andp (infixl "&&" 65)
  assumes A: "AndDeduction andp derivable1"
  shows "(x -\<star>\<^sub>p (y && z)) --||-- ((x -\<star>\<^sub>p y) && (x -\<star>\<^sub>p z))"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  have fwd_y: "(x -\<star>\<^sub>p (y && z)) |-- (x -\<star>\<^sub>p y)"
    by (rule derivable1_wand_mono[OF B S W B.derivable1_refl A.derivable1_andp_elim1])
  have fwd_z: "(x -\<star>\<^sub>p (y && z)) |-- (x -\<star>\<^sub>p z)"
    by (rule derivable1_wand_mono[OF B S W B.derivable1_refl A.derivable1_andp_elim2])
  have fwd: "(x -\<star>\<^sub>p (y && z)) |-- ((x -\<star>\<^sub>p y) && (x -\<star>\<^sub>p z))"
    by (rule A.derivable1s_truep_intros[OF fwd_y fwd_z])
  let ?a = "(x -\<star>\<^sub>p y) && (x -\<star>\<^sub>p z)"
  have sy: "(?a \<star>\<^sub>p x) |-- y"
  proof -
    have m: "(?a \<star>\<^sub>p x) |-- ((x -\<star>\<^sub>p y) \<star>\<^sub>p x)"
      by (rule S.derivable1_sepcon_mono[OF A.derivable1_andp_elim1 B.derivable1_refl])
    show ?thesis by (rule B.derivable1_trans[OF m derivable1_wand_elim1[OF B W]])
  qed
  have sz: "(?a \<star>\<^sub>p x) |-- z"
  proof -
    have m: "(?a \<star>\<^sub>p x) |-- ((x -\<star>\<^sub>p z) \<star>\<^sub>p x)"
      by (rule S.derivable1_sepcon_mono[OF A.derivable1_andp_elim2 B.derivable1_refl])
    show ?thesis by (rule B.derivable1_trans[OF m derivable1_wand_elim1[OF B W]])
  qed
  have back_sep: "(?a \<star>\<^sub>p x) |-- (y && z)"
    by (rule A.derivable1s_truep_intros[OF sy sz])
  have bwd: "?a |-- (x -\<star>\<^sub>p (y && z))"
    using back_sep W.derivable1s_wand_sepcon_adjoint by blast
  show ?thesis unfolding E.logic_equiv_derivable1 using fwd bwd by simp
qed

lemma logic_equiv_provable_wand_orp:
  fixes andp (infixl "&&" 65)
    and orp (infixl "||" 60)
  assumes A: "AndDeduction andp derivable1"
    and O: "OrDeduction orp derivable1"
    and SO: "SepconOrDeduction orp sepcon derivable1"
  shows "((x || y) -\<star>\<^sub>p z) --||-- ((x -\<star>\<^sub>p z) && (y -\<star>\<^sub>p z))"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret O: OrDeduction orp derivable1 by fact
  have fx: "((x || y) -\<star>\<^sub>p z) |-- (x -\<star>\<^sub>p z)"
    by (rule derivable1_wand_mono[OF B S W O.derivable1_orp_intros1 B.derivable1_refl])
  have fy: "((x || y) -\<star>\<^sub>p z) |-- (y -\<star>\<^sub>p z)"
    by (rule derivable1_wand_mono[OF B S W O.derivable1_orp_intros2 B.derivable1_refl])
  have fwd: "((x || y) -\<star>\<^sub>p z) |-- ((x -\<star>\<^sub>p z) && (y -\<star>\<^sub>p z))"
    by (rule A.derivable1s_truep_intros[OF fx fy])
  let ?a = "(x -\<star>\<^sub>p z) && (y -\<star>\<^sub>p z)"
  have dx: "(?a \<star>\<^sub>p x) |-- z"
  proof -
    have m: "(?a \<star>\<^sub>p x) |-- ((x -\<star>\<^sub>p z) \<star>\<^sub>p x)"
      by (rule S.derivable1_sepcon_mono[OF A.derivable1_andp_elim1 B.derivable1_refl])
    show ?thesis by (rule B.derivable1_trans[OF m derivable1_wand_elim1[OF B W]])
  qed
  have dy: "(?a \<star>\<^sub>p y) |-- z"
  proof -
    have m: "(?a \<star>\<^sub>p y) |-- ((y -\<star>\<^sub>p z) \<star>\<^sub>p y)"
      by (rule S.derivable1_sepcon_mono[OF A.derivable1_andp_elim2 B.derivable1_refl])
    show ?thesis by (rule B.derivable1_trans[OF m derivable1_wand_elim1[OF B W]])
  qed
  have distr: "(?a \<star>\<^sub>p (x || y)) |-- ((?a \<star>\<^sub>p x) || (?a \<star>\<^sub>p y))"
    by (rule derivable1_sepcon_orp_l[OF B S O SO])
  have cases: "((?a \<star>\<^sub>p x) || (?a \<star>\<^sub>p y)) |-- z"
    by (rule O.derivable1_orp_elim[OF dx dy])
  have back_sep: "(?a \<star>\<^sub>p (x || y)) |-- z"
    by (rule B.derivable1_trans[OF distr cases])
  have bwd: "?a |-- ((x || y) -\<star>\<^sub>p z)"
    using back_sep W.derivable1s_wand_sepcon_adjoint by blast
  show ?thesis unfolding E.logic_equiv_derivable1 using fwd bwd by simp
qed

end

context
  fixes derivable1 sepcon
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
begin
notation derivable1 (infix "|--" 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)

interpretation B: BasicDeduction derivable1 by fact
interpretation S: SepconDeduction sepcon derivable1 by fact

lemma derivable1_sepcon_elim2:
  assumes G: "GarbageCollectSeparationLogicDeduction sepcon derivable1"
  shows "(x \<star>\<^sub>p y) |-- y"
proof -
  interpret G: GarbageCollectSeparationLogicDeduction sepcon derivable1 by fact
  show ?thesis
    by (rule B.derivable1_trans[OF S.derivable1_sepcon_comm G.derivable1_sepcon_elim1])
qed

lemma derivable1_provable_sepcon_andp_emp_derives:
  fixes andp (infixl "&&" 65)
    and truep ("TT")
  assumes A: "AndDeduction andp derivable1"
    and T: "TrueDeduction truep derivable1"
    and N: "NonsplitEmpSeparationLogicDeduction andp truep sepcon emp derivable1"
  shows "((x \<star>\<^sub>p y) && emp) |-- x"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret T: TrueDeduction truep derivable1 by fact
  interpret N: NonsplitEmpSeparationLogicDeduction andp truep sepcon emp derivable1 by fact
  let ?a = "(x \<star>\<^sub>p y) && emp"
  have xy: "?a |-- (x \<star>\<^sub>p y)" by (rule A.derivable1_andp_elim1)
  have xe: "?a |-- emp" by (rule A.derivable1_andp_elim2)
  have yt: "y |-- TT" by (rule T.derivable1_truep_intros)
  have xt: "(x \<star>\<^sub>p y) |-- (x \<star>\<^sub>p truep)"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl yt])
  have at: "?a |-- (x \<star>\<^sub>p truep)"
    by (rule B.derivable1_trans[OF xy xt])
  have packed: "?a |-- ((x \<star>\<^sub>p truep) && emp)"
    by (rule A.derivable1s_truep_intros[OF at xe])
  show ?thesis by (rule B.derivable1_trans[OF packed N.derivable1_sepcon_truep_andp_emp_l])
qed

lemma derivable1_provable_emp_sepcon_elim2:
  fixes andp (infixl "&&" 65)
  assumes A: "AndDeduction andp derivable1"
    and T: "TrueDeduction truep derivable1"
    and N: "NonsplitEmpSeparationLogicDeduction andp truep sepcon emp derivable1"
  shows "((x \<star>\<^sub>p y) && emp) |-- y"
proof -
  have comm: "((x \<star>\<^sub>p y) && emp) |-- ((y \<star>\<^sub>p x) && emp)"
  proof -
    interpret A: AndDeduction andp derivable1 by fact
    have p: "((x \<star>\<^sub>p y) && emp) |-- (y \<star>\<^sub>p x)"
      by (rule B.derivable1_trans[OF A.derivable1_andp_elim1 S.derivable1_sepcon_comm])
    show ?thesis by (rule A.derivable1s_truep_intros[OF p A.derivable1_andp_elim2])
  qed
  show ?thesis
    by (rule B.derivable1_trans[OF comm
      derivable1_provable_sepcon_andp_emp_derives[OF A T N]])
qed

lemma derivable1s_emp_l_unfold:
  assumes Emp: "EmpDeduction sepcon emp derivable1"
    and ey: "emp |-- y"
  shows "x |-- (x \<star>\<^sub>p y)"
proof -
  interpret Emp: EmpDeduction sepcon emp derivable1 by fact
  have xe: "x |-- (x \<star>\<^sub>p emp)" by (rule Emp.derivable1_sepcon_emp_r)
  have ey': "(x \<star>\<^sub>p emp) |-- (x \<star>\<^sub>p y)"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl ey])
  show ?thesis by (rule B.derivable1_trans[OF xe ey'])
qed

lemma derivable1s_emp_sepcon_unfold:
  assumes Emp: "EmpDeduction sepcon emp derivable1"
    and xz: "x |-- z" and ey: "emp |-- y"
  shows "x |-- (z \<star>\<^sub>p y)"
proof -
  interpret Emp: EmpDeduction sepcon emp derivable1 by fact
  have xe: "x |-- (x \<star>\<^sub>p emp)" by (rule Emp.derivable1_sepcon_emp_r)
  have zy: "(x \<star>\<^sub>p emp) |-- (z \<star>\<^sub>p y)"
    by (rule S.derivable1_sepcon_mono[OF xz ey])
  show ?thesis by (rule B.derivable1_trans[OF xe zy])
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

lemma Axiomatization2Deduction_sepconD:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "SepconAxiomatization impp sepcon provable"
  shows "SepconDeduction sepcon derivable1"
proof -
  interpret AX: SepconAxiomatization impp sepcon provable by fact
  show ?thesis
  proof
    fix x y
    show "(x \<star>\<^sub>p y) |-- (y \<star>\<^sub>p x)"
      unfolding DP.derivable1_provable by (rule AX.provable_sepcon_comm_impp)
  next
    fix x y z
    show "(x \<star>\<^sub>p (y \<star>\<^sub>p z)) |-- ((x \<star>\<^sub>p y) \<star>\<^sub>p z)"
      unfolding DP.derivable1_provable by (rule AX.provable_sepcon_assoc1)
  next
    fix x1 x2 y1 y2
    assume xx: "x1 |-- x2" and yy: "y1 |-- y2"
    have px: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
      using xx unfolding DP.derivable1_provable .
    have py: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
      using yy unfolding DP.derivable1_provable .
    show "(x1 \<star>\<^sub>p y1) |-- (x2 \<star>\<^sub>p y2)"
      unfolding DP.derivable1_provable
      by (rule AX.provable_sepcon_mono[OF px py])
  qed
qed

lemma Axiomatization2Deduction_wandD:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes AX: "WandAxiomatization impp sepcon wand provable"
  shows "WandDeduction sepcon wand derivable1"
proof -
  interpret AX: WandAxiomatization impp sepcon wand provable by fact
  show ?thesis
  proof
    fix x y z
    show "((x \<star>\<^sub>p y) |-- z) \<longleftrightarrow> (x |-- (y -\<star>\<^sub>p z))"
      unfolding DP.derivable1_provable by (rule AX.provables_wand_sepcon_adjoint)
  qed
qed

lemma Axiomatization2Deduction_empD:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "EmpAxiomatization impp sepcon emp provable"
  shows "EmpDeduction sepcon emp derivable1"
proof -
  interpret AX: EmpAxiomatization impp sepcon emp provable by fact
  show ?thesis
  proof
    fix x
    show "(x \<star>\<^sub>p emp) |-- x"
      unfolding DP.derivable1_provable by (rule AX.provable_sepcon_emp_derives)
    show "x |-- (x \<star>\<^sub>p emp)"
      unfolding DP.derivable1_provable by (rule AX.provable_derives_sepcon_emp)
  qed
qed

end

lemma isabelle_canonical_Derivable1FromProvable:
  fixes impp (infixr "\<longrightarrow>\<^sub>p" 55) and provable ("\<turnstile>\<^sub>p _" [40] 40)
  shows "Derivable1FromProvable impp provable (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)))"
  by standard simp

context
  fixes impp provable sepcon
  assumes AX: "SepconAxiomatization impp sepcon provable"
begin
interpretation AX: SepconAxiomatization impp sepcon provable by fact

lemma sepcon_Comm:
  shows "ProofTheoryPatternsP.Commutativity impp provable sepcon"
proof -
  show ?thesis by standard (rule AX.provable_sepcon_comm_impp)
qed

lemma sepcon_Mono:
  shows "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
proof -
  show ?thesis by standard (rule AX.provable_sepcon_mono)
qed

end

context
  fixes impp provable
  assumes Min: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma sepcon_Assoc:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "SepconAxiomatization impp sepcon provable"
  shows "ProofTheoryPatternsP.Associativity impp provable sepcon"
proof -
  let ?D = "\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  have DP: "Derivable1FromProvable impp provable ?D"
    by (rule isabelle_canonical_Derivable1FromProvable)
  have B: "BasicDeduction ?D"
    by (rule Axiomatization2Deduction_bD[OF Min DP])
  have S: "SepconDeduction sepcon ?D"
    by (rule Axiomatization2Deduction_sepconD[OF DP AX])
  interpret AX: SepconAxiomatization impp sepcon provable by fact
  show ?thesis
  proof
    fix x y z
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
      by (rule AX.provable_sepcon_assoc1)
    have "?D ((x \<star>\<^sub>p y) \<star>\<^sub>p z) (x \<star>\<^sub>p (y \<star>\<^sub>p z))"
      by (rule derivable1_sepcon_assoc2[OF B S])
    then show "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z)))" .
  qed
qed

lemma provable_sepcon_assoc2:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "SepconAxiomatization impp sepcon provable"
  shows "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z)))"
proof -
  interpret A: ProofTheoryPatternsP.Associativity impp provable sepcon
    by (rule sepcon_Assoc[OF AX])
  show ?thesis by (rule A.prodp_assoc2)
qed

lemma provable_sepcon_impp_comm:
  fixes iffp (infix "<-->" 50)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and AX: "SepconAxiomatization impp sepcon provable"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) <--> (y \<star>\<^sub>p x))"
proof -
  interpret C: ProofTheoryPatternsP.Commutativity impp provable sepcon
    by (rule sepcon_Comm[OF AX])
  show ?thesis
    by (rule provables_iffp_intros[OF Min Iff C.prodp_comm_impp C.prodp_comm_impp])
qed

lemma provable_sepcon_assoc:
  fixes iffp (infix "<-->" 50)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and AX: "SepconAxiomatization impp sepcon provable"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) <--> ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
proof -
  interpret A: ProofTheoryPatternsP.Associativity impp provable sepcon
    by (rule SeparationLogic.sepcon_Assoc[OF Min AX])
  have lr: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
    by (rule A.prodp_assoc1)
  have rl: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z)))"
    by (rule A.prodp_assoc2)
  show ?thesis by (rule provables_iffp_intros[OF Min Iff lr rl])
qed

lemma provable_derives_orp_sepcon:
  fixes orp (infixl "||" 60)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "SepconAxiomatization impp sepcon provable"
    and O: "OrAxiomatization impp orp provable"
  shows "\<turnstile>\<^sub>p (((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x || y) \<star>\<^sub>p z))"
proof -
  interpret AX: SepconAxiomatization impp sepcon provable by fact
  interpret O: OrAxiomatization impp orp provable by fact
  have l: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<star>\<^sub>p z))"
    by (rule AX.provable_sepcon_mono[OF O.provable_orp_intros1 MinimumAxiomatization.provable_impp_refl[OF Min]])
  have r: "\<turnstile>\<^sub>p ((y \<star>\<^sub>p z) \<longrightarrow>\<^sub>p ((x || y) \<star>\<^sub>p z))"
    by (rule AX.provable_sepcon_mono[OF O.provable_orp_intros2 MinimumAxiomatization.provable_impp_refl[OF Min]])
  show ?thesis by (rule provables_orp_impp_fold[OF Min O l r])
qed

end

lemma provable_derives_falsep_sepcon:
  fixes falsep ("FF")
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes F: "FalseAxiomatization impp falsep provable"
  shows "\<turnstile>\<^sub>p (FF \<longrightarrow>\<^sub>p (FF \<star>\<^sub>p x))"
  by (rule FalseAxiomatization.provable_falsep_elim[OF F])

context
  fixes impp provable
  assumes Min: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma sepcon_orp_RDistr:
  fixes orp (infixl "||" 60)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "SepconAxiomatization impp sepcon provable"
    and O: "OrAxiomatization impp orp provable"
    and SO: "SepconOrAxiomatization impp orp sepcon provable"
  shows "ProofTheoryPatternsP.RightDistr impp provable sepcon orp"
proof -
  interpret SO: SepconOrAxiomatization impp orp sepcon provable by fact
  show ?thesis
  proof
    fix x y z
    show "\<turnstile>\<^sub>p (((y || z) \<star>\<^sub>p x) \<longrightarrow>\<^sub>p ((y \<star>\<^sub>p x) || (z \<star>\<^sub>p x)))"
      by (rule SO.provable_orp_sepcon_derives)
    show "\<turnstile>\<^sub>p (((y \<star>\<^sub>p x) || (z \<star>\<^sub>p x)) \<longrightarrow>\<^sub>p ((y || z) \<star>\<^sub>p x))"
      by (rule provable_derives_orp_sepcon[OF Min AX O])
  qed
qed

lemma sepcon_orp_LDistr:
  assumes AX: "SepconAxiomatization impp sepcon provable"
    and O: "OrAxiomatization impp orp provable"
    and SO: "SepconOrAxiomatization impp orp sepcon provable"
  shows "ProofTheoryPatternsP.LeftDistr impp provable sepcon orp"
  by (rule ProofTheoryPatternsP.RightDistr2LeftDistr[OF Min
        sepcon_Comm[OF AX] orp_Mono[OF Min O]
        sepcon_orp_RDistr[OF AX O SO]])

lemma provable_orp_sepcon:
  fixes iffp (infix "<-->" 50)
    and orp (infixl "||" 60)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and AX: "SepconAxiomatization impp sepcon provable"
    and O: "OrAxiomatization impp orp provable"
    and SO: "SepconOrAxiomatization impp orp sepcon provable"
  shows "\<turnstile>\<^sub>p (((x || y) \<star>\<^sub>p z) <--> ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z)))"
proof -
  interpret R: ProofTheoryPatternsP.RightDistr impp provable sepcon orp
    by (rule sepcon_orp_RDistr[OF AX O SO])
  show ?thesis by (rule provables_iffp_intros[OF Min Iff R.right_distr1 R.right_distr2])
qed

lemma provable_sepcon_orp:
  fixes iffp (infix "<-->" 50)
    and orp (infixl "||" 60)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and AX: "SepconAxiomatization impp sepcon provable"
    and O: "OrAxiomatization impp orp provable"
    and SO: "SepconOrAxiomatization impp orp sepcon provable"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y || z)) <--> ((x \<star>\<^sub>p y) || (x \<star>\<^sub>p z)))"
proof -
  interpret L: ProofTheoryPatternsP.LeftDistr impp provable sepcon orp
    by (rule sepcon_orp_LDistr[OF AX O SO])
  show ?thesis by (rule provables_iffp_intros[OF Min Iff L.left_distr1 L.left_distr2])
qed

lemma provable_falsep_sepcon:
  fixes falsep ("FF")
    and iffp (infix "<-->" 50)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and F: "FalseAxiomatization impp falsep provable"
    and SF: "SepconFalseAxiomatization impp falsep sepcon provable"
  shows "\<turnstile>\<^sub>p ((FF \<star>\<^sub>p x) <--> FF)"
proof -
  interpret SF: SepconFalseAxiomatization impp falsep sepcon provable by fact
  have fwd: "\<turnstile>\<^sub>p ((FF \<star>\<^sub>p x) \<longrightarrow>\<^sub>p falsep)"
    by (rule SF.provable_falsep_sepcon_derives)
  have bwd: "\<turnstile>\<^sub>p (FF \<longrightarrow>\<^sub>p (FF \<star>\<^sub>p x))"
    by (rule provable_derives_falsep_sepcon[OF F])
  show ?thesis by (rule provables_iffp_intros[OF Min Iff fwd bwd])
qed

lemma provable_sepcon_falsep:
  fixes falsep ("FF")
    and iffp (infix "<-->" 50)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and AX: "SepconAxiomatization impp sepcon provable"
    and F: "FalseAxiomatization impp falsep provable"
    and SF: "SepconFalseAxiomatization impp falsep sepcon provable"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p FF) <--> FF)"
proof -
  interpret C: ProofTheoryPatternsP.Commutativity impp provable sepcon
    by (rule sepcon_Comm[OF AX])
  interpret SF: SepconFalseAxiomatization impp falsep sepcon provable by fact
  have fwd: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p FF) \<longrightarrow>\<^sub>p falsep)"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min C.prodp_comm_impp
          SF.provable_falsep_sepcon_derives])
  have bwd: "\<turnstile>\<^sub>p (FF \<longrightarrow>\<^sub>p (x \<star>\<^sub>p FF))"
    by (rule provable_derives_falsep_sepcon[OF F])
  show ?thesis by (rule provables_iffp_intros[OF Min Iff fwd bwd])
qed

lemma provable_sepcon_emp:
  fixes iffp (infix "<-->" 50)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and Emp: "EmpAxiomatization impp sepcon emp provable"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) <--> x)"
proof -
  interpret Emp: EmpAxiomatization impp sepcon emp provable by fact
  have fwd: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p x)"
    by (rule Emp.provable_sepcon_emp_derives)
  have bwd: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<star>\<^sub>p emp))"
    by (rule Emp.provable_derives_sepcon_emp)
  show ?thesis by (rule provables_iffp_intros[OF Min Iff fwd bwd])
qed

lemma sepcon_LU:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "SepconAxiomatization impp sepcon provable"
    and Emp: "EmpAxiomatization impp sepcon emp provable"
  shows "ProofTheoryPatternsP.LeftUnit impp provable emp sepcon"
proof -
  interpret C: ProofTheoryPatternsP.Commutativity impp provable sepcon
    by (rule sepcon_Comm[OF AX])
  interpret Emp: EmpAxiomatization impp sepcon emp provable by fact
  show ?thesis
  proof
    fix x
    have c1: "\<turnstile>\<^sub>p ((emp \<star>\<^sub>p x) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p emp))"
      by (rule C.prodp_comm_impp)
    have e1: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p x)"
      by (rule Emp.provable_sepcon_emp_derives)
    show "\<turnstile>\<^sub>p ((emp \<star>\<^sub>p x) \<longrightarrow>\<^sub>p x)"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min c1 e1])
    have e2: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<star>\<^sub>p emp))"
      by (rule Emp.provable_derives_sepcon_emp)
    have c2: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p (emp \<star>\<^sub>p x))"
      by (rule C.prodp_comm_impp)
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (emp \<star>\<^sub>p x))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min e2 c2])
  qed
qed

end

lemma sepcon_RU:
  assumes Emp: "EmpAxiomatization impp sepcon emp provable"
  shows "ProofTheoryPatternsP.RightUnit impp provable emp sepcon"
proof -
  interpret Emp: EmpAxiomatization impp sepcon emp provable by fact
  show ?thesis by standard
    (rule Emp.provable_sepcon_emp_derives, rule Emp.provable_derives_sepcon_emp)
qed

context
  fixes impp provable
  assumes Min: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma provables_emp_sepcon_unfold:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes Emp: "EmpAxiomatization impp sepcon emp provable"
    and h: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p y)"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
proof -
  interpret Emp: EmpAxiomatization impp sepcon emp provable by fact
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min Emp.provable_derives_sepcon_emp h])
qed

lemma provables_sepcon_impp_unfold:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "SepconAxiomatization impp sepcon provable"
    and h: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p z)"
  shows "\<turnstile>\<^sub>p (((u \<star>\<^sub>p x) \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (u \<star>\<^sub>p z))"
proof -
  interpret AX: SepconAxiomatization impp sepcon provable by fact
  have a: "\<turnstile>\<^sub>p (((u \<star>\<^sub>p x) \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (u \<star>\<^sub>p (x \<star>\<^sub>p y)))"
    by (rule provable_sepcon_assoc2[OF Min AX])
  have b: "\<turnstile>\<^sub>p ((u \<star>\<^sub>p (x \<star>\<^sub>p y)) \<longrightarrow>\<^sub>p (u \<star>\<^sub>p z))"
    by (rule AX.provable_sepcon_mono[OF MinimumAxiomatization.provable_impp_refl[OF Min] h])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min a b])
qed

lemma provables_sepcon_sepcon_unfold:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "SepconAxiomatization impp sepcon provable"
    and h: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p (w \<star>\<^sub>p v))"
  shows "\<turnstile>\<^sub>p (((y \<star>\<^sub>p x) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p (w \<star>\<^sub>p v))"
proof -
  interpret AX: SepconAxiomatization impp sepcon provable by fact
  have a: "\<turnstile>\<^sub>p (((y \<star>\<^sub>p x) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
    by (rule AX.provable_sepcon_mono[OF AX.provable_sepcon_comm_impp
          MinimumAxiomatization.provable_impp_refl[OF Min]])
  have b: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z)))"
    by (rule provable_sepcon_assoc2[OF Min AX])
  have ab: "\<turnstile>\<^sub>p (((y \<star>\<^sub>p x) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (y \<star>\<^sub>p z)))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min a b])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min ab h])
qed

lemma provables_sepcon_assoc:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "SepconAxiomatization impp sepcon provable"
    and h: "\<turnstile>\<^sub>p (((y \<star>\<^sub>p x) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p w)"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p w)"
proof -
  interpret AX: SepconAxiomatization impp sepcon provable by fact
  have a: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
    by (rule AX.provable_sepcon_assoc1)
  have b: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p ((y \<star>\<^sub>p x) \<star>\<^sub>p z))"
    by (rule AX.provable_sepcon_mono[OF AX.provable_sepcon_comm_impp
          MinimumAxiomatization.provable_impp_refl[OF Min]])
  have ab: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((y \<star>\<^sub>p x) \<star>\<^sub>p z))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min a b])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min ab h])
qed

lemma isabelle_canonical_EquivDerivable1:
  fixes iffp (infix "<-->" 50)
  assumes Iff: "IffAxiomatization impp iffp provable"
  shows "EquivDerivable1 (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)))
    (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y)))"
proof
  fix x y
  show "(\<turnstile>\<^sub>p (x <--> y)) \<longleftrightarrow>
    ((\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<and> (\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)))"
  proof
    assume h: "\<turnstile>\<^sub>p (x <--> y)"
    have xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" by (rule provables_iffp_elim1[OF Min Iff h])
    have yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)" by (rule provables_iffp_elim2[OF Min Iff h])
    show "(\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<and> (\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x))" using xy yx by simp
  next
    assume h: "(\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) \<and> (\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
    from h have xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)" by simp_all
    show "\<turnstile>\<^sub>p (x <--> y)" by (rule provables_iffp_intros[OF Min Iff xy yx])
  qed
qed

end

context
  fixes derivable1 impp provable
  assumes DP: "Derivable1FromProvable impp provable derivable1"
begin
interpretation DP: Derivable1FromProvable impp provable derivable1 by fact

lemma isabelle_Axiomatization2Deduction_sepconOrD:
  assumes AX: "SepconOrAxiomatization impp orp sepcon provable"
  shows "SepconOrDeduction orp sepcon derivable1"
proof -
  interpret AX: SepconOrAxiomatization impp orp sepcon provable by fact
  show ?thesis by standard
    (unfold DP.derivable1_provable, rule AX.provable_orp_sepcon_derives)
qed

lemma isabelle_Axiomatization2Deduction_gcD:
  assumes AX: "GarbageCollectSeparationLogic impp sepcon provable"
  shows "GarbageCollectSeparationLogicDeduction sepcon derivable1"
proof -
  interpret AX: GarbageCollectSeparationLogic impp sepcon provable by fact
  show ?thesis by standard
    (unfold DP.derivable1_provable, rule AX.provable_sepcon_elim1)
qed

lemma isabelle_Axiomatization2Deduction_nonsplitD:
  assumes AX: "NonsplitEmpSeparationLogic impp andp truep sepcon emp provable"
  shows "NonsplitEmpSeparationLogicDeduction andp truep sepcon emp derivable1"
proof -
  interpret AX: NonsplitEmpSeparationLogic impp andp truep sepcon emp provable by fact
  show ?thesis by standard
    (unfold DP.derivable1_provable, rule AX.provable_sepcon_truep_andp_emp_derives)
qed

end

lemma wand_sepcon_Adj:
  assumes AX: "WandAxiomatization impp sepcon wand provable"
  shows "ProofTheoryPatternsP.Adjointness impp provable sepcon wand"
proof -
  interpret AX: WandAxiomatization impp sepcon wand provable by fact
  show ?thesis by standard (rule AX.provables_wand_sepcon_adjoint)
qed

context
  fixes impp provable
  assumes Min: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma provable_wand_elim1:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes AX: "WandAxiomatization impp sepcon wand provable"
  shows "\<turnstile>\<^sub>p (((x -\<star>\<^sub>p y) \<star>\<^sub>p x) \<longrightarrow>\<^sub>p y)"
  by (rule ProofTheoryPatternsP.adjoint_modus_ponens[OF Min wand_sepcon_Adj[OF AX]])

lemma provable_wand_elim2:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes S: "SepconAxiomatization impp sepcon provable"
    and W: "WandAxiomatization impp sepcon wand provable"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (x -\<star>\<^sub>p y)) \<longrightarrow>\<^sub>p y)"
proof -
  interpret S: SepconAxiomatization impp sepcon provable by fact
  have c: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (x -\<star>\<^sub>p y)) \<longrightarrow>\<^sub>p ((x -\<star>\<^sub>p y) \<star>\<^sub>p x))"
    by (rule S.provable_sepcon_comm_impp)
  have e: "\<turnstile>\<^sub>p (((x -\<star>\<^sub>p y) \<star>\<^sub>p x) \<longrightarrow>\<^sub>p y)"
    by (rule provable_wand_elim1[OF W])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min c e])
qed

lemma provables_wand_mono:
  fixes wand (infixr "-\<star>\<^sub>p" 55)
  assumes S: "SepconAxiomatization impp sepcon provable"
    and W: "WandAxiomatization impp sepcon wand provable"
    and xx: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)" and yy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
  shows "\<turnstile>\<^sub>p ((x1 -\<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 -\<star>\<^sub>p y2))"
proof -
  let ?D = "\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  have DP: "Derivable1FromProvable impp provable ?D"
    by (rule isabelle_canonical_Derivable1FromProvable)
  have B: "BasicDeduction ?D" by (rule Axiomatization2Deduction_bD[OF Min DP])
  have SD: "SepconDeduction sepcon ?D"
    by (rule Axiomatization2Deduction_sepconD[OF DP S])
  have WD: "WandDeduction sepcon wand ?D"
    by (rule Axiomatization2Deduction_wandD[OF DP W])
  show ?thesis by (rule derivable1_wand_mono[OF B SD WD xx yy])
qed

lemma provable_wand_andp:
  fixes andp (infixl "&&" 65)
    and iffp (infix "<-->" 50)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and W: "WandAxiomatization impp sepcon wand provable"
    and A: "AndAxiomatization impp andp provable"
  shows "\<turnstile>\<^sub>p ((x -\<star>\<^sub>p (y && z)) <--> ((x -\<star>\<^sub>p y) && (x -\<star>\<^sub>p z)))"
proof -
  let ?D = "\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  let ?E = "\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))"
  have DP: "Derivable1FromProvable impp provable ?D"
    by (rule isabelle_canonical_Derivable1FromProvable)
  have ED: "EquivDerivable1 ?D ?E"
    by (rule isabelle_canonical_EquivDerivable1[OF Min Iff])
  have B: "BasicDeduction ?D" by (rule Axiomatization2Deduction_bD[OF Min DP])
  have SD: "SepconDeduction sepcon ?D"
    by (rule Axiomatization2Deduction_sepconD[OF DP S])
  have WD: "WandDeduction sepcon wand ?D"
    by (rule Axiomatization2Deduction_wandD[OF DP W])
  have AD: "AndDeduction andp ?D"
    by (rule isabelle_Axiomatization2Deduction_andD[OF DP Min A])
  show ?thesis
    by (rule logic_equiv_provable_wand_andp[OF ED B SD WD AD])
qed

lemma provable_wand_orp:
  fixes andp (infixl "&&" 65)
    and iffp (infix "<-->" 50)
    and orp (infixl "||" 60)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and W: "WandAxiomatization impp sepcon wand provable"
    and A: "AndAxiomatization impp andp provable"
    and O: "OrAxiomatization impp orp provable"
    and SO: "SepconOrAxiomatization impp orp sepcon provable"
  shows "\<turnstile>\<^sub>p (((x || y) -\<star>\<^sub>p z) <--> ((x -\<star>\<^sub>p z) && (y -\<star>\<^sub>p z)))"
proof -
  let ?D = "\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  let ?E = "\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))"
  have DP: "Derivable1FromProvable impp provable ?D"
    by (rule isabelle_canonical_Derivable1FromProvable)
  have ED: "EquivDerivable1 ?D ?E"
    by (rule isabelle_canonical_EquivDerivable1[OF Min Iff])
  have B: "BasicDeduction ?D" by (rule Axiomatization2Deduction_bD[OF Min DP])
  have SD: "SepconDeduction sepcon ?D"
    by (rule Axiomatization2Deduction_sepconD[OF DP S])
  have WD: "WandDeduction sepcon wand ?D"
    by (rule Axiomatization2Deduction_wandD[OF DP W])
  have AD: "AndDeduction andp ?D"
    by (rule isabelle_Axiomatization2Deduction_andD[OF DP Min A])
  have OD: "OrDeduction orp ?D"
    by (rule isabelle_Axiomatization2Deduction_orD[OF DP Min O])
  have SOD: "SepconOrDeduction orp sepcon ?D"
    by (rule isabelle_Axiomatization2Deduction_sepconOrD[OF DP SO])
  show ?thesis
    by (rule logic_equiv_provable_wand_orp[OF ED B SD WD AD OD SOD])
qed

lemma provable_sepcon_elim2:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes S: "SepconAxiomatization impp sepcon provable"
    and G: "GarbageCollectSeparationLogic impp sepcon provable"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p y)"
proof -
  interpret S: SepconAxiomatization impp sepcon provable by fact
  interpret G: GarbageCollectSeparationLogic impp sepcon provable by fact
  have c: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p x))"
    by (rule S.provable_sepcon_comm_impp)
  have e: "\<turnstile>\<^sub>p ((y \<star>\<^sub>p x) \<longrightarrow>\<^sub>p y)" by (rule G.provable_sepcon_elim1)
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min c e])
qed

lemma provable_sepcon_andp_emp_derives:
  fixes andp (infixl "&&" 65)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes S: "SepconAxiomatization impp sepcon provable"
    and A: "AndAxiomatization impp andp provable"
    and T: "TrueAxiomatization truep provable"
    and N: "NonsplitEmpSeparationLogic impp andp truep sepcon emp provable"
  shows "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) && emp) \<longrightarrow>\<^sub>p x)"
proof -
  let ?D = "\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  have DP: "Derivable1FromProvable impp provable ?D"
    by (rule isabelle_canonical_Derivable1FromProvable)
  have B: "BasicDeduction ?D" by (rule Axiomatization2Deduction_bD[OF Min DP])
  have SD: "SepconDeduction sepcon ?D"
    by (rule Axiomatization2Deduction_sepconD[OF DP S])
  have AD: "AndDeduction andp ?D"
    by (rule isabelle_Axiomatization2Deduction_andD[OF DP Min A])
  have TD: "TrueDeduction truep ?D"
    by (rule isabelle_Axiomatization2Deduction_trueD[OF DP Min T])
  have ND: "NonsplitEmpSeparationLogicDeduction andp truep sepcon emp ?D"
    by (rule isabelle_Axiomatization2Deduction_nonsplitD[OF DP N])
  show ?thesis
    by (rule derivable1_provable_sepcon_andp_emp_derives[OF B SD AD TD ND])
qed

lemma provable_emp_sepcon_elim2:
  fixes andp (infixl "&&" 65)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes S: "SepconAxiomatization impp sepcon provable"
    and A: "AndAxiomatization impp andp provable"
    and T: "TrueAxiomatization truep provable"
    and N: "NonsplitEmpSeparationLogic impp andp truep sepcon emp provable"
  shows "\<turnstile>\<^sub>p (((x \<star>\<^sub>p y) && emp) \<longrightarrow>\<^sub>p y)"
proof -
  let ?D = "\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  have DP: "Derivable1FromProvable impp provable ?D"
    by (rule isabelle_canonical_Derivable1FromProvable)
  have B: "BasicDeduction ?D" by (rule Axiomatization2Deduction_bD[OF Min DP])
  have SD: "SepconDeduction sepcon ?D"
    by (rule Axiomatization2Deduction_sepconD[OF DP S])
  have AD: "AndDeduction andp ?D"
    by (rule isabelle_Axiomatization2Deduction_andD[OF DP Min A])
  have TD: "TrueDeduction truep ?D"
    by (rule isabelle_Axiomatization2Deduction_trueD[OF DP Min T])
  have ND: "NonsplitEmpSeparationLogicDeduction andp truep sepcon emp ?D"
    by (rule isabelle_Axiomatization2Deduction_nonsplitD[OF DP N])
  show ?thesis
    by (rule derivable1_provable_emp_sepcon_elim2[OF B SD AD TD ND])
qed

end

end
