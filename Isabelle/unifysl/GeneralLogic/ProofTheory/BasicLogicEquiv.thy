theory BasicLogicEquiv
  imports "./BasicDeduction"
begin

unbundle proper_relation_syntax


text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/ProofTheory/BasicLogicEquiv.v
  Rocq SHA-256: 1B5FD0264EEBB10340F11840DB1C094934E411B606476A7D18A842B5858CD70A
  Lean: Lean/unifysl/Unifysl/GeneralLogic/ProofTheory/BasicLogicEquiv.lean
  Lean SHA-256: CEFB2590D0993EAB65F24D34FE5B12D8727F2D4FFB5B3A7808282D7037A580CE
\<close>

locale BasicLogicEquiv = LogicEquiv logic_equiv
  for logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_refl: "\<And>x. (x --||-- x)"
    and logic_equiv_symm:
      "\<And>x y. (x --||-- y) \<Longrightarrow> (y --||-- x)"
    and logic_equiv_trans:
      "\<And>x y z. (x --||-- y) \<Longrightarrow> (y --||-- z) \<Longrightarrow>
        (x --||-- z)"

locale EquivDerivable1 =
  Derivable1 derivable1 + LogicEquiv logic_equiv
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes logic_equiv_derivable1:
    "\<And>x y. (x --||-- y) \<longleftrightarrow>
      (x |-- y) \<and> (y |-- x)"

lemmas "__logic_equiv_derivable1" =
  EquivDerivable1.logic_equiv_derivable1

lemma Deduction2Equiv_bE:
  fixes logic_equiv (infix "--||--" 39)
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
    and BD: "BasicDeduction derivable1"
  shows "BasicLogicEquiv logic_equiv"
proof -
  interpret ED: EquivDerivable1 derivable1 logic_equiv by fact
  interpret BD: BasicDeduction derivable1 by fact
  show ?thesis
  proof
    show "\<And>x. (x --||-- x)"
      by (simp add: ED.logic_equiv_derivable1 BD.derivable1_refl)
    show "\<And>x y. (x --||-- y) \<Longrightarrow> (y --||-- x)"
      unfolding ED.logic_equiv_derivable1 by blast
    show "\<And>x y z. (x --||-- y) \<Longrightarrow> (y --||-- z) \<Longrightarrow>
      (x --||-- z)"
      unfolding ED.logic_equiv_derivable1
      by (blast intro: BD.derivable1_trans)
  qed
qed

context BasicLogicEquiv
begin

lemma logic_equiv_impp_rewrite: "RewriteRelation logic_equiv"
  by (simp add: RewriteRelation_def)

lemma logic_equiv_refl_instance: "Reflexive logic_equiv"
  unfolding Reflexive_def by (intro allI, rule logic_equiv_refl)

lemma logic_equiv_symm_instance: "Symmetric logic_equiv"
  unfolding Symmetric_def by (intro allI impI, blast intro: logic_equiv_symm)

lemma logic_equiv_trans_instance: "Transitive logic_equiv"
  unfolding Transitive_def by (intro allI impI, blast intro: logic_equiv_trans)

lemma logic_equiv_trans_equiv: "Equivalence logic_equiv"
  unfolding Equivalence_def
  using logic_equiv_refl_instance logic_equiv_symm_instance
    logic_equiv_trans_instance by blast

lemma logic_equiv_proper_logic_equiv:
  "Proper (logic_equiv \<Rightarrow>\<^sub>r (logic_equiv \<Rightarrow>\<^sub>r (\<longrightarrow>))) logic_equiv"
proof -
  have pointwise: "x2 --||-- y2"
    if left: "x1 --||-- x2"
    and right: "y1 --||-- y2"
    and premise: "x1 --||-- y1"
    for x1 x2 y1 y2 y
  proof -
    have x2x1: "x2 --||-- x1" by (rule logic_equiv_symm[OF left])
    have "x2 --||-- y1" by (rule logic_equiv_trans[OF x2x1 premise])
    then show ?thesis by (rule logic_equiv_trans[OF _ right])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


end

lemma logic_equiv_proper_derivable1:
  fixes derivable1 (infix "|--" 40)
    and logic_equiv (infix "--||--" 39)
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
    and BD: "BasicDeduction derivable1"
  shows "Proper (logic_equiv \<Rightarrow>\<^sub>r (logic_equiv \<Rightarrow>\<^sub>r (\<longrightarrow>))) derivable1"
proof -
  have pointwise: "x2 |-- y2"
    if left: "x1 --||-- x2"
    and right: "y1 --||-- y2"
    and premise: "x1 |-- y1"
    for x1 x2 y1 y2 y
  proof -
    interpret ED: EquivDerivable1 derivable1 logic_equiv by fact
    interpret BD: BasicDeduction derivable1 by fact
    have x2x1: "x2 |-- x1"
      using left unfolding ED.logic_equiv_derivable1 by blast
    have y1y2: "y1 |-- y2"
      using right unfolding ED.logic_equiv_derivable1 by blast
    have "x2 |-- y1" by (rule BD.derivable1_trans[OF x2x1 premise])
    then show ?thesis by (rule BD.derivable1_trans[OF _ y1y2])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


unbundle no proper_relation_syntax

end
