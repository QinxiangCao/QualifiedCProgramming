theory SeparationRewriteClass
  imports "./Deduction"
begin

unbundle proper_relation_syntax


text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ProofTheory/RewriteClass.v
  Rocq SHA-256: F7A24027D346B981EDF7C0D7985AD1CC23F03DD4689A76D4BC77B5E8F2766955
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ProofTheory/RewriteClass.lean
  Lean SHA-256: 546EFA158C677E6265A9BB1A39BEA44BAED61FA05AE775E839E5DB6D5736D395

  Rocq Proper instances become a controlled theorem collection.  None of
  these rules is installed in Isabelle's global simp set.

  Isabelle basename adjustment: MinimumLogic/ProofTheory/RewriteClass and
  this theory are both imported by IterSepcon, so that actual shared context
  requires the minimal `SeparationRewriteClass` qualification.
\<close>

named_theorems separation_rewrite

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and wand :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
begin
notation derivable1 (infix "|--" 40)
notation iffp (infix "<-->" 50)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation logic_equiv (infix "--||--" 39)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)
notation wand (infixr "-\<star>\<^sub>p" 55)


lemma provables_sepcon_proper_impp:
  assumes S: "SepconAxiomatization impp sepcon provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))))) sepcon"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 \<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<star>\<^sub>p y2))"
    if xx: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)"
    and yy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
    for x1 x2 y1 y2
  by (rule SepconAxiomatization.provable_sepcon_mono[OF S xx yy])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_sepcon_proper_impp[proper_rule, separation_rewrite]


context
  assumes Min: "MinimumAxiomatization impp provable"
begin

lemma provables_wand_proper_impp:
  assumes S: "SepconAxiomatization impp sepcon provable"
    and W: "WandAxiomatization impp sepcon wand provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))))) wand"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 -\<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 -\<star>\<^sub>p y2))"
    if xx: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)"
    and yy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
    for x2 x1 y1 y2
  by (rule provables_wand_mono[OF Min S W xx yy])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_wand_proper_impp[proper_rule, separation_rewrite]


lemma provables_sepcon_proper_iffp:
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))))) sepcon"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 \<star>\<^sub>p y1) <--> (x2 \<star>\<^sub>p y2))"
    if xx: "\<turnstile>\<^sub>p (x1 <--> x2)"
    and yy: "\<turnstile>\<^sub>p (y1 <--> y2)"
    for x1 x2 y1 y2
  proof -
    have x12: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" by (rule provables_iffp_elim1[OF Min Iff xx])
    have x21: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)" by (rule provables_iffp_elim2[OF Min Iff xx])
    have y12: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)" by (rule provables_iffp_elim1[OF Min Iff yy])
    have y21: "\<turnstile>\<^sub>p (y2 \<longrightarrow>\<^sub>p y1)" by (rule provables_iffp_elim2[OF Min Iff yy])
    have fwd: "\<turnstile>\<^sub>p ((x1 \<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<star>\<^sub>p y2))"
      by (rule provables_sepcon_proper_impp[proper_rule, OF S x12 y12])
    have bwd: "\<turnstile>\<^sub>p ((x2 \<star>\<^sub>p y2) \<longrightarrow>\<^sub>p (x1 \<star>\<^sub>p y1))"
      by (rule provables_sepcon_proper_impp[proper_rule, OF S x21 y21])
    show ?thesis by (rule provables_iffp_intros[OF Min Iff fwd bwd])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_sepcon_proper_iffp[proper_rule, separation_rewrite]


lemma provables_wand_proper_iffp:
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and W: "WandAxiomatization impp sepcon wand provable"
  shows "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x <--> y))))) wand"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 -\<star>\<^sub>p y1) <--> (x2 -\<star>\<^sub>p y2))"
    if xx: "\<turnstile>\<^sub>p (x1 <--> x2)"
    and yy: "\<turnstile>\<^sub>p (y1 <--> y2)"
    for x1 x2 y1 y2
  proof -
    have x12: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" by (rule provables_iffp_elim1[OF Min Iff xx])
    have x21: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)" by (rule provables_iffp_elim2[OF Min Iff xx])
    have y12: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)" by (rule provables_iffp_elim1[OF Min Iff yy])
    have y21: "\<turnstile>\<^sub>p (y2 \<longrightarrow>\<^sub>p y1)" by (rule provables_iffp_elim2[OF Min Iff yy])
    have fwd: "\<turnstile>\<^sub>p ((x1 -\<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 -\<star>\<^sub>p y2))"
      by (rule provables_wand_mono[OF Min S W x21 y12])
    have bwd: "\<turnstile>\<^sub>p ((x2 -\<star>\<^sub>p y2) \<longrightarrow>\<^sub>p (x1 -\<star>\<^sub>p y1))"
      by (rule provables_wand_mono[OF Min S W x12 y21])
    show ?thesis by (rule provables_iffp_intros[OF Min Iff fwd bwd])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare provables_wand_proper_iffp[proper_rule, separation_rewrite]


end

lemma derivable1s_sepcon_proper:
  assumes S: "SepconDeduction sepcon derivable1"
  shows "Proper (derivable1 \<Rightarrow>\<^sub>r (derivable1 \<Rightarrow>\<^sub>r derivable1)) sepcon"
proof -
  have pointwise: "(x1 \<star>\<^sub>p y1) |-- (x2 \<star>\<^sub>p y2)"
    if xx: "x1 |-- x2"
    and yy: "y1 |-- y2"
    for x1 x2 y1 y y2
  by (rule SepconDeduction.derivable1_sepcon_mono[OF S xx yy])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare derivable1s_sepcon_proper[proper_rule, separation_rewrite]


lemma derivable1s_wand_proper:
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and W: "WandDeduction sepcon wand derivable1"
  shows "Proper ((\<lambda>x y. (y |-- x)) \<Rightarrow>\<^sub>r (derivable1 \<Rightarrow>\<^sub>r derivable1)) wand"
proof -
  have pointwise: "(x1 -\<star>\<^sub>p y1) |-- (x2 -\<star>\<^sub>p y2)"
    if xx: "x2 |-- x1"
    and yy: "y1 |-- y2"
    for x2 x1 y1 y y2
  by (rule derivable1_wand_mono[OF B S W xx yy])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare derivable1s_wand_proper[proper_rule, separation_rewrite]


context
  assumes E: "EquivDerivable1 derivable1 logic_equiv"
begin
interpretation E: EquivDerivable1 derivable1 logic_equiv by fact

lemma logic_equiv_sepcon_proper:
  assumes S: "SepconDeduction sepcon derivable1"
  shows "Proper (logic_equiv \<Rightarrow>\<^sub>r (logic_equiv \<Rightarrow>\<^sub>r logic_equiv)) sepcon"
proof -
  have pointwise: "(x1 \<star>\<^sub>p y1) --||-- (x2 \<star>\<^sub>p y2)"
    if xx: "x1 --||-- x2"
    and yy: "y1 --||-- y2"
    for x1 x2 y1 y y2
  proof -
    from xx have x12: "x1 |-- x2" and x21: "x2 |-- x1"
      unfolding E.logic_equiv_derivable1 by simp_all
    from yy have y12: "y1 |-- y2" and y21: "y2 |-- y1"
      unfolding E.logic_equiv_derivable1 by simp_all
    show ?thesis unfolding E.logic_equiv_derivable1
      by (rule conjI)
        (rule derivable1s_sepcon_proper[proper_rule, OF S x12 y12],
         rule derivable1s_sepcon_proper[proper_rule, OF S x21 y21])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare logic_equiv_sepcon_proper[proper_rule, separation_rewrite]


lemma logic_equiv_wand_proper:
  assumes B: "BasicDeduction derivable1"
    and S: "SepconDeduction sepcon derivable1"
    and W: "WandDeduction sepcon wand derivable1"
  shows "Proper (logic_equiv \<Rightarrow>\<^sub>r (logic_equiv \<Rightarrow>\<^sub>r logic_equiv)) wand"
proof -
  have pointwise: "(x1 -\<star>\<^sub>p y1) --||-- (x2 -\<star>\<^sub>p y2)"
    if xx: "x1 --||-- x2"
    and yy: "y1 --||-- y2"
    for x1 x2 y1 y y2
  by (rule logic_equiv_wand[OF E B S W xx yy])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

declare logic_equiv_wand_proper[proper_rule, separation_rewrite]


end

end

unbundle no proper_relation_syntax

end
