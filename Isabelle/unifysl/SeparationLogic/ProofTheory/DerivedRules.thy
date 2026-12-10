theory DerivedRules
  imports "./SeparationRewriteClass"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ProofTheory/DerivedRules.v
  Rocq SHA-256: 2FACFE6DC6F657F31017A5F52767D27D8B12117B40B41709F6E49CE520847B96
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ProofTheory/DerivedRules.lean
  Lean SHA-256: 6A1C8EA0044A3D005EDBD1A52C7F14FC5E6E42D5896EA39335464414DB2F8A97
\<close>

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and coq_prop :: "bool \<Rightarrow> 'e"
    and truep :: 'e
    and emp :: 'e
    and provable :: "'e \<Rightarrow> bool"
  assumes Min: "MinimumAxiomatization impp provable"
begin
notation truep ("TT")

notation andp (infixl "&&" 65)
notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation iffp (infix "<-->" 50)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)
notation sepcon (infixl "\<star>\<^sub>p" 65)


context
  assumes A: "AndAxiomatization impp andp provable"
    and S: "SepconAxiomatization impp sepcon provable"
begin

lemma provable_andp_sepcon_derives:
  shows "\<turnstile>\<^sub>p (((x && y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p z) && (y \<star>\<^sub>p z)))"
proof -
  let ?D = "\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  have DP: "Derivable1FromProvable impp provable ?D"
    by (rule isabelle_canonical_Derivable1FromProvable)
  have B: "BasicDeduction ?D" by (rule Axiomatization2Deduction_bD[OF Min DP])
  have AD: "AndDeduction andp ?D"
    by (rule isabelle_Axiomatization2Deduction_andD[OF DP Min A])
  have SD: "SepconDeduction sepcon ?D"
    by (rule Axiomatization2Deduction_sepconD[OF DP S])
  interpret B: BasicDeduction ?D by fact
  interpret A: AndDeduction andp ?D by fact
  interpret S: SepconDeduction sepcon ?D by fact
  have l: "?D ((x && y) \<star>\<^sub>p z) (x \<star>\<^sub>p z)"
    by (rule S.derivable1_sepcon_mono[OF A.derivable1_andp_elim1 B.derivable1_refl])
  have r: "?D ((x && y) \<star>\<^sub>p z) (y \<star>\<^sub>p z)"
    by (rule S.derivable1_sepcon_mono[OF A.derivable1_andp_elim2 B.derivable1_refl])
  show ?thesis by (rule A.derivable1s_truep_intros[OF l r])
qed

lemma provable_sepcon_andp_derives:
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y && z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) && (x \<star>\<^sub>p z)))"
proof -
  let ?D = "\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
  have DP: "Derivable1FromProvable impp provable ?D"
    by (rule isabelle_canonical_Derivable1FromProvable)
  have B: "BasicDeduction ?D" by (rule Axiomatization2Deduction_bD[OF Min DP])
  have AD: "AndDeduction andp ?D"
    by (rule isabelle_Axiomatization2Deduction_andD[OF DP Min A])
  have SD: "SepconDeduction sepcon ?D"
    by (rule Axiomatization2Deduction_sepconD[OF DP S])
  interpret B: BasicDeduction ?D by fact
  interpret A: AndDeduction andp ?D by fact
  interpret S: SepconDeduction sepcon ?D by fact
  have l: "?D (x \<star>\<^sub>p (y && z)) (x \<star>\<^sub>p y)"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl A.derivable1_andp_elim1])
  have r: "?D (x \<star>\<^sub>p (y && z)) (x \<star>\<^sub>p z)"
    by (rule S.derivable1_sepcon_mono[OF B.derivable1_refl A.derivable1_andp_elim2])
  show ?thesis by (rule A.derivable1s_truep_intros[OF l r])
qed

end

interpretation Min: MinimumAxiomatization impp provable by fact

lemma provable_truep_sepcon_truep:
  assumes Iff: "IffAxiomatization impp iffp provable"
    and T: "TrueAxiomatization truep provable"
    and E: "ExtSeparationLogic impp truep sepcon provable"
  shows "\<turnstile>\<^sub>p (((TT) \<star>\<^sub>p TT) <--> (TT))"
proof -
  interpret T: TrueAxiomatization truep provable by fact
  interpret E: ExtSeparationLogic impp truep sepcon provable by fact
  have fwd: "\<turnstile>\<^sub>p (((TT) \<star>\<^sub>p TT) \<longrightarrow>\<^sub>p TT)"
    by (rule MinimumAxiomatization.aux_minimun_rule00[OF Min T.provable_truep_intros])
  have bwd: "\<turnstile>\<^sub>p ((TT) \<longrightarrow>\<^sub>p ((TT) \<star>\<^sub>p TT))"
    by (rule E.provable_derives_sepcon_truep)
  show ?thesis by (rule provables_iffp_intros[OF Min Iff fwd bwd])
qed

lemma isabelle_derived_provable_iffp_trans:
  assumes Iff: "IffAxiomatization impp iffp provable"
    and xy: "\<turnstile>\<^sub>p (x <--> y)"
    and yz: "\<turnstile>\<^sub>p (y <--> z)"
  shows "\<turnstile>\<^sub>p (x <--> z)"
proof -
  have xy1: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" by (rule provables_iffp_elim1[OF Min Iff xy])
  have yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)" by (rule provables_iffp_elim2[OF Min Iff xy])
  have yz1: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z)" by (rule provables_iffp_elim1[OF Min Iff yz])
  have zy: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p y)" by (rule provables_iffp_elim2[OF Min Iff yz])
  have xz: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p z)" by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min xy1 yz1])
  have zx: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min zy yx])
  show ?thesis by (rule provables_iffp_intros[OF Min Iff xz zx])
qed

lemma isabelle_provable_sepcon_congr:
  assumes Iff: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and xx: "\<turnstile>\<^sub>p (x1 <--> x2)"
    and yy: "\<turnstile>\<^sub>p (y1 <--> y2)"
  shows "\<turnstile>\<^sub>p ((x1 \<star>\<^sub>p y1) <--> (x2 \<star>\<^sub>p y2))"
proof -
  interpret S: SepconAxiomatization impp sepcon provable by fact
  have x12: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" by (rule provables_iffp_elim1[OF Min Iff xx])
  have x21: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)" by (rule provables_iffp_elim2[OF Min Iff xx])
  have y12: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)" by (rule provables_iffp_elim1[OF Min Iff yy])
  have y21: "\<turnstile>\<^sub>p (y2 \<longrightarrow>\<^sub>p y1)" by (rule provables_iffp_elim2[OF Min Iff yy])
  show ?thesis
    by (rule provables_iffp_intros[OF Min Iff
          S.provable_sepcon_mono[OF x12 y12]
          S.provable_sepcon_mono[OF x21 y21]])
qed

lemma isabelle_provable_andp_congr:
  assumes Iff: "IffAxiomatization impp iffp provable"
    and A: "AndAxiomatization impp andp provable"
    and xx: "\<turnstile>\<^sub>p (x1 <--> x2)"
    and yy: "\<turnstile>\<^sub>p (y1 <--> y2)"
  shows "\<turnstile>\<^sub>p ((x1 && y1) <--> (x2 && y2))"
proof -
  interpret M: ProofTheoryPatternsP.Monotonicity impp provable andp
    by (rule andp_Mono[OF Min A])
  have x12: "\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)" by (rule provables_iffp_elim1[OF Min Iff xx])
  have x21: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)" by (rule provables_iffp_elim2[OF Min Iff xx])
  have y12: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)" by (rule provables_iffp_elim1[OF Min Iff yy])
  have y21: "\<turnstile>\<^sub>p (y2 \<longrightarrow>\<^sub>p y1)" by (rule provables_iffp_elim2[OF Min Iff yy])
  show ?thesis
    by (rule provables_iffp_intros[OF Min Iff M.prodp_mono[OF x12 y12]
          M.prodp_mono[OF x21 y21]])
qed

lemma provable_coq_prop_sepcon_andp1:
  assumes Iff: "IffAxiomatization impp iffp provable"
    and A: "AndAxiomatization impp andp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and SC: "SepconCoqPropAxiomatization andp iffp coq_prop sepcon provable"
  shows "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p (R && (\<lceil>P\<rceil>\<^sub>p))) <--> ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)))"
proof -
  interpret SC: SepconCoqPropAxiomatization impp andp iffp coq_prop sepcon provable by fact
  have q_refl: "\<turnstile>\<^sub>p (Q <--> Q)" by (rule provable_iffp_refl[OF Min Iff])
  have p_refl: "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) <--> (\<lceil>P\<rceil>\<^sub>p))"
    by (rule provable_iffp_refl[OF Min Iff])
  have and_comm: "\<turnstile>\<^sub>p ((R && (\<lceil>P\<rceil>\<^sub>p)) <--> ((\<lceil>P\<rceil>\<^sub>p) && R))"
    by (rule provable_andp_comm[OF Min A Iff])
  have argument_congr: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p (R && (\<lceil>P\<rceil>\<^sub>p))) <--> (Q \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && R)))"
    by (rule isabelle_provable_sepcon_congr[OF Iff S q_refl and_comm])
  have base: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && R)) <--> ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)))"
  proof -
    have comm_to_base: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && R)) <--> (((\<lceil>P\<rceil>\<^sub>p) && R) \<star>\<^sub>p Q))"
      by (rule provable_sepcon_impp_comm[OF Min Iff S])
    have source_base: "\<turnstile>\<^sub>p ((((\<lceil>P\<rceil>\<^sub>p) && R) \<star>\<^sub>p Q) <--> ((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q)))"
      by (rule SC.provable_coq_prop_andp_sepcon1)
    have sep_comm: "\<turnstile>\<^sub>p ((R \<star>\<^sub>p Q) <--> (Q \<star>\<^sub>p R))"
      by (rule provable_sepcon_impp_comm[OF Min Iff S])
    have right_congr: "\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q)) <--> ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)))"
      by (rule isabelle_provable_andp_congr[OF Iff A p_refl sep_comm])
    have first_base: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && R)) <--> ((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q)))"
      by (rule isabelle_derived_provable_iffp_trans[OF Iff comm_to_base source_base])
    show ?thesis
      by (rule isabelle_derived_provable_iffp_trans[OF Iff first_base right_congr])
  qed
  show ?thesis
    by (rule isabelle_derived_provable_iffp_trans[OF Iff argument_congr base])
qed

lemma provable_coq_prop_sepcon_andp2:
  assumes Iff: "IffAxiomatization impp iffp provable"
    and A: "AndAxiomatization impp andp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and SC: "SepconCoqPropAxiomatization andp iffp coq_prop sepcon provable"
  shows "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && R)) <--> ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)))"
proof -
  interpret SC: SepconCoqPropAxiomatization impp andp iffp coq_prop sepcon provable by fact
  have comm1: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && R)) <--> (((\<lceil>P\<rceil>\<^sub>p) && R) \<star>\<^sub>p Q))"
    by (rule provable_sepcon_impp_comm[OF Min Iff S])
  have base: "\<turnstile>\<^sub>p ((((\<lceil>P\<rceil>\<^sub>p) && R) \<star>\<^sub>p Q) <--> ((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q)))"
    by (rule SC.provable_coq_prop_andp_sepcon1)
  have refl: "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) <--> (\<lceil>P\<rceil>\<^sub>p))"
    by (rule provable_iffp_refl[OF Min Iff])
  have comm2: "\<turnstile>\<^sub>p ((R \<star>\<^sub>p Q) <--> (Q \<star>\<^sub>p R))"
    by (rule provable_sepcon_impp_comm[OF Min Iff S])
  have congr: "\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q)) <--> ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)))"
    by (rule isabelle_provable_andp_congr[OF Iff A refl comm2])
  have one: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && R)) <--> ((\<lceil>P\<rceil>\<^sub>p) && (R \<star>\<^sub>p Q)))"
    by (rule isabelle_derived_provable_iffp_trans[OF Iff comm1 base])
  show ?thesis by (rule isabelle_derived_provable_iffp_trans[OF Iff one congr])
qed

lemma provable_coq_prop_andp_sepcon2:
  assumes Iff: "IffAxiomatization impp iffp provable"
    and A: "AndAxiomatization impp andp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and SC: "SepconCoqPropAxiomatization andp iffp coq_prop sepcon provable"
  shows "\<turnstile>\<^sub>p (((Q && (\<lceil>P\<rceil>\<^sub>p)) \<star>\<^sub>p R) <--> ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)))"
proof -
  have comm: "\<turnstile>\<^sub>p ((Q && (\<lceil>P\<rceil>\<^sub>p)) <--> ((\<lceil>P\<rceil>\<^sub>p) && Q))"
    by (rule provable_andp_comm[OF Min A Iff])
  have refl: "\<turnstile>\<^sub>p (R <--> R)" by (rule provable_iffp_refl[OF Min Iff])
  have congr: "\<turnstile>\<^sub>p (((Q && (\<lceil>P\<rceil>\<^sub>p)) \<star>\<^sub>p R) <--> (((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R))"
    by (rule isabelle_provable_sepcon_congr[OF Iff S comm refl])
  interpret SC: SepconCoqPropAxiomatization impp andp iffp coq_prop sepcon provable by fact
  have base: "\<turnstile>\<^sub>p ((((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R) <--> ((\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)))"
    by (rule SC.provable_coq_prop_andp_sepcon1)
  show ?thesis by (rule isabelle_derived_provable_iffp_trans[OF Iff congr base])
qed

lemma isabelle_provable_same_antecedent_modus_ponens:
  assumes ab: "\<turnstile>\<^sub>p (a \<longrightarrow>\<^sub>p b)"
    and abc: "\<turnstile>\<^sub>p (a \<longrightarrow>\<^sub>p (b \<longrightarrow>\<^sub>p c))"
  shows "\<turnstile>\<^sub>p (a \<longrightarrow>\<^sub>p c)"
proof -
  have distribute: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p b) \<longrightarrow>\<^sub>p ((a \<longrightarrow>\<^sub>p (b \<longrightarrow>\<^sub>p c)) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p c)))"
    using MinimumAxiomatization.provable_multi_imp_modus_ponens[where xs="[a]" and y=b and z=c, OF Min]
    unfolding MinimumLanguage.multi_imp_def by simp
  have step: "\<turnstile>\<^sub>p ((a \<longrightarrow>\<^sub>p (b \<longrightarrow>\<^sub>p c)) \<longrightarrow>\<^sub>p (a \<longrightarrow>\<^sub>p c))"
    by (rule Min.provables_modus_ponens[OF distribute ab])
  show ?thesis by (rule Min.provables_modus_ponens[OF step abc])
qed

lemma isabelle_sepcon_contradict_impp:
  fixes negp ("~~ _" [70] 70)
  assumes Neg: "IntuitionisticNegAxiomatization impp negp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and G: "GarbageCollectSeparationLogic impp sepcon provable"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p x))"
proof -
  interpret G: GarbageCollectSeparationLogic impp sepcon provable by fact
  have hx: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p x)"
    by (rule G.provable_sepcon_elim1)
  have hnx: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p (~~ x))"
  proof -
    have swap: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p ((~~ x) \<star>\<^sub>p x))"
      by (rule SepconAxiomatization.provable_sepcon_comm_impp[OF S])
    have elim: "\<turnstile>\<^sub>p (((~~ x) \<star>\<^sub>p x) \<longrightarrow>\<^sub>p (~~ x))"
      by (rule G.provable_sepcon_elim1)
    show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min swap elim])
  qed
  have contradiction: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p x)))"
    by (rule provable_contradiction_elim2[OF Min Neg])
  have lifted: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p x)))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min hx contradiction])
  show ?thesis
    by (rule isabelle_provable_same_antecedent_modus_ponens[OF hnx lifted])
qed

lemma GC_Ext_Classical_collapse_aux:
  fixes negp ("~~ _" [70] 70)
    and orp (infixl "||" 60)
  assumes O: "OrAxiomatization impp orp provable"
    and Neg: "IntuitionisticNegAxiomatization impp negp provable"
    and C: "ClassicalAxiomatization impp provable"
    and T: "TrueAxiomatization truep provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and SO: "SepconOrAxiomatization impp orp sepcon provable"
    and G: "GarbageCollectSeparationLogic impp sepcon provable"
    and Ext: "ExtSeparationLogic impp truep sepcon provable"
  shows "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<star>\<^sub>p x))"
proof -
  interpret S: SepconAxiomatization impp sepcon provable by fact
  interpret SO: SepconOrAxiomatization impp orp sepcon provable by fact
  interpret G: GarbageCollectSeparationLogic impp sepcon provable by fact
  interpret Ext: ExtSeparationLogic impp truep sepcon provable by fact
  have excluded: "\<turnstile>\<^sub>p (x || (~~ x))"
    by (rule provable_excluded_middle[OF Min Neg C O])
  have true_to_cases: "\<turnstile>\<^sub>p ((TT) \<longrightarrow>\<^sub>p (x || (~~ x)))"
    by (rule provables_impp_elim[OF Min excluded])
  have to_split: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (x || (~~ x))))"
  proof -
    have refl_x: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
    have mono: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p truep) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (x || (~~ x))))"
      by (rule S.provable_sepcon_mono[OF refl_x true_to_cases])
    show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min Ext.provable_derives_sepcon_truep mono])
  qed
  have distribute: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (x || (~~ x))) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p x) || (x \<star>\<^sub>p (~~ x))))"
  proof -
    have swap: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (x || (~~ x))) \<longrightarrow>\<^sub>p ((x || (~~ x)) \<star>\<^sub>p x))"
      by (rule S.provable_sepcon_comm_impp)
    have dist0: "\<turnstile>\<^sub>p (((x || (~~ x)) \<star>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p x) || ((~~ x) \<star>\<^sub>p x)))"
      by (rule SO.provable_orp_sepcon_derives)
    have right: "\<turnstile>\<^sub>p (((~~ x) \<star>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p x) || (x \<star>\<^sub>p (~~ x))))"
    proof -
      have swap_right: "\<turnstile>\<^sub>p (((~~ x) \<star>\<^sub>p x) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p (~~ x)))"
        by (rule S.provable_sepcon_comm_impp)
      have intro: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p x) || (x \<star>\<^sub>p (~~ x))))"
        by (rule OrAxiomatization.provable_orp_intros2[OF O])
      show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min swap_right intro])
    qed
    have cases: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p x) || ((~~ x) \<star>\<^sub>p x)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p x) || (x \<star>\<^sub>p (~~ x))))"
    proof -
      have intro_left: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p x) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p x) || (x \<star>\<^sub>p (~~ x))))"
        by (rule OrAxiomatization.provable_orp_intros1[OF O])
      show ?thesis by (rule provables_orp_impp_fold[OF Min O intro_left right])
    qed
    have one: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (x || (~~ x))) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p x) || ((~~ x) \<star>\<^sub>p x)))"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min swap dist0])
    show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min one cases])
  qed
  have refl_product: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p x) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p x))"
    by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
  have contradict: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p x))"
    by (rule isabelle_sepcon_contradict_impp[OF Neg S G])
  have collapse_cases: "\<turnstile>\<^sub>p (((x \<star>\<^sub>p x) || (x \<star>\<^sub>p (~~ x))) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p x))"
    by (rule provables_orp_impp_fold[OF Min O refl_product contradict])
  have split_cases: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p x) || (x \<star>\<^sub>p (~~ x))))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min to_split distribute])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min split_cases collapse_cases])
qed

lemma GC_Ext_Classical_collapse:
  assumes A: "AndAxiomatization impp andp provable"
    and O: "OrAxiomatization impp orp provable"
    and Neg: "IntuitionisticNegAxiomatization impp negp provable"
    and Iff: "IffAxiomatization impp iffp provable"
    and C: "ClassicalAxiomatization impp provable"
    and T: "TrueAxiomatization truep provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and SO: "SepconOrAxiomatization impp orp sepcon provable"
    and G: "GarbageCollectSeparationLogic impp sepcon provable"
    and Ext: "ExtSeparationLogic impp truep sepcon provable"
  shows "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) <--> (x && y))"
proof -
  interpret G: GarbageCollectSeparationLogic impp sepcon provable by fact
  interpret S: SepconAxiomatization impp sepcon provable by fact
  have left: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (x && y))"
  proof -
    have first: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p x)" by (rule G.provable_sepcon_elim1)
    have second: "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p y)"
      by (rule provable_sepcon_elim2[OF Min S G])
    show ?thesis by (rule provables_impp_andp_fold[OF Min A first second])
  qed
  have duplicate: "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p ((x && y) \<star>\<^sub>p (x && y)))"
    by (rule GC_Ext_Classical_collapse_aux[OF O Neg C T S SO G Ext])
  have mono: "\<turnstile>\<^sub>p (((x && y) \<star>\<^sub>p (x && y)) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p y))"
    by (rule S.provable_sepcon_mono[OF
          AndAxiomatization.provable_andp_elim1[OF A]
          AndAxiomatization.provable_andp_elim2[OF A]])
  have right: "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p (x \<star>\<^sub>p y))"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min duplicate mono])
  show ?thesis by (rule provables_iffp_intros[OF Min Iff left right])
qed

lemma derivable_emp:
  assumes T: "TrueAxiomatization truep provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and E: "EmpAxiomatization impp sepcon emp provable"
    and G: "GarbageCollectSeparationLogic impp sepcon provable"
  shows "\<turnstile>\<^sub>p emp"
proof -
  interpret T: TrueAxiomatization truep provable by fact
  interpret E: EmpAxiomatization impp sepcon emp provable by fact
  have to_sep: "\<turnstile>\<^sub>p ((TT) \<longrightarrow>\<^sub>p ((TT) \<star>\<^sub>p emp))"
    by (rule E.provable_derives_sepcon_emp)
  have from_sep: "\<turnstile>\<^sub>p (((TT) \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p emp)"
    by (rule provable_sepcon_elim2[OF Min S G])
  have to_emp: "\<turnstile>\<^sub>p ((TT) \<longrightarrow>\<^sub>p emp)"
    by (rule MinimumAxiomatization.aux_minimun_rule02[OF Min to_sep from_sep])
  show ?thesis by (rule Min.provables_modus_ponens[OF to_emp T.provable_truep_intros])
qed

end

end
