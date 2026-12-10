theory TheoryOfSeparationAxioms
  imports "./SeparationLogic"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ProofTheory/TheoryOfSeparationAxioms.v
  Rocq SHA-256: 02BED12B720038F907F429E0F23010189F6FB8E2F9C29B8D1872387F6BB5F3F4
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ProofTheory/TheoryOfSeparationAxioms.lean
  Lean SHA-256: E2DE8CF1A1302BBC8D84F2BF31AA50620D68E329A0791CCF4E8CB4BD8FDD26D5

  The four source classes are independent locales.  Their leading-underscore
  field names are quoted only because of Isabelle identifier syntax.
\<close>

locale SepconMonoAxiomatization =
  MinimumLanguage impp + SepconLanguage sepcon + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes "__provable_sepcon_mono":
    "\<And>x1 x2 y1 y2. (\<turnstile>\<^sub>p (x1 \<longrightarrow>\<^sub>p x2)) \<Longrightarrow>
      (\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)) \<Longrightarrow>
      (\<turnstile>\<^sub>p ((x1 \<star>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<star>\<^sub>p y2)))"

locale SepconAxiomatization_weak =
  MinimumLanguage impp + SepconLanguage sepcon + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes "__provable_sepcon_comm_impp":
      "\<And>x y. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p x)))"
    and "__provable_sepcon_assoc1":
      "\<And>x y z. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z)))"

locale SepconAxiomatization_weak_iffp =
  IffLanguage iffp + SepconLanguage sepcon + Provable provable
  for iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes "__sepcon_comm":
      "\<And>x y. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) <--> (y \<star>\<^sub>p x)))"
    and "__sepcon_assoc":
      "\<And>x y z. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) <--> ((x \<star>\<^sub>p y) \<star>\<^sub>p z)))"

locale EmpAxiomatization_iffp =
  IffLanguage iffp + SepconLanguage sepcon + EmpLanguage emp + Provable provable
  for iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and emp :: 'e
    and provable :: "'e \<Rightarrow> bool" +
  assumes "__sepcon_emp": "\<And>x. (\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) <--> x))"

lemma SepconAxiomatizationWeak2SepconAxiomatization:
  assumes W: "SepconAxiomatization_weak impp sepcon provable"
    and M: "SepconMonoAxiomatization impp sepcon provable"
  shows "SepconAxiomatization impp sepcon provable"
proof -
  interpret W: SepconAxiomatization_weak impp sepcon provable by fact
  interpret M: SepconMonoAxiomatization impp sepcon provable by fact
  show ?thesis by standard
    (rule "W.__provable_sepcon_comm_impp",
     rule "W.__provable_sepcon_assoc1",
     rule "M.__provable_sepcon_mono")
qed

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma Adj2SepconMono:
  assumes W: "WandAxiomatization impp sepcon wand provable"
    and S: "SepconAxiomatization_weak impp sepcon provable"
  shows "SepconMonoAxiomatization impp sepcon provable"
proof -
  interpret S: SepconAxiomatization_weak impp sepcon provable by fact
  have C: "ProofTheoryPatternsP.Commutativity impp provable sepcon"
    by standard (rule "S.__provable_sepcon_comm_impp")
  have Adj: "ProofTheoryPatternsP.Adjointness impp provable sepcon wand"
    by (rule wand_sepcon_Adj[OF W])
  have M: "ProofTheoryPatternsP.Monotonicity impp provable sepcon"
    by (rule ProofTheoryPatternsP.Adjoint2Mono[OF AX Adj C])
  show ?thesis
    by standard (rule ProofTheoryPatternsP.prodp_mono[OF M])
qed

lemma SepconAxiomatizationWeakIff2SepconAxiomatizationWeak:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes I: "IffAxiomatization impp iffp provable"
    and S: "SepconAxiomatization_weak_iffp iffp sepcon provable"
  shows "SepconAxiomatization_weak impp sepcon provable"
proof -
  interpret S: SepconAxiomatization_weak_iffp iffp sepcon provable by fact
  show ?thesis
  proof
    fix x y
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p y) \<longrightarrow>\<^sub>p (y \<star>\<^sub>p x))"
      by (rule provables_iffp_elim1[OF AX I "S.__sepcon_comm"])
  next
    fix x y z
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p (y \<star>\<^sub>p z)) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p y) \<star>\<^sub>p z))"
      by (rule provables_iffp_elim1[OF AX I "S.__sepcon_assoc"])
  qed
qed

lemma Adj2SepconOr:
  fixes iffp (infix "<-->" 50)
    and orp (infixl "||" 60)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes I: "IffAxiomatization impp iffp provable"
    and O: "OrAxiomatization impp orp provable"
    and W: "WandAxiomatization impp sepcon wand provable"
  shows "SepconOrAxiomatization impp orp sepcon provable"
proof -
  have Adj: "ProofTheoryPatternsP.Adjointness impp provable sepcon wand"
    by (rule wand_sepcon_Adj[OF W])
  have D: "ProofTheoryPatternsP.RightDistr impp provable sepcon orp"
    by (rule P.Adjoint2RDistr[OF AX O Adj])
  show ?thesis
  proof
    fix x y z
    have eq: "\<turnstile>\<^sub>p (((x || y) \<star>\<^sub>p z) <--> ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z)))"
      by (rule P.prodp_sump_distr_r[OF AX I D])
    show "\<turnstile>\<^sub>p (((x || y) \<star>\<^sub>p z) \<longrightarrow>\<^sub>p ((x \<star>\<^sub>p z) || (y \<star>\<^sub>p z)))"
      by (rule provables_iffp_elim1[OF AX I eq])
  qed
qed

lemma Adj2SepconFalse:
  fixes falsep ("FF")
    and iffp (infix "<-->" 50)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes I: "IffAxiomatization impp iffp provable"
    and F: "FalseAxiomatization impp falsep provable"
    and W: "WandAxiomatization impp sepcon wand provable"
  shows "SepconFalseAxiomatization impp falsep sepcon provable"
proof -
  have Adj: "ProofTheoryPatternsP.Adjointness impp provable sepcon wand"
    by (rule wand_sepcon_Adj[OF W])
  show ?thesis
  proof
    fix x
    have eq: "\<turnstile>\<^sub>p ((FF \<star>\<^sub>p x) <--> FF)"
      by (rule P.falsep_prodp[OF AX I F Adj])
    show "\<turnstile>\<^sub>p ((FF \<star>\<^sub>p x) \<longrightarrow>\<^sub>p falsep)"
      by (rule provables_iffp_elim1[OF AX I eq])
  qed
qed

end

lemma Adj2SepconCoqProp:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and iffp (infix "<-->" 50)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
    and sepcon (infixl "\<star>\<^sub>p" 65)
    and wand (infixr "-\<star>\<^sub>p" 55)
  assumes Min: "MinimumAxiomatization impp provable"
    and A: "AndAxiomatization impp andp provable"
    and I: "IffAxiomatization impp iffp provable"
    and C: "CoqPropAxiomatization impp coq_prop provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and W: "WandAxiomatization impp sepcon wand provable"
  shows "SepconCoqPropAxiomatization andp iffp coq_prop sepcon provable"
proof -
  interpret Min: MinimumAxiomatization impp provable by fact
  interpret S: SepconAxiomatization impp sepcon provable by fact
  interpret W: WandAxiomatization impp sepcon wand provable by fact
  show ?thesis
  proof
    fix P Q R
    let ?src = "((\<lceil>P\<rceil>\<^sub>p) && Q) \<star>\<^sub>p R"
    let ?dst = "(\<lceil>P\<rceil>\<^sub>p) && (Q \<star>\<^sub>p R)"
    have qwand: "P \<Longrightarrow> (\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p (R -\<star>\<^sub>p (\<lceil>P\<rceil>\<^sub>p))))"
    proof -
      assume HP: P
      have cp: "\<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p)"
        by (rule CoqPropAxiomatization.provables_coq_prop_intros[OF C HP])
      have product_cp: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p R) \<longrightarrow>\<^sub>p (\<lceil>P\<rceil>\<^sub>p))"
        by (rule MinimumAxiomatization.aux_minimun_rule00[OF Min cp])
      show "\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p (R -\<star>\<^sub>p (\<lceil>P\<rceil>\<^sub>p)))"
        using W.provables_wand_sepcon_adjoint product_cp by blast
    qed
    have src_cp: "\<turnstile>\<^sub>p (?src \<longrightarrow>\<^sub>p (\<lceil>P\<rceil>\<^sub>p))"
    proof -
      have left_wand: "\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && Q) \<longrightarrow>\<^sub>p (R -\<star>\<^sub>p (\<lceil>P\<rceil>\<^sub>p)))"
        by (rule provables_coq_prop_andp_derives[OF Min C A qwand])
      show ?thesis using W.provables_wand_sepcon_adjoint left_wand by blast
    qed
    have src_sep: "\<turnstile>\<^sub>p (?src \<longrightarrow>\<^sub>p (Q \<star>\<^sub>p R))"
      by (rule S.provable_sepcon_mono[OF
            AndAxiomatization.provable_andp_elim2[OF A]
            MinimumAxiomatization.provable_impp_refl[OF Min]])
    have forward: "\<turnstile>\<^sub>p (?src \<longrightarrow>\<^sub>p ?dst)"
      by (rule provables_impp_andp_fold[OF Min A src_cp src_sep])

    have backward: "\<turnstile>\<^sub>p (?dst \<longrightarrow>\<^sub>p ?src)"
    proof (rule provables_coq_prop_andp_derives[OF Min C A])
      assume HP: P
      have eq: "\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && Q) <--> Q)"
        by (rule provables_coq_prop_andp[OF Min C A I HP])
      have q_pair: "\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && Q))"
        by (rule provables_iffp_elim2[OF Min I eq])
      show "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p R) \<longrightarrow>\<^sub>p ?src)"
        by (rule S.provable_sepcon_mono[OF q_pair MinimumAxiomatization.provable_impp_refl[OF Min]])
    qed
    show "\<turnstile>\<^sub>p (?src <--> ?dst)"
      by (rule provables_iffp_intros[OF Min I forward backward])
  qed
qed

lemma EmpAxiomatizationIff2EmpAxiomatization:
  fixes impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes AX: "MinimumAxiomatization impp provable"
    and I: "IffAxiomatization impp iffp provable"
    and E: "EmpAxiomatization_iffp iffp sepcon emp provable"
  shows "EmpAxiomatization impp sepcon emp provable"
proof -
  interpret E: EmpAxiomatization_iffp iffp sepcon emp provable by fact
  show ?thesis
  proof
    fix x
    show "\<turnstile>\<^sub>p ((x \<star>\<^sub>p emp) \<longrightarrow>\<^sub>p x)"
      by (rule provables_iffp_elim1[OF AX I "E.__sepcon_emp"])
  next
    fix x
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (x \<star>\<^sub>p emp))"
      by (rule provables_iffp_elim2[OF AX I "E.__sepcon_emp"])
  qed
qed

end
