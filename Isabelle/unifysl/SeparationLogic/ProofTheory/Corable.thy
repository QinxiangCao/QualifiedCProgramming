theory Corable
  imports "./SeparationRewriteClass"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ProofTheory/Corable.v
  Rocq SHA-256: 81572B8F4CF7B827C257F40443BCC97171763425BC281EDBD8F3244EBCD79D4E
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ProofTheory/Corable.lean
  Lean SHA-256: D283036FADA561AC7D4CD7A40CA51FD1862B44C9CF3BB29E76CCDD3CB35B1E59
\<close>

locale Corable =
  fixes corable :: "'e \<Rightarrow> bool"

locale Corable_withAxiomatization =
  AndLanguage andp + IffLanguage iffp + SepconLanguage sepcon + Provable provable + Corable corable
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"
    and corable :: "'e \<Rightarrow> bool" +
  assumes corable_preserved':
      "\<And>x y. (\<turnstile>\<^sub>p (x <--> y)) \<Longrightarrow> corable x \<Longrightarrow> corable y"
    and corable_andp_sepcon1:
      "\<And>x y z. corable x \<Longrightarrow>
        (\<turnstile>\<^sub>p (((x && y) \<star>\<^sub>p z) <--> (x && (y \<star>\<^sub>p z))))"

locale MinimumCorable =
  MinimumLanguage impp + Corable corable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and corable :: "'e \<Rightarrow> bool" +
  assumes corable_impp:
    "\<And>x y. corable x \<Longrightarrow> corable y \<Longrightarrow> corable (x \<longrightarrow>\<^sub>p y)"

locale SepconCorable =
  SepconLanguage sepcon + Corable corable
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and corable :: "'e \<Rightarrow> bool" +
  assumes corable_sepcon:
    "\<And>x y. corable x \<Longrightarrow> corable y \<Longrightarrow> corable (x \<star>\<^sub>p y)"

locale CoqPropCorable =
  CoqPropLanguage coq_prop + Corable corable
  for coq_prop :: "bool \<Rightarrow> 'e"
    and corable :: "'e \<Rightarrow> bool" +
  assumes corable_coq_prop: "\<And>P. corable (\<lceil>P\<rceil>\<^sub>p)"

context
  fixes impp iffp provable
  assumes Min: "MinimumAxiomatization impp provable"
    and Iff: "IffAxiomatization impp iffp provable"
begin
notation iffp (infix "<-->" 50)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma isabelle_corable_iffp_trans:
  assumes xy: "\<turnstile>\<^sub>p (x <--> y)"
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

lemma isabelle_corable_andp_right_iffp:
  fixes andp (infixl "&&" 65)
  assumes A: "AndAxiomatization impp andp provable"
    and yz: "\<turnstile>\<^sub>p (y <--> z)"
  shows "\<turnstile>\<^sub>p ((x && y) <--> (x && z))"
proof -
  interpret M: ProofTheoryPatternsP.Monotonicity impp provable andp
    by (rule andp_Mono[OF Min A])
  have refl: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p x)" by (rule MinimumAxiomatization.provable_impp_refl[OF Min])
  have yz1: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p z)" by (rule provables_iffp_elim1[OF Min Iff yz])
  have zy: "\<turnstile>\<^sub>p (z \<longrightarrow>\<^sub>p y)" by (rule provables_iffp_elim2[OF Min Iff yz])
  have forward: "\<turnstile>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p (x && z))"
    by (rule M.prodp_mono[OF refl yz1])
  have backward: "\<turnstile>\<^sub>p ((x && z) \<longrightarrow>\<^sub>p (x && y))"
    by (rule M.prodp_mono[OF refl zy])
  show ?thesis by (rule provables_iffp_intros[OF Min Iff forward backward])
qed

lemma corable_sepcon_andp2:
  fixes andp (infixl "&&" 65)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes A: "AndAxiomatization impp andp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and C: "Corable_withAxiomatization andp iffp sepcon provable corable"
    and P: "corable P"
  shows "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p (R && P)) <--> (P && (Q \<star>\<^sub>p R)))"
proof -
  interpret C: Corable_withAxiomatization andp iffp sepcon provable corable by fact
  have h1: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p (R && P)) <--> ((R && P) \<star>\<^sub>p Q))"
    by (rule provable_sepcon_impp_comm[OF Min Iff S])
  have and_comm: "\<turnstile>\<^sub>p ((R && P) <--> (P && R))"
    by (rule provable_andp_comm[OF Min A Iff])
  have refl_Q: "\<turnstile>\<^sub>p (Q <--> Q)" by (rule provable_iffp_refl[OF Min Iff])
  have h2: "\<turnstile>\<^sub>p (((R && P) \<star>\<^sub>p Q) <--> ((P && R) \<star>\<^sub>p Q))"
    by (rule provables_sepcon_proper_iffp[proper_rule, OF Min Iff S and_comm refl_Q])
  have h3: "\<turnstile>\<^sub>p (((P && R) \<star>\<^sub>p Q) <--> (P && (R \<star>\<^sub>p Q)))"
    by (rule C.corable_andp_sepcon1[OF P])
  have sep_comm: "\<turnstile>\<^sub>p ((R \<star>\<^sub>p Q) <--> (Q \<star>\<^sub>p R))"
    by (rule provable_sepcon_impp_comm[OF Min Iff S])
  have h4: "\<turnstile>\<^sub>p ((P && (R \<star>\<^sub>p Q)) <--> (P && (Q \<star>\<^sub>p R)))"
    by (rule isabelle_corable_andp_right_iffp[OF A sep_comm])
  have h12: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p (R && P)) <--> ((P && R) \<star>\<^sub>p Q))"
    by (rule isabelle_corable_iffp_trans[OF h1 h2])
  have h123: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p (R && P)) <--> (P && (R \<star>\<^sub>p Q)))"
    by (rule isabelle_corable_iffp_trans[OF h12 h3])
  show ?thesis by (rule isabelle_corable_iffp_trans[OF h123 h4])
qed

lemma corable_sepcon_andp1:
  fixes andp (infixl "&&" 65)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes A: "AndAxiomatization impp andp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and C: "Corable_withAxiomatization andp iffp sepcon provable corable"
    and P: "corable P"
  shows "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p (P && R)) <--> (P && (Q \<star>\<^sub>p R)))"
proof -
  interpret C: Corable_withAxiomatization andp iffp sepcon provable corable by fact
  have h1: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p (P && R)) <--> ((P && R) \<star>\<^sub>p Q))"
    by (rule provable_sepcon_impp_comm[OF Min Iff S])
  have h2: "\<turnstile>\<^sub>p (((P && R) \<star>\<^sub>p Q) <--> (P && (R \<star>\<^sub>p Q)))"
    by (rule C.corable_andp_sepcon1[OF P])
  have sep_comm: "\<turnstile>\<^sub>p ((R \<star>\<^sub>p Q) <--> (Q \<star>\<^sub>p R))"
    by (rule provable_sepcon_impp_comm[OF Min Iff S])
  have h3: "\<turnstile>\<^sub>p ((P && (R \<star>\<^sub>p Q)) <--> (P && (Q \<star>\<^sub>p R)))"
    by (rule isabelle_corable_andp_right_iffp[OF A sep_comm])
  have h12: "\<turnstile>\<^sub>p ((Q \<star>\<^sub>p (P && R)) <--> (P && (R \<star>\<^sub>p Q)))"
    by (rule isabelle_corable_iffp_trans[OF h1 h2])
  show ?thesis by (rule isabelle_corable_iffp_trans[OF h12 h3])
qed

lemma corable_andp_sepcon2:
  fixes andp (infixl "&&" 65)
    and sepcon (infixl "\<star>\<^sub>p" 65)
  assumes A: "AndAxiomatization impp andp provable"
    and S: "SepconAxiomatization impp sepcon provable"
    and C: "Corable_withAxiomatization andp iffp sepcon provable corable"
    and P: "corable P"
  shows "\<turnstile>\<^sub>p (((Q && P) \<star>\<^sub>p R) <--> (P && (Q \<star>\<^sub>p R)))"
proof -
  interpret C: Corable_withAxiomatization andp iffp sepcon provable corable by fact
  have and_comm: "\<turnstile>\<^sub>p ((Q && P) <--> (P && Q))"
    by (rule provable_andp_comm[OF Min A Iff])
  have refl_R: "\<turnstile>\<^sub>p (R <--> R)" by (rule provable_iffp_refl[OF Min Iff])
  have h1: "\<turnstile>\<^sub>p (((Q && P) \<star>\<^sub>p R) <--> ((P && Q) \<star>\<^sub>p R))"
    by (rule provables_sepcon_proper_iffp[proper_rule, OF Min Iff S and_comm refl_R])
  have h2: "\<turnstile>\<^sub>p (((P && Q) \<star>\<^sub>p R) <--> (P && (Q \<star>\<^sub>p R)))"
    by (rule C.corable_andp_sepcon1[OF P])
  show ?thesis by (rule isabelle_corable_iffp_trans[OF h1 h2])
qed

end

lemma CoqPropCorable2SepconCoqPropAX:
  assumes C: "Corable_withAxiomatization andp iffp sepcon provable corable"
    and CP: "CoqPropCorable coq_prop corable"
  shows "SepconCoqPropAxiomatization andp iffp coq_prop sepcon provable"
proof -
  interpret C: Corable_withAxiomatization andp iffp sepcon provable corable by fact
  interpret CP: CoqPropCorable coq_prop corable by fact
  show ?thesis by standard
    (rule C.corable_andp_sepcon1[OF CP.corable_coq_prop])
qed

end
