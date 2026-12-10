theory ProofRules
  imports
    "../../PropositionalLogic/ProofTheory/Classical"
    "../../PropositionalLogic/ProofTheory/PropositionalProofTheoryPatterns"
    "../MetaLogicInjSyntax"
begin

text \<open>
  Rocq: Rocq/unifysl/MetaLogicInj/ProofTheory/ProofRules.v
  Rocq SHA-256: 5617D915FAC5D8A6A6CB249ABFB95D1B1326EB6C879354A570C67723A502B921
  Lean: Lean/unifysl/Unifysl/MetaLogicInj/ProofTheory/ProofRules.lean
  Lean SHA-256: DCC27B2959858AB26A386E515BDE51CC76C7A44373CCB664BAB3305467958392
\<close>

locale CoqPropAxiomatization =
  MinimumLanguage impp + CoqPropLanguage coq_prop + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and coq_prop :: "bool \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provables_coq_prop_intros:
      "\<And>P. P \<Longrightarrow> (\<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p))"
    and provables_coq_prop_elim:
      "\<And>P x. (P \<Longrightarrow> (\<turnstile>\<^sub>p x)) \<Longrightarrow> (\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p x))"

locale CoqPropImpAxiomatization =
  MinimumLanguage impp + CoqPropLanguage coq_prop + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and coq_prop :: "bool \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_coq_prop_impp_derives:
    "\<And>P Q. (\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)) \<longrightarrow>\<^sub>p (\<lceil>(P \<longrightarrow> Q)\<rceil>\<^sub>p)))"

locale CoqPropSequentCalculus =
  MinimumLanguage impp + CoqPropLanguage coq_prop + Derivable derivable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and coq_prop :: "bool \<Rightarrow> 'e"
    and derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool" +
  assumes derivables_coq_prop_intros:
      "\<And>P \<Phi>. P \<Longrightarrow> (\<Phi> |--- (\<lceil>P\<rceil>\<^sub>p))"
    and derivables_coq_prop_elim:
      "\<And>P \<Phi> x. (P \<Longrightarrow> (\<Phi> |--- x)) \<Longrightarrow>
        ((insert (\<lceil>P\<rceil>\<^sub>p) \<Phi>) |--- x)"
    and derivable_coq_prop_impp_l:
      "\<And>P Q \<Phi>. ((insert ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)) \<Phi>) |--- (\<lceil>(P \<longrightarrow> Q)\<rceil>\<^sub>p))"

locale CoqPropDeduction =
  TrueLanguage truep + CoqPropLanguage coq_prop + Derivable1 derivable1
  for truep :: 'e and coq_prop :: "bool \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1s_coq_prop_r:
      "\<And>P x. P \<Longrightarrow> (x |-- (\<lceil>P\<rceil>\<^sub>p))"
    and derivable1s_coq_prop_l:
      "\<And>P x. (P \<Longrightarrow> (TT |-- x)) \<Longrightarrow> ((\<lceil>P\<rceil>\<^sub>p) |-- x)"

locale CoqPropImpDeduction =
  MinimumLanguage impp + CoqPropLanguage coq_prop + Derivable1 derivable1
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and coq_prop :: "bool \<Rightarrow> 'e"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_coq_prop_impp_derives:
    "\<And>P Q. (((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)) |-- (\<lceil>(P \<longrightarrow> Q)\<rceil>\<^sub>p))"

lemmas coq_prop_intros = CoqPropAxiomatization.provables_coq_prop_intros
lemmas coq_prop_elim = CoqPropAxiomatization.provables_coq_prop_elim
lemmas coq_prop_impp = CoqPropImpAxiomatization.provable_coq_prop_impp_derives
lemmas derivable_coq_prop_intros = CoqPropSequentCalculus.derivables_coq_prop_intros
lemmas derivable_coq_prop_elim = CoqPropSequentCalculus.derivables_coq_prop_elim
lemmas derivable_coq_prop_impp_left = CoqPropSequentCalculus.derivable_coq_prop_impp_l
lemmas coq_prop_right = CoqPropDeduction.derivable1s_coq_prop_r
lemmas coq_prop_left = CoqPropDeduction.derivable1s_coq_prop_l
lemmas derivable1_coq_prop_impp = CoqPropImpDeduction.derivable1_coq_prop_impp_derives

context
  fixes coq_prop impp provable
  assumes AX: "MinimumAxiomatization impp provable"
    and C: "CoqPropAxiomatization impp coq_prop provable"
begin
notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation C: CoqPropAxiomatization impp coq_prop provable by fact
interpretation AX: MinimumAxiomatization impp provable by fact

lemma provables_coq_prop_truep:
  fixes iffp (infix "<-->" 50)
    and truep ("TT")
  assumes T: "TrueAxiomatization truep provable"
    and I: "IffAxiomatization impp iffp provable"
    and P: P
  shows "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) <--> TT)"
proof -
  have forward: "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p truep)"
    by (rule C.provables_coq_prop_elim) (rule TrueAxiomatization.provable_truep_intros[OF T])
  have cp: "\<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p)" by (rule C.provables_coq_prop_intros[OF P])
  have backward: "\<turnstile>\<^sub>p (TT \<longrightarrow>\<^sub>p (\<lceil>P\<rceil>\<^sub>p))"
    by (rule MinimumAxiomatization.aux_minimun_rule00[OF AX cp])
  show ?thesis by (rule provables_iffp_intros[OF AX I forward backward])
qed

lemma provables_coq_prop_andp:
  fixes andp (infixl "&&" 65)
    and iffp (infix "<-->" 50)
  assumes A: "AndAxiomatization impp andp provable"
    and I: "IffAxiomatization impp iffp provable"
    and P: P
  shows "\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && Q) <--> Q)"
proof -
  interpret A: AndAxiomatization impp andp provable by fact
  have cp: "\<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p)" by (rule C.provables_coq_prop_intros[OF P])
  have qcp: "\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p (\<lceil>P\<rceil>\<^sub>p))" by (rule MinimumAxiomatization.aux_minimun_rule00[OF AX cp])
  have qq: "\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p Q)" by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  have backward: "\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && Q))"
    by (rule provables_impp_andp_fold[OF AX A qcp qq])
  show ?thesis
    by (rule provables_iffp_intros[OF AX I A.provable_andp_elim2 backward])
qed

lemma provables_andp_coq_prop:
  fixes andp (infixl "&&" 65)
    and iffp (infix "<-->" 50)
  assumes A: "AndAxiomatization impp andp provable"
    and I: "IffAxiomatization impp iffp provable"
    and P: P
  shows "\<turnstile>\<^sub>p ((Q && (\<lceil>P\<rceil>\<^sub>p)) <--> Q)"
proof -
  interpret A: AndAxiomatization impp andp provable by fact
  have cp: "\<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p)" by (rule C.provables_coq_prop_intros[OF P])
  have qcp: "\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p (\<lceil>P\<rceil>\<^sub>p))" by (rule MinimumAxiomatization.aux_minimun_rule00[OF AX cp])
  have qq: "\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p Q)" by (rule MinimumAxiomatization.provable_impp_refl[OF AX])
  have backward: "\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p (Q && (\<lceil>P\<rceil>\<^sub>p)))"
    by (rule provables_impp_andp_fold[OF AX A qq qcp])
  show ?thesis
    by (rule provables_iffp_intros[OF AX I A.provable_andp_elim1 backward])
qed

lemma provables_coq_prop_andp_derives:
  fixes andp (infixl "&&" 65)
  assumes A: "AndAxiomatization impp andp provable"
    and H: "P \<Longrightarrow> (\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p R))"
  shows "\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && Q) \<longrightarrow>\<^sub>p R)"
proof -
  have curried: "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (Q \<longrightarrow>\<^sub>p R))"
    by (rule C.provables_coq_prop_elim) (rule H)
  show ?thesis
    by (rule AX.provables_modus_ponens[OF provable_impp_curry[OF AX A] curried])
qed

lemma provables_andp_coq_prop_derives:
  fixes andp (infixl "&&" 65)
  assumes A: "AndAxiomatization impp andp provable"
    and H: "P \<Longrightarrow> (\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p R))"
  shows "\<turnstile>\<^sub>p ((Q && (\<lceil>P\<rceil>\<^sub>p)) \<longrightarrow>\<^sub>p R)"
proof -
  have swap: "\<turnstile>\<^sub>p ((Q && (\<lceil>P\<rceil>\<^sub>p)) \<longrightarrow>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && Q))"
    by (rule provable_andp_impp_comm[OF AX A])
  have target: "\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && Q) \<longrightarrow>\<^sub>p R)"
    by (rule provables_coq_prop_andp_derives[OF A H])
  show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX swap target])
qed

lemma provables_impp_coq_prop:
  assumes P: P
  shows "\<turnstile>\<^sub>p (Q \<longrightarrow>\<^sub>p (\<lceil>P\<rceil>\<^sub>p))"
proof -
  show ?thesis
    by (rule MinimumAxiomatization.aux_minimun_rule00[OF AX C.provables_coq_prop_intros[OF P]])
qed

lemma provable_coq_prop_and:
  fixes andp (infixl "&&" 65)
    and iffp (infix "<-->" 50)
  assumes A: "AndAxiomatization impp andp provable"
    and I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((\<lceil>(P \<and> Q)\<rceil>\<^sub>p) <--> ((\<lceil>P\<rceil>\<^sub>p) && (\<lceil>Q\<rceil>\<^sub>p)))"
proof -
  have forward: "\<turnstile>\<^sub>p ((\<lceil>(P \<and> Q)\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && (\<lceil>Q\<rceil>\<^sub>p)))"
  proof (rule C.provables_coq_prop_elim)
    assume PQ: "P \<and> Q"
    have p: "\<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p)" by (rule C.provables_coq_prop_intros) (use PQ in blast)
    have q: "\<turnstile>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)" by (rule C.provables_coq_prop_intros) (use PQ in blast)
    show "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) && (\<lceil>Q\<rceil>\<^sub>p))"
      by (rule provables_andp_intros[OF AX A p q])
  qed
  have curried: "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>(P \<and> Q)\<rceil>\<^sub>p)))"
  proof (rule C.provables_coq_prop_elim)
    assume HP: P
    show "\<turnstile>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>(P \<and> Q)\<rceil>\<^sub>p))"
    proof (rule C.provables_coq_prop_elim)
      assume HQ: Q
      show "\<turnstile>\<^sub>p (\<lceil>(P \<and> Q)\<rceil>\<^sub>p)"
        by (rule C.provables_coq_prop_intros) (use HP HQ in blast)
    qed
  qed
  have backward: "\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) && (\<lceil>Q\<rceil>\<^sub>p)) \<longrightarrow>\<^sub>p (\<lceil>(P \<and> Q)\<rceil>\<^sub>p))"
    by (rule MinimumAxiomatization.provables_modus_ponens[OF AX
          provable_impp_curry[OF AX A] curried])
  show ?thesis by (rule provables_iffp_intros[OF AX I forward backward])
qed

lemma provable_coq_prop_or:
  fixes iffp (infix "<-->" 50)
    and orp (infixl "||" 60)
  assumes O: "OrAxiomatization impp orp provable"
    and I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((\<lceil>(P \<or> Q)\<rceil>\<^sub>p) <--> ((\<lceil>P\<rceil>\<^sub>p) || (\<lceil>Q\<rceil>\<^sub>p)))"
proof -
  have forward: "\<turnstile>\<^sub>p ((\<lceil>(P \<or> Q)\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) || (\<lceil>Q\<rceil>\<^sub>p)))"
  proof (rule C.provables_coq_prop_elim)
    assume "P \<or> Q"
    then show "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) || (\<lceil>Q\<rceil>\<^sub>p))"
    proof
      assume HP: P
      show ?thesis by (rule provables_orp_intros1[OF AX O C.provables_coq_prop_intros[OF HP]])
    next
      assume HQ: Q
      show ?thesis by (rule provables_orp_intros2[OF AX O C.provables_coq_prop_intros[OF HQ]])
    qed
  qed
  have left: "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>(P \<or> Q)\<rceil>\<^sub>p))"
    by (rule C.provables_coq_prop_elim, rule C.provables_coq_prop_intros) blast
  have right: "\<turnstile>\<^sub>p ((\<lceil>Q\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>(P \<or> Q)\<rceil>\<^sub>p))"
    by (rule C.provables_coq_prop_elim, rule C.provables_coq_prop_intros) blast
  have backward: "\<turnstile>\<^sub>p (((\<lceil>P\<rceil>\<^sub>p) || (\<lceil>Q\<rceil>\<^sub>p)) \<longrightarrow>\<^sub>p (\<lceil>(P \<or> Q)\<rceil>\<^sub>p))"
    by (rule provables_orp_impp_fold[OF AX O left right])
  show ?thesis by (rule provables_iffp_intros[OF AX I forward backward])
qed

lemma provable_coq_prop_imply:
  fixes iffp (infix "<-->" 50)
  assumes CI: "CoqPropImpAxiomatization impp coq_prop provable"
    and I: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((\<lceil>(P \<longrightarrow> Q)\<rceil>\<^sub>p) <--> ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)))"
proof -
  interpret CI: CoqPropImpAxiomatization impp coq_prop provable by fact
  have forward: "\<turnstile>\<^sub>p ((\<lceil>(P \<longrightarrow> Q)\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)))"
  proof (rule C.provables_coq_prop_elim)
    assume PQ: "P \<longrightarrow> Q"
    show "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p))"
    proof (rule C.provables_coq_prop_elim)
      assume HP: P
      have HQ: Q using PQ HP by blast
      then show "\<turnstile>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p)" by (rule C.provables_coq_prop_intros)
    qed
  qed
  show ?thesis
    by (rule provables_iffp_intros[OF AX I forward
          CI.provable_coq_prop_impp_derives])
qed

end

lemma Deduction2Axiomatization_coq_prop_AX:
  fixes coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and derivable1 (infix "|--" 40)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
    and truep ("TT")
  assumes C: "CoqPropDeduction truep coq_prop derivable1"
    and AX: "MinimumAxiomatization impp provable"
    and B: "BasicDeduction derivable1"
    and T: "TrueDeduction truep derivable1"
    and DP: "Derivable1FromProvable impp provable derivable1"
    and PD: "ProvableFromDerivable1 impp provable derivable1"
  shows "CoqPropAxiomatization impp coq_prop provable"
proof -
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  interpret DP: Derivable1FromProvable impp provable derivable1 by fact
  have PT: "\<And>x. (\<turnstile>\<^sub>p x) \<longleftrightarrow> (TT |-- x)"
    by (rule provable_derivable1_true[OF AX T DP PD])
  show ?thesis
  proof
    fix P :: bool
    assume P
    then have "TT |-- (\<lceil>P\<rceil>\<^sub>p)"
      by (rule C.derivable1s_coq_prop_r)
    then show "\<turnstile>\<^sub>p (\<lceil>P\<rceil>\<^sub>p)" using PT by blast
  next
    fix P :: bool and x
    assume H: "P \<Longrightarrow> (\<turnstile>\<^sub>p x)"
    have d: "(\<lceil>P\<rceil>\<^sub>p) |-- x"
    proof (rule C.derivable1s_coq_prop_l)
      assume P
      then have "\<turnstile>\<^sub>p x" by (rule H)
      then show "TT |-- x" using PT by blast
    qed
    show "\<turnstile>\<^sub>p ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p x)" using d DP.derivable1_provable by blast
  qed
qed

lemma Deduction2Axiomatization_coq_prop_impp_AX:
  assumes C: "CoqPropImpDeduction impp coq_prop derivable1"
    and DP: "Derivable1FromProvable impp provable derivable1"
  shows "CoqPropImpAxiomatization impp coq_prop provable"
proof -
  interpret C: CoqPropImpDeduction impp coq_prop derivable1 by fact
  interpret DP: Derivable1FromProvable impp provable derivable1 by fact
  show ?thesis
    by standard
      (simp only: DP.derivable1_provable[symmetric],
        rule C.derivable1_coq_prop_impp_derives)
qed

register_conversion reg_Deduction2Axiomatization_coq_prop_AX D12P_reg_token 8 coq_prop_AX Deduction2Axiomatization_coq_prop_AX

register_conversion reg_Deduction2Axiomatization_coq_prop_impp_AX D12P_reg_token 9 provable_coq_prop_impp_derives_AX Deduction2Axiomatization_coq_prop_impp_AX

context
  fixes andp coq_prop derivable1 impp truep
  assumes B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
begin
notation truep ("TT")

notation andp (infixl "&&" 65)
notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation derivable1 (infix "|--" 40)
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)

interpretation B: BasicDeduction derivable1 by fact
interpretation A: AndDeduction andp derivable1 by fact
interpretation Adj: ImpAndAdjointDeduction impp andp derivable1 by fact
interpretation C: CoqPropDeduction truep coq_prop derivable1 by fact

lemma derivable1s_coq_prop_andp_l:
  assumes H: "P \<Longrightarrow> (Q |-- R)"
  shows "((\<lceil>P\<rceil>\<^sub>p) && Q) |-- R"
proof -
  have cp_imp: "(\<lceil>P\<rceil>\<^sub>p) |-- (Q \<longrightarrow>\<^sub>p R)"
  proof (rule C.derivable1s_coq_prop_l)
    assume HP: P
    have tq_q: "((TT) && Q) |-- Q" by (rule A.derivable1_andp_elim2)
    have tq_r: "((TT) && Q) |-- R"
      by (rule B.derivable1_trans[OF tq_q H[OF HP]])
    show "(TT) |-- (Q \<longrightarrow>\<^sub>p R)"
      using tq_r Adj.derivable1s_impp_andp_adjoint by blast
  qed
  show ?thesis using cp_imp Adj.derivable1s_impp_andp_adjoint by blast
qed

lemma derivable1s_andp_coq_prop_l:
  assumes H: "P \<Longrightarrow> (Q |-- R)"
  shows "(Q && (\<lceil>P\<rceil>\<^sub>p)) |-- R"
proof -
  have swap: "(Q && (\<lceil>P\<rceil>\<^sub>p)) |-- ((\<lceil>P\<rceil>\<^sub>p) && Q)"
    by (rule derivable1_andp_comm[OF A])
  have target: "((\<lceil>P\<rceil>\<^sub>p) && Q) |-- R"
    by (rule derivable1s_coq_prop_andp_l[OF H])
  show ?thesis by (rule BasicDeduction.derivable1_trans[OF B swap target])
qed

end

lemma derivable1s_coq_prop_andp_r:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and derivable1 (infix "|--" 40)
  assumes A: "AndDeduction andp derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
    and rq: "R |-- Q" and HP: "P"
  shows "R |-- ((\<lceil>P\<rceil>\<^sub>p) && Q)"
proof -
  interpret A: AndDeduction andp derivable1 by fact
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  have rp: "R |-- (\<lceil>P\<rceil>\<^sub>p)" by (rule C.derivable1s_coq_prop_r[OF HP])
  show ?thesis by (rule A.derivable1s_truep_intros[OF rp rq])
qed

context
  fixes coq_prop derivable1 truep
  assumes C: "CoqPropDeduction truep coq_prop derivable1"
begin
notation truep ("TT")

notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation derivable1 (infix "|--" 40)

interpretation C: CoqPropDeduction truep coq_prop derivable1 by fact

lemma derivables_coq_prop_imply:
  assumes PQ: "P \<Longrightarrow> Q"
  shows "(\<lceil>P\<rceil>\<^sub>p) |-- (\<lceil>Q\<rceil>\<^sub>p)"
proof -
  show ?thesis
  proof (rule C.derivable1s_coq_prop_l)
    assume HP: P
    have HQ: Q by (rule PQ[OF HP])
    show "(TT) |-- (\<lceil>Q\<rceil>\<^sub>p)" by (rule C.derivable1s_coq_prop_r[OF HQ])
  qed
qed

lemma derivables_false_coq_prop:
  assumes absurd: "P \<Longrightarrow> False"
  shows "(\<lceil>P\<rceil>\<^sub>p) |-- Q"
proof -
  show ?thesis
  proof (rule C.derivable1s_coq_prop_l)
    assume HP: P
    have bot: False by (rule absurd[OF HP])
    from bot show "(TT) |-- Q" by blast
  qed
qed

end

context
  fixes derivable1 logic_equiv
  assumes ED: "EquivDerivable1 derivable1 logic_equiv"
begin
notation derivable1 (infix "|--" 40)
notation logic_equiv (infix "--||--" 39)


lemma logic_equiv_coq_prop_andp1:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
  assumes B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and H: "R |-- (\<lceil>P\<rceil>\<^sub>p)"
  shows "R --||-- ((\<lceil>P\<rceil>\<^sub>p) && R)"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret A: AndDeduction andp derivable1 by fact
  have forward: "R |-- ((\<lceil>P\<rceil>\<^sub>p) && R)"
    by (rule A.derivable1s_truep_intros[OF H B.derivable1_refl])
  show ?thesis unfolding EquivDerivable1.logic_equiv_derivable1[OF ED]
    by (rule conjI[OF forward A.derivable1_andp_elim2])
qed

lemma logic_equiv_coq_prop_truep:
  fixes coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and truep ("TT")
  assumes C: "CoqPropDeduction truep coq_prop derivable1"
    and T: "TrueDeduction truep derivable1"
    and P: P
  shows "(\<lceil>P\<rceil>\<^sub>p) --||-- TT"
proof -
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  interpret T: TrueDeduction truep derivable1 by fact
  show ?thesis unfolding EquivDerivable1.logic_equiv_derivable1[OF ED]
    by (rule conjI[OF T.derivable1_truep_intros C.derivable1s_coq_prop_r[OF P]])
qed

lemma logic_equiv_coq_prop_andp2:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
  assumes B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
    and P: P
  shows "((\<lceil>P\<rceil>\<^sub>p) && Q) --||-- Q"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret A: AndDeduction andp derivable1 by fact
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  have backward: "Q |-- ((\<lceil>P\<rceil>\<^sub>p) && Q)"
    by (rule A.derivable1s_truep_intros[OF C.derivable1s_coq_prop_r[OF P]
          B.derivable1_refl])
  show ?thesis unfolding EquivDerivable1.logic_equiv_derivable1[OF ED]
    by (rule conjI[OF A.derivable1_andp_elim2 backward])
qed

lemma logic_equiv_andp_coq_prop:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
  assumes B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
    and P: P
  shows "(Q && (\<lceil>P\<rceil>\<^sub>p)) --||-- Q"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret A: AndDeduction andp derivable1 by fact
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  have backward: "Q |-- (Q && (\<lceil>P\<rceil>\<^sub>p))"
    by (rule A.derivable1s_truep_intros[OF B.derivable1_refl
          C.derivable1s_coq_prop_r[OF P]])
  show ?thesis unfolding EquivDerivable1.logic_equiv_derivable1[OF ED]
    by (rule conjI[OF A.derivable1_andp_elim1 backward])
qed

lemma logic_equiv_coq_prop_and:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and truep ("TT")
  assumes B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
  shows "(\<lceil>(P \<and> Q)\<rceil>\<^sub>p) --||-- ((\<lceil>P\<rceil>\<^sub>p) && (\<lceil>Q\<rceil>\<^sub>p))"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret A: AndDeduction andp derivable1 by fact
  interpret Adj: ImpAndAdjointDeduction impp andp derivable1 by fact
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  have forward: "(\<lceil>(P \<and> Q)\<rceil>\<^sub>p) |-- ((\<lceil>P\<rceil>\<^sub>p) && (\<lceil>Q\<rceil>\<^sub>p))"
  proof (rule C.derivable1s_coq_prop_l)
    assume PQ: "P \<and> Q"
    show "TT |-- ((\<lceil>P\<rceil>\<^sub>p) && (\<lceil>Q\<rceil>\<^sub>p))"
      by (rule A.derivable1s_truep_intros;
          rule C.derivable1s_coq_prop_r; use PQ in blast)
  qed
  have cp_imp: "(\<lceil>P\<rceil>\<^sub>p) |-- ((\<lceil>Q\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>(P \<and> Q)\<rceil>\<^sub>p))"
  proof (rule C.derivable1s_coq_prop_l)
    assume HP: P
    show "TT |-- ((\<lceil>Q\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>(P \<and> Q)\<rceil>\<^sub>p))"
    proof -
      have cq_cpq': "(\<lceil>Q\<rceil>\<^sub>p) |-- (\<lceil>(P \<and> Q)\<rceil>\<^sub>p)"
      proof (rule C.derivable1s_coq_prop_l)
        assume HQ: Q
        show "TT |-- (\<lceil>(P \<and> Q)\<rceil>\<^sub>p)"
          by (rule C.derivable1s_coq_prop_r) (use HP HQ in blast)
      qed
      have "(TT && (\<lceil>Q\<rceil>\<^sub>p)) |-- (\<lceil>(P \<and> Q)\<rceil>\<^sub>p)"
        by (rule B.derivable1_trans[OF A.derivable1_andp_elim2 cq_cpq'])
      then show ?thesis using Adj.derivable1s_impp_andp_adjoint by blast
    qed
  qed
  have backward: "((\<lceil>P\<rceil>\<^sub>p) && (\<lceil>Q\<rceil>\<^sub>p)) |-- (\<lceil>(P \<and> Q)\<rceil>\<^sub>p)"
    using cp_imp Adj.derivable1s_impp_andp_adjoint by blast
  show ?thesis unfolding EquivDerivable1.logic_equiv_derivable1[OF ED]
    by (rule conjI[OF forward backward])
qed

lemma logic_equiv_coq_prop_or:
  fixes coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and orp (infixl "||" 60)
    and truep ("TT")
  assumes B: "BasicDeduction derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
    and O: "OrDeduction orp derivable1"
  shows "(\<lceil>(P \<or> Q)\<rceil>\<^sub>p) --||-- ((\<lceil>P\<rceil>\<^sub>p) || (\<lceil>Q\<rceil>\<^sub>p))"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  interpret O: OrDeduction orp derivable1 by fact
  have forward: "(\<lceil>(P \<or> Q)\<rceil>\<^sub>p) |-- ((\<lceil>P\<rceil>\<^sub>p) || (\<lceil>Q\<rceil>\<^sub>p))"
  proof (rule C.derivable1s_coq_prop_l)
    assume "P \<or> Q"
    then show "TT |-- ((\<lceil>P\<rceil>\<^sub>p) || (\<lceil>Q\<rceil>\<^sub>p))"
    proof
      assume HP: P
      have cp: "TT |-- (\<lceil>P\<rceil>\<^sub>p)"
        by (rule C.derivable1s_coq_prop_r[OF HP])
      show ?thesis by (rule B.derivable1_trans[OF cp O.derivable1_orp_intros1])
    next
      assume HQ: Q
      have cq: "TT |-- (\<lceil>Q\<rceil>\<^sub>p)"
        by (rule C.derivable1s_coq_prop_r[OF HQ])
      show ?thesis by (rule B.derivable1_trans[OF cq O.derivable1_orp_intros2])
    qed
  qed
  have left: "(\<lceil>P\<rceil>\<^sub>p) |-- (\<lceil>(P \<or> Q)\<rceil>\<^sub>p)"
    by (rule C.derivable1s_coq_prop_l, rule C.derivable1s_coq_prop_r) blast
  have right: "(\<lceil>Q\<rceil>\<^sub>p) |-- (\<lceil>(P \<or> Q)\<rceil>\<^sub>p)"
    by (rule C.derivable1s_coq_prop_l, rule C.derivable1s_coq_prop_r) blast
  have backward: "((\<lceil>P\<rceil>\<^sub>p) || (\<lceil>Q\<rceil>\<^sub>p)) |-- (\<lceil>(P \<or> Q)\<rceil>\<^sub>p)"
    by (rule O.derivable1_orp_elim[OF left right])
  show ?thesis unfolding EquivDerivable1.logic_equiv_derivable1[OF ED]
    by (rule conjI[OF forward backward])
qed

lemma logic_equiv_coq_prop_imply:
  fixes andp (infixl "&&" 65)
    and coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and truep ("TT")
  assumes B: "BasicDeduction derivable1"
    and A: "AndDeduction andp derivable1"
    and Adj: "ImpAndAdjointDeduction impp andp derivable1"
    and C: "CoqPropDeduction truep coq_prop derivable1"
    and CI: "CoqPropImpDeduction impp coq_prop derivable1"
  shows "(\<lceil>(P \<longrightarrow> Q)\<rceil>\<^sub>p) --||-- ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p))"
proof -
  interpret B: BasicDeduction derivable1 by fact
  interpret A: AndDeduction andp derivable1 by fact
  interpret Adj: ImpAndAdjointDeduction impp andp derivable1 by fact
  interpret C: CoqPropDeduction truep coq_prop derivable1 by fact
  interpret CI: CoqPropImpDeduction impp coq_prop derivable1 by fact
  have forward: "(\<lceil>(P \<longrightarrow> Q)\<rceil>\<^sub>p) |-- ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p))"
  proof (rule C.derivable1s_coq_prop_l)
    assume HPQ: "P \<longrightarrow> Q"
    have cp_cq: "(\<lceil>P\<rceil>\<^sub>p) |-- (\<lceil>Q\<rceil>\<^sub>p)"
    proof (rule C.derivable1s_coq_prop_l)
      assume HP: P
      have HQ: Q using HPQ HP by blast
      show "TT |-- (\<lceil>Q\<rceil>\<^sub>p)"
        by (rule C.derivable1s_coq_prop_r[OF HQ])
    qed
    have and_cq: "(TT && (\<lceil>P\<rceil>\<^sub>p)) |-- (\<lceil>Q\<rceil>\<^sub>p)"
      by (rule B.derivable1_trans[OF A.derivable1_andp_elim2 cp_cq])
    show "TT |-- ((\<lceil>P\<rceil>\<^sub>p) \<longrightarrow>\<^sub>p (\<lceil>Q\<rceil>\<^sub>p))"
      using and_cq Adj.derivable1s_impp_andp_adjoint by blast
  qed
  show ?thesis unfolding EquivDerivable1.logic_equiv_derivable1[OF ED]
    by (rule conjI[OF forward CI.derivable1_coq_prop_impp_derives])
qed

end

end
