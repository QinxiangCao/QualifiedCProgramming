theory GodelDummett
  imports
    "./DeMorgan"
    "./PropositionalRewriteClass"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ProofTheory/GodelDummett.v
  Rocq SHA-256: 897E72DE70D86292AB16A99EC08427A9952EE31F8E7AD51FF369247999310A0E
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ProofTheory/GodelDummett.lean
  Lean SHA-256: 50B9EA530117E338F5D46BCFB743894D248FFA543F74FADCD14FF0A64A536319
\<close>

locale GodelDummettAxiomatization =
  MinimumLanguage impp + OrLanguage orp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes impp_choice: "\<And>x y. (\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) || (y \<longrightarrow>\<^sub>p x)))"

lemma GodelDummett2DeMorgan:
  fixes falsep ("FF")
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and negp ("~~ _" [70] 70)
    and orp (infixl "||" 60)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes AX: "MinimumAxiomatization impp provable"
    and OA: "OrAxiomatization impp orp provable"
    and FA: "FalseAxiomatization impp falsep provable"
    and NA: "IntuitionisticNegAxiomatization impp negp provable"
    and GD: "GodelDummettAxiomatization impp orp provable"
  shows "DeMorganAxiomatization orp negp provable"
proof
  fix x
  interpret A: MinimumAxiomatization impp provable by fact
  let ?nx = "~~ x"
  let ?nnx = "~~ ?nx"
  let ?left = "x \<longrightarrow>\<^sub>p ?nx"
  let ?right = "?nx \<longrightarrow>\<^sub>p x"
  let ?z = "?nx || ?nnx"

  have contradiction: "\<turnstile>\<^sub>p (?nx \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p FF))"
    by (rule IntuitionisticNegAxiomatization.provable_contradiction_elim1[OF NA])
  have contradiction_swapped: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (?nx \<longrightarrow>\<^sub>p FF))"
    by (rule A.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_arg_switch[OF AX] contradiction])

  have mp_left: "\<turnstile>\<^sub>p (?left \<longrightarrow>\<^sub>p ((x \<longrightarrow>\<^sub>p (?nx \<longrightarrow>\<^sub>p FF)) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p FF)))"
  proof -
    note raw = MinimumAxiomatization.provable_multi_imp_modus_ponens[
      where xs="[x]" and y="?nx" and z=falsep, OF AX]
    from raw show ?thesis by (simp add: MinimumLanguage.multi_imp_def)
  qed
  have mp_left_swapped: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (?nx \<longrightarrow>\<^sub>p FF)) \<longrightarrow>\<^sub>p (?left \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p FF)))"
    by (rule A.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_arg_switch[OF AX] mp_left])
  have left_false: "\<turnstile>\<^sub>p (?left \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p FF))"
    by (rule A.provables_modus_ponens[OF mp_left_swapped contradiction_swapped])
  have left_neg: "\<turnstile>\<^sub>p (?left \<longrightarrow>\<^sub>p ?nx)"
    by (rule MinimumAxiomatization.provables_impp_trans[OF AX left_false provable_derives_negp[OF AX NA FA]])

  have mp_right: "\<turnstile>\<^sub>p (?right \<longrightarrow>\<^sub>p ((?nx \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p FF)) \<longrightarrow>\<^sub>p (?nx \<longrightarrow>\<^sub>p FF)))"
  proof -
    note raw = MinimumAxiomatization.provable_multi_imp_modus_ponens[
      where xs="[?nx]" and y=x and z=falsep, OF AX]
    from raw show ?thesis by (simp add: MinimumLanguage.multi_imp_def)
  qed
  have mp_right_swapped: "\<turnstile>\<^sub>p ((?nx \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p FF)) \<longrightarrow>\<^sub>p (?right \<longrightarrow>\<^sub>p (?nx \<longrightarrow>\<^sub>p FF)))"
    by (rule A.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_arg_switch[OF AX] mp_right])
  have right_false: "\<turnstile>\<^sub>p (?right \<longrightarrow>\<^sub>p (?nx \<longrightarrow>\<^sub>p FF))"
    by (rule A.provables_modus_ponens[OF mp_right_swapped contradiction])
  have right_neg: "\<turnstile>\<^sub>p (?right \<longrightarrow>\<^sub>p ?nnx)"
    by (rule MinimumAxiomatization.provables_impp_trans[OF AX right_false
          provable_derives_negp[where x="?nx", OF AX NA FA]])

  have left_z: "\<turnstile>\<^sub>p (?left \<longrightarrow>\<^sub>p ?z)"
    by (rule MinimumAxiomatization.provables_impp_trans[OF AX left_neg
          OrAxiomatization.provable_orp_intros1[OF OA]])
  have right_z: "\<turnstile>\<^sub>p (?right \<longrightarrow>\<^sub>p ?z)"
    by (rule MinimumAxiomatization.provables_impp_trans[OF AX right_neg
          OrAxiomatization.provable_orp_intros2[OF OA]])
  have cases: "\<turnstile>\<^sub>p ((?left || ?right) \<longrightarrow>\<^sub>p ?z)"
    by (rule provables_orp_impp_fold[OF AX OA left_z right_z])
  show "\<turnstile>\<^sub>p ?z"
    by (rule A.provables_modus_ponens[OF cases
          GodelDummettAxiomatization.impp_choice[OF GD]])
qed

end
