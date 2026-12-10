theory DeMorgan
  imports "./PropositionalRewriteClass"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ProofTheory/DeMorgan.v
  Rocq SHA-256: D3F48F94EF633227307E0C52E54E5F7FB2B11EDFDD48FD8219974FA67F1F4F56
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ProofTheory/DeMorgan.lean
  Lean SHA-256: 68B5400B0C299C43182CD184D931A4E367EFAC11F1D2DD549EDDE7B12986432F
\<close>

locale DeMorganAxiomatization =
  OrLanguage orp + NegLanguage negp + Provable provable
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes provable_weak_excluded_middle:
    "\<And>x. (\<turnstile>\<^sub>p ((~~ x) || (~~ (~~ x))))"

context
  fixes impp provable orp negp
  assumes AX: "MinimumAxiomatization impp provable"
    and OA: "OrAxiomatization impp orp provable"
    and DM: "DeMorganAxiomatization orp negp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation negp ("~~ _" [70] 70)
notation orp (infixl "||" 60)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation A: MinimumAxiomatization impp provable by fact
interpretation O: OrAxiomatization impp orp provable by fact
interpretation D: DeMorganAxiomatization orp negp provable by fact

lemma demorgan_negp_andp:
  fixes andp (infixl "&&" 65)
    and iffp (infix "<-->" 50)
  assumes AA: "AndAxiomatization impp andp provable"
    and FA: "FalseAxiomatization impp falsep provable"
    and NA: "IntuitionisticNegAxiomatization impp negp provable"
    and IA: "IffAxiomatization impp iffp provable"
  shows "\<turnstile>\<^sub>p ((~~ (x && y)) <--> ((~~ x) || (~~ y)))"
proof -
  let ?a = "~~ (x && y)"
  let ?nx = "~~ x"
  let ?nnx = "~~ (~~ x)"
  let ?ny = "~~ y"
  let ?z = "?nx || ?ny"

  have a_pair_false: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p ((x && y) \<longrightarrow>\<^sub>p falsep))"
    by (rule provable_negp_derives[OF NA])
  have curry_equiv: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p falsep)) <--> ((x && y) \<longrightarrow>\<^sub>p falsep))"
    by (rule provable_andp_impp[OF AX AA IA])
  have uncurry_to_curry: "\<turnstile>\<^sub>p (((x && y) \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p falsep)))"
    by (rule provables_iffp_elim2[OF AX IA curry_equiv])
  have a_xy_false: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p falsep)))"
    by (rule MinimumAxiomatization.provables_impp_trans[OF AX a_pair_false uncurry_to_curry])
  have switch_xy: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p falsep)) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p falsep)))"
    by (rule MinimumAxiomatization.provable_impp_arg_switch[OF AX])
  have lift_switch: "\<turnstile>\<^sub>p ((?a \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p falsep))) \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p falsep))))"
    by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX switch_xy])
  have a_yx_false: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p falsep)))"
    by (rule A.provables_modus_ponens[OF lift_switch a_xy_false])

  have xfalse_nx: "\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p falsep) \<longrightarrow>\<^sub>p ?nx)"
    by (rule provable_derives_negp[OF AX NA FA])
  have lift_y: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p falsep)) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p ?nx))"
    by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX xfalse_nx])
  have lift_a_y: "\<turnstile>\<^sub>p ((?a \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p falsep))) \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p ?nx)))"
    by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX lift_y])
  have a_y_nx: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p ?nx))"
    by (rule A.provables_modus_ponens[OF lift_a_y a_yx_false])

  have contra: "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p ?nx) \<longrightarrow>\<^sub>p (?nnx \<longrightarrow>\<^sub>p ?ny))"
    by (rule IntuitionisticNegAxiomatization.provable_contrapositivePP[OF NA])
  have lift_contra: "\<turnstile>\<^sub>p ((?a \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p ?nx)) \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p (?nnx \<longrightarrow>\<^sub>p ?ny)))"
    by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX contra])
  have a_nnx_ny: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (?nnx \<longrightarrow>\<^sub>p ?ny))"
    by (rule A.provables_modus_ponens[OF lift_contra a_y_nx])

  have ny_z: "\<turnstile>\<^sub>p (?ny \<longrightarrow>\<^sub>p ?z)"
    by (rule O.provable_orp_intros2)
  have lift_nnx: "\<turnstile>\<^sub>p ((?nnx \<longrightarrow>\<^sub>p ?ny) \<longrightarrow>\<^sub>p (?nnx \<longrightarrow>\<^sub>p ?z))"
    by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX ny_z])
  have lift_a_nnx: "\<turnstile>\<^sub>p ((?a \<longrightarrow>\<^sub>p (?nnx \<longrightarrow>\<^sub>p ?ny)) \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p (?nnx \<longrightarrow>\<^sub>p ?z)))"
    by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX lift_nnx])
  have case_nnx: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (?nnx \<longrightarrow>\<^sub>p ?z))"
    by (rule A.provables_modus_ponens[OF lift_a_nnx a_nnx_ny])

  have nx_z: "\<turnstile>\<^sub>p (?nx \<longrightarrow>\<^sub>p ?z)"
    by (rule O.provable_orp_intros1)
  have case_nx: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p (?nx \<longrightarrow>\<^sub>p ?z))"
    by (rule provables_impp_elim[OF AX nx_z])
  have nx_case: "\<turnstile>\<^sub>p (?nx \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p ?z))"
    by (rule A.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_arg_switch[OF AX] case_nx])
  have nnx_case: "\<turnstile>\<^sub>p (?nnx \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p ?z))"
    by (rule A.provables_modus_ponens[OF MinimumAxiomatization.provable_impp_arg_switch[OF AX] case_nnx])
  have cases: "\<turnstile>\<^sub>p ((?nx || ?nnx) \<longrightarrow>\<^sub>p (?a \<longrightarrow>\<^sub>p ?z))"
    by (rule provables_orp_impp_fold[OF AX OA nx_case nnx_case])
  have forward: "\<turnstile>\<^sub>p (?a \<longrightarrow>\<^sub>p ?z)"
    by (rule A.provables_modus_ponens[OF cases
          D.provable_weak_excluded_middle])
  have backward: "\<turnstile>\<^sub>p (?z \<longrightarrow>\<^sub>p ?a)"
    by (rule provable_demorgan_orp_negp[OF AX AA OA NA])
  show ?thesis by (rule provables_iffp_intros[OF AX IA forward backward])
qed

lemma provables_weak_classic:
  assumes nx: "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p y)"
    and nnx: "\<turnstile>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p y)"
  shows "\<turnstile>\<^sub>p y"
proof -
  have elim: "\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ (~~ x)) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ x) || (~~ (~~ x))) \<longrightarrow>\<^sub>p y)))"
    by (rule O.provable_orp_elim)
  have e1: "\<turnstile>\<^sub>p (((~~ (~~ x)) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ x) || (~~ (~~ x))) \<longrightarrow>\<^sub>p y))"
    by (rule A.provables_modus_ponens[OF elim nx])
  have e2: "\<turnstile>\<^sub>p (((~~ x) || (~~ (~~ x))) \<longrightarrow>\<^sub>p y)"
    by (rule A.provables_modus_ponens[OF e1 nnx])
  show ?thesis by (rule A.provables_modus_ponens[OF e2 D.provable_weak_excluded_middle])
qed

end

end
