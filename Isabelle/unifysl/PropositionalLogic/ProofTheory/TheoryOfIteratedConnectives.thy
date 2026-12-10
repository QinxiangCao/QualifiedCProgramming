theory TheoryOfIteratedConnectives
  imports "./TheoryOfPropositionalConnectives"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ProofTheory/TheoryOfIteratedConnectives.v
  Rocq SHA-256: C3266A1EEBD6A8D36AD78CEF517E4DD139F7F3523674F1A63EE6699CEF1559D8
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ProofTheory/TheoryOfIteratedConnectives.lean
  Lean SHA-256: CB8F02D1F2C0C2A8ABCD6765CC5F8A99E41D345E620E81F970DDC98882DF7A20
\<close>

locale IterAndDefinition_left =
  IterAndLanguage iter_andp + AndLanguage andp + TrueLanguage truep
  for iter_andp :: "'e list \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and truep :: 'e +
  assumes iter_andp_def_l: "\<And>xs. iter_andp xs = foldl andp truep xs"

locale IterAndDefinition_right =
  IterAndLanguage iter_andp + AndLanguage andp + TrueLanguage truep
  for iter_andp :: "'e list \<Rightarrow> 'e" and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and truep :: 'e +
  assumes iter_andp_def_r: "\<And>xs. iter_andp xs = foldr andp xs truep"

locale IterOrDefinition_left =
  IterOrLanguage iter_orp + OrLanguage orp + FalseLanguage falsep
  for iter_orp :: "'e list \<Rightarrow> 'e" and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and falsep :: 'e +
  assumes iter_orp_def_l: "\<And>xs. iter_orp xs = foldl orp falsep xs"

locale IterOrDefinition_right =
  IterOrLanguage iter_orp + OrLanguage orp + FalseLanguage falsep
  for iter_orp :: "'e list \<Rightarrow> 'e" and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and falsep :: 'e +
  assumes iter_orp_def_r: "\<And>xs. iter_orp xs = foldr orp xs falsep"

context
  fixes andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and truep :: "'e"
begin

definition FoldLeftAnd2IterAnd :: "'e expr list \<Rightarrow> 'e expr" where
  "FoldLeftAnd2IterAnd xs = foldl andp truep xs"


definition FoldRightAnd2IterAnd :: "'e expr list \<Rightarrow> 'e expr" where
  "FoldRightAnd2IterAnd xs = foldr andp xs truep"


lemma FoldLeftAnd2IterAnd_Normal:
  "IterAndDefinition_left FoldLeftAnd2IterAnd andp truep"
  by (unfold_locales, simp add: FoldLeftAnd2IterAnd_def)


lemma FoldRightAnd2IterAnd_Normal:
  "IterAndDefinition_right FoldRightAnd2IterAnd andp truep"
  by (unfold_locales, simp add: FoldRightAnd2IterAnd_def)

end

lemma IterAndFromDefToAX_L2L:
  fixes iffp (infix "<-->" 50)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes D: "IterAndDefinition_left iter_andp andp truep"
    and AX: "MinimumAxiomatization impp provable"
    and IA: "IffAxiomatization impp iffp provable"
  shows "IterAndAxiomatization_left andp iffp truep iter_andp provable"
proof
  fix xs
  have eq: "iter_andp xs = foldl andp truep xs"
    by (rule IterAndDefinition_left.iter_andp_def_l[OF D])
  show "\<turnstile>\<^sub>p (iter_andp xs <--> foldl andp truep xs)"
    unfolding eq by (rule provable_iffp_refl[OF AX IA])
qed

lemma IterAndFromDefToAX_R2L:
  fixes iffp (infix "<-->" 50)
    and impp (infixr "\<longrightarrow>\<^sub>p" 55)
    and provable ("\<turnstile>\<^sub>p _" [40] 40)
  assumes D: "IterAndDefinition_right iter_andp andp truep"
    and AX: "MinimumAxiomatization impp provable"
    and AA: "AndAxiomatization impp andp provable"
    and IA: "IffAxiomatization impp iffp provable"
    and TA: "TrueAxiomatization truep provable"
  shows "IterAndAxiomatization_left andp iffp truep iter_andp provable"
proof -
  interpret D: IterAndDefinition_right iter_andp andp truep by fact
  have M: "Monotonicity impp provable andp" by (rule andp_Mono[OF AX AA])
  have A: "Associativity impp provable andp" by (rule andp_Assoc[OF AX AA])
  have LU: "LeftUnit impp provable truep andp" by (rule andp_LU[OF AX AA TA])
  have RU: "RightUnit impp provable truep andp" by (rule andp_RU[OF AX AA TA])
  show ?thesis
  proof
    fix xs
    have rl: "\<turnstile>\<^sub>p (foldr andp xs truep \<longrightarrow>\<^sub>p foldl andp truep xs)"
      by (rule assoc_fold_right_fold_left[OF AX M A LU RU])
    have lr: "\<turnstile>\<^sub>p (foldl andp truep xs \<longrightarrow>\<^sub>p foldr andp xs truep)"
      by (rule assoc_fold_left_fold_right[OF AX M A LU RU])
    have iff: "\<turnstile>\<^sub>p (foldr andp xs truep <--> foldl andp truep xs)"
      by (rule provables_iffp_intros[OF AX IA rl lr])
    show "\<turnstile>\<^sub>p (iter_andp xs <--> foldl andp truep xs)"
      by (simp only: D.iter_andp_def_r, rule iff)
  qed
qed

method_setup AddConnective_iter_andp = \<open>
  Scan.succeed (fn ctxt => SIMPLE_METHOD'
    (FIRST' [resolve_tac ctxt [@{thm IterAndFromDefToAX_L2L}],
      resolve_tac ctxt [@{thm IterAndFromDefToAX_R2L}]]))
\<close> "construct iterated conjunction from its left- or right-fold definition"

end
