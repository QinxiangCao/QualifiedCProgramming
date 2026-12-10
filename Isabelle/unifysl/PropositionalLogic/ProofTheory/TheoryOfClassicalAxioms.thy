theory TheoryOfClassicalAxioms
  imports
    "./GodelDummett"
    "./PropositionalRewriteClass"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ProofTheory/TheoryOfClassicalAxioms.v
  Rocq SHA-256: F9386308077C370DA84A16D2D53401405084F0E46EDB8EFE9209F1A85AEAC1D5
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ProofTheory/TheoryOfClassicalAxioms.lean
  Lean SHA-256: 4100232E56CF6AA68F71453F185145F860CB1C683244B836294FB828A398E1B4

  Rocq fields beginning with two underscores use the public class name as
  their Isabelle locale qualifier and drop only that illegal lexical prefix.
\<close>

locale PeirceLaw =
  MinimumLanguage impp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool" +
  assumes provable_peirce_law:
    "\<And>x y. (\<turnstile>\<^sub>p (((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x))"

locale ByContradiction =
  MinimumLanguage impp + NegLanguage negp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes by_contradiction:
    "\<And>x y. (\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p (~~ y)) \<longrightarrow>\<^sub>p x)))"

locale DoubleNegElimination =
  MinimumLanguage impp + NegLanguage negp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes double_negp_elim: "\<And>x. (\<turnstile>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p x))"

locale ClassicAnalysis =
  MinimumLanguage impp + NegLanguage negp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes classic_analysis:
    "\<And>x y. (\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p y)))"

locale ExcludedMiddle =
  OrLanguage orp + NegLanguage negp + Provable provable
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and negp :: "'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool" +
  assumes excluded_middle: "\<And>x. (\<turnstile>\<^sub>p (x || (~~ x)))"

locale ImplyToOr =
  MinimumLanguage impp + OrLanguage orp + NegLanguage negp + Provable provable
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e" and provable :: "'e \<Rightarrow> bool" +
  assumes provable_derives_negp_orp:
    "\<And>x y. (\<turnstile>\<^sub>p ((x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p ((~~ x) || y)))"

lemmas "__provable_peirce_law" = PeirceLaw.provable_peirce_law
lemmas "__by_contradiction" = ByContradiction.by_contradiction
lemmas "__double_negp_elim" = DoubleNegElimination.double_negp_elim
lemmas "__classic_analysis" = ClassicAnalysis.classic_analysis
lemmas "__excluded_middle" = ExcludedMiddle.excluded_middle
lemmas "__provable_derives_negp_orp" = ImplyToOr.provable_derives_negp_orp

context
  fixes impp provable
  assumes AX: "MinimumAxiomatization impp provable"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)

interpretation AX: MinimumAxiomatization impp provable by fact

context
  fixes orp
  assumes OA: "OrAxiomatization impp orp provable"
begin
notation orp (infixl "||" 60)


lemma ExcludedMiddle2ClassicAnalysis:
  fixes negp ("~~ _" [70] 70)
  assumes EM: "ExcludedMiddle orp negp provable"
  shows "ClassicAnalysis impp negp provable"
proof -
  interpret OA: OrAxiomatization impp orp provable by fact
  interpret EM: ExcludedMiddle orp negp provable by fact
  show ?thesis
  proof
    fix x y
    let ?A = "x \<longrightarrow>\<^sub>p y"
    let ?B = "(~~ x) \<longrightarrow>\<^sub>p y"
    let ?C = "(x || (~~ x)) \<longrightarrow>\<^sub>p y"
    have close: "\<turnstile>\<^sub>p (?C \<longrightarrow>\<^sub>p y)"
      by (rule AX.provables_modus_ponens[OF MinimumAxiomatization.aux_minimun_theorem02[OF AX]
            EM.excluded_middle])
    have under_B: "\<turnstile>\<^sub>p ((?B \<longrightarrow>\<^sub>p ?C) \<longrightarrow>\<^sub>p (?B \<longrightarrow>\<^sub>p y))"
      by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX close])
    have under_A: "\<turnstile>\<^sub>p ((?A \<longrightarrow>\<^sub>p (?B \<longrightarrow>\<^sub>p ?C)) \<longrightarrow>\<^sub>p (?A \<longrightarrow>\<^sub>p (?B \<longrightarrow>\<^sub>p y)))"
      by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX under_B])
    show "\<turnstile>\<^sub>p (?A \<longrightarrow>\<^sub>p (?B \<longrightarrow>\<^sub>p y))"
      by (rule AX.provables_modus_ponens[OF under_A OA.provable_orp_elim])
  qed
qed

context
  fixes negp
  assumes CA: "ClassicAnalysis impp negp provable"
begin
notation negp ("~~ _" [70] 70)


lemma ClassicAnalysis2ExcludedMiddle:
  shows "ExcludedMiddle orp negp provable"
proof -
  interpret OA: OrAxiomatization impp orp provable by fact
  interpret CA: ClassicAnalysis impp negp provable by fact
  show ?thesis
  proof
    fix x
    let ?o = "x || (~~ x)"
    have step: "\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p ?o) \<longrightarrow>\<^sub>p ?o)"
      by (rule AX.provables_modus_ponens[OF CA.classic_analysis
            OA.provable_orp_intros1])
    show "\<turnstile>\<^sub>p ?o"
      by (rule AX.provables_modus_ponens[OF step OA.provable_orp_intros2])
  qed
qed

lemma ClassicAnalysis2ImplyToOr:
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
  shows "ImplyToOr impp orp negp provable"
proof -
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D"
    by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have B: "BasicSequentCalculus ?D"
    by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have M: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  have OSC: "OrSequentCalculus orp ?D"
    by (rule Axiomatization2SequentCalculus_orpSC[OF PD B M OA])
  interpret PD: ProvableFromDerivable provable ?D by fact
  interpret B: BasicSequentCalculus ?D by fact
  interpret M: MinimumSequentCalculus impp ?D by fact
  interpret O: OrSequentCalculus orp ?D by fact
  have EM: "ExcludedMiddle orp negp provable"
    by (rule ClassicAnalysis2ExcludedMiddle)
  interpret EM: ExcludedMiddle orp negp provable by fact
  show ?thesis
  proof
    fix x y
    let ?A = "x \<longrightarrow>\<^sub>p y"
    let ?R = "(~~ x) || y"
    let ?C = "{?A}"
    have dA: "?D ?C ?A" by (rule B.derivable_assum) simp
    have dEM: "?D ?C (x || (~~ x))"
      by (rule derivables_weaken0[OF B PD EM.excluded_middle])
    have left: "?D (insert x ?C) ?R"
    proof -
      have dx: "?D (insert x ?C) x" by (rule B.derivable_assum) simp
      have dAi: "?D (insert x ?C) ?A"
        by (rule B.deduction_weaken[OF _ dA]) auto
      have dy: "?D (insert x ?C) y" by (rule M.derivables_modus_ponens[OF dx dAi])
      show ?thesis by (rule O.derivables_orp_intros2[OF dy])
    qed
    have right: "?D (insert (~~ x) ?C) ?R"
      by (rule O.derivables_orp_intros1, rule B.derivable_assum) simp
    have cases: "?D (insert (x || (~~ x)) ?C) ?R"
      by (rule O.derivables_orp_elim[OF left right])
    have body: "?D ?C ?R" by (rule B.deduction_subst1[OF dEM cases])
    have result: "?D {} (?A \<longrightarrow>\<^sub>p ?R)" by (rule M.derivables_impp_intros[OF body])
    show "\<turnstile>\<^sub>p (?A \<longrightarrow>\<^sub>p ?R)" using result PD.provable_derivable[unfolded empty_context_def] by blast
  qed
qed

end

lemma ImplyToOr2ExcludedMiddle:
  fixes negp ("~~ _" [70] 70)
  assumes ITO: "ImplyToOr impp orp negp provable"
  shows "ExcludedMiddle orp negp provable"
proof -
  interpret OA: OrAxiomatization impp orp provable by fact
  interpret ITO: ImplyToOr impp orp negp provable by fact
  show ?thesis
  proof
    fix x
    have nx_x: "\<turnstile>\<^sub>p ((~~ x) || x)"
      by (rule AX.provables_modus_ponens[OF ITO.provable_derives_negp_orp
            MinimumAxiomatization.provable_impp_refl[OF AX]])
    have swap: "\<turnstile>\<^sub>p (((~~ x) || x) \<longrightarrow>\<^sub>p (x || (~~ x)))"
      by (rule provables_orp_impp_fold[OF AX OA
            OA.provable_orp_intros2 OA.provable_orp_intros1])
    show "\<turnstile>\<^sub>p (x || (~~ x))"
      by (rule AX.provables_modus_ponens[OF swap nx_x])
  qed
qed

end

lemma Peirce2ByContradiction:
  fixes negp ("~~ _" [70] 70)
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
    and PL: "PeirceLaw impp provable"
  shows "ByContradiction impp negp provable"
proof -
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D"
    by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have B: "BasicSequentCalculus ?D"
    by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have M: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  interpret PD: ProvableFromDerivable provable ?D by fact
  interpret B: BasicSequentCalculus ?D by fact
  interpret M: MinimumSequentCalculus impp ?D by fact
  interpret NA: IntuitionisticNegAxiomatization impp negp provable by fact
  interpret PL: PeirceLaw impp provable by fact
  show ?thesis
  proof
    fix x y
    let ?A = "(~~ x) \<longrightarrow>\<^sub>p y"
    let ?Bf = "(~~ x) \<longrightarrow>\<^sub>p (~~ y)"
    let ?q = "~~ (x \<longrightarrow>\<^sub>p x)"
    let ?C = "x \<longrightarrow>\<^sub>p ?q"
    let ?G = "insert ?Bf (insert ?A {})"
    let ?GC = "insert ?C ?G"
    have dC: "?D ?GC ?C" by (rule B.derivable_assum) simp
    have c_to_nx: "?D ?GC (?C \<longrightarrow>\<^sub>p (~~ x))"
      by (rule derivables_weaken0[OF B PD
            aux_negp_rule[OF AX NA MinimumAxiomatization.provable_impp_refl[OF AX]]])
    have dnx: "?D ?GC (~~ x)"
      by (rule M.derivables_modus_ponens[OF dC c_to_nx])
    have dA: "?D ?GC ?A" by (rule B.derivable_assum) simp
    have dBf: "?D ?GC ?Bf" by (rule B.derivable_assum) simp
    have dy: "?D ?GC y" by (rule M.derivables_modus_ponens[OF dnx dA])
    have dny: "?D ?GC (~~ y)" by (rule M.derivables_modus_ponens[OF dnx dBf])
    have contra: "?D ?GC ((~~ y) \<longrightarrow>\<^sub>p (y \<longrightarrow>\<^sub>p x))"
      by (rule derivables_weaken0[OF B PD NA.provable_contradiction_elim1])
    have y_to_x: "?D ?GC (y \<longrightarrow>\<^sub>p x)"
      by (rule M.derivables_modus_ponens[OF dny contra])
    have dx: "?D ?GC x" by (rule M.derivables_modus_ponens[OF dy y_to_x])
    have premise: "?D ?G (?C \<longrightarrow>\<^sub>p x)" by (rule M.derivables_impp_intros[OF dx])
    have peirce': "?D ?G (((x \<longrightarrow>\<^sub>p ?q) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)"
      by (rule derivables_weaken0[OF B PD PL.provable_peirce_law])
    have under: "?D ?G x" by (rule M.derivables_modus_ponens[OF premise peirce'])
    have intro_B: "?D (insert ?A {}) (?Bf \<longrightarrow>\<^sub>p x)"
      by (rule M.derivables_impp_intros[OF under])
    have result: "?D {} (?A \<longrightarrow>\<^sub>p (?Bf \<longrightarrow>\<^sub>p x))"
      by (rule M.derivables_impp_intros[OF intro_B])
    show "\<turnstile>\<^sub>p (?A \<longrightarrow>\<^sub>p (?Bf \<longrightarrow>\<^sub>p x))"
      using result PD.provable_derivable[unfolded empty_context_def] by blast
  qed
qed

lemma ByContradiction2DoubleNegElimination:
  fixes negp ("~~ _" [70] 70)
  assumes BC: "ByContradiction impp negp provable"
  shows "DoubleNegElimination impp negp provable"
proof -
  interpret BC: ByContradiction impp negp provable by fact
  show ?thesis
  proof
    fix x
    have step: "\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p (~~ (~~ x))) \<longrightarrow>\<^sub>p x)"
      by (rule AX.provables_modus_ponens[OF BC.by_contradiction
            MinimumAxiomatization.provable_impp_refl[OF AX]])
    have intro: "\<turnstile>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (~~ (~~ x))))"
      by (rule AX.provable_axiom1)
    show "\<turnstile>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p x)"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX intro step])
  qed
qed

context
  fixes negp
  assumes NA: "IntuitionisticNegAxiomatization impp negp provable"
begin
notation negp ("~~ _" [70] 70)


lemma DoubleNegElimination2ClassicAnalysis:
  assumes DNE: "DoubleNegElimination impp negp provable"
  shows "ClassicAnalysis impp negp provable"
proof -
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D"
    by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have BSC: "BasicSequentCalculus ?D"
    by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have MSC: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  interpret PD: ProvableFromDerivable provable ?D by fact
  interpret BSC: BasicSequentCalculus ?D by fact
  interpret MSC: MinimumSequentCalculus impp ?D by fact
  interpret NA: IntuitionisticNegAxiomatization impp negp provable by fact
  interpret DNE: DoubleNegElimination impp negp provable by fact
  show ?thesis
  proof
    fix x y
    let ?A = "x \<longrightarrow>\<^sub>p y"
    let ?Bf = "(~~ x) \<longrightarrow>\<^sub>p y"
    let ?G = "insert ?Bf (insert ?A {})"
    let ?N = "~~ y"
    let ?C = "insert ?N ?G"
    have dA: "?D ?C ?A" by (rule BSC.derivable_assum) simp
    have dBf: "?D ?C ?Bf" by (rule BSC.derivable_assum) simp
    have dN: "?D ?C ?N" by (rule BSC.derivable_assum) simp
    have cp1: "?D ?C (?A \<longrightarrow>\<^sub>p (?N \<longrightarrow>\<^sub>p (~~ x)))"
      by (rule derivables_weaken0[OF BSC PD NA.provable_contrapositivePP])
    have n_to_nx: "?D ?C (?N \<longrightarrow>\<^sub>p (~~ x))"
      by (rule MSC.derivables_modus_ponens[OF dA cp1])
    have dnx: "?D ?C (~~ x)"
      by (rule MSC.derivables_modus_ponens[OF dN n_to_nx])
    have cp2: "?D ?C (?Bf \<longrightarrow>\<^sub>p (?N \<longrightarrow>\<^sub>p (~~ (~~ x))))"
      by (rule derivables_weaken0[OF BSC PD NA.provable_contrapositivePP])
    have n_to_dnx: "?D ?C (?N \<longrightarrow>\<^sub>p (~~ (~~ x)))"
      by (rule MSC.derivables_modus_ponens[OF dBf cp2])
    have ddnx: "?D ?C (~~ (~~ x))"
      by (rule MSC.derivables_modus_ponens[OF dN n_to_dnx])
    have contra: "?D ?C ((~~ x) \<longrightarrow>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p (~~ (x \<longrightarrow>\<^sub>p x))))"
      by (rule derivables_weaken0[OF BSC PD provable_contradiction_elim2[OF AX NA]])
    have step: "?D ?C ((~~ (~~ x)) \<longrightarrow>\<^sub>p (~~ (x \<longrightarrow>\<^sub>p x)))"
      by (rule MSC.derivables_modus_ponens[OF dnx contra])
    have not_refl: "?D ?C (~~ (x \<longrightarrow>\<^sub>p x))"
      by (rule MSC.derivables_modus_ponens[OF ddnx step])
    have N_to_not_refl: "?D ?G (?N \<longrightarrow>\<^sub>p (~~ (x \<longrightarrow>\<^sub>p x)))"
      by (rule MSC.derivables_impp_intros[OF not_refl])
    have aux: "?D ?G ((?N \<longrightarrow>\<^sub>p (~~ (x \<longrightarrow>\<^sub>p x))) \<longrightarrow>\<^sub>p (~~ ?N))"
      by (rule derivables_weaken0[OF BSC PD
            aux_negp_rule[OF AX NA MinimumAxiomatization.provable_impp_refl[OF AX]]])
    have ddny: "?D ?G (~~ ?N)"
      by (rule MSC.derivables_modus_ponens[OF N_to_not_refl aux])
    have dne_y: "?D ?G ((~~ ?N) \<longrightarrow>\<^sub>p y)"
      by (rule derivables_weaken0[OF BSC PD DNE.double_negp_elim])
    have dy: "?D ?G y" by (rule MSC.derivables_modus_ponens[OF ddny dne_y])
    have intro_B: "?D (insert ?A {}) (?Bf \<longrightarrow>\<^sub>p y)"
      by (rule MSC.derivables_impp_intros[OF dy])
    have result: "?D {} (?A \<longrightarrow>\<^sub>p (?Bf \<longrightarrow>\<^sub>p y))"
      by (rule MSC.derivables_impp_intros[OF intro_B])
    show "\<turnstile>\<^sub>p (?A \<longrightarrow>\<^sub>p (?Bf \<longrightarrow>\<^sub>p y))"
      using result PD.provable_derivable[unfolded empty_context_def] by blast
  qed
qed

context
  assumes CA: "ClassicAnalysis impp negp provable"
begin

lemma ClassicAnalysis2DoubleNegElimination:
  shows "DoubleNegElimination impp negp provable"
proof -
  interpret NA: IntuitionisticNegAxiomatization impp negp provable by fact
  interpret CA: ClassicAnalysis impp negp provable by fact
  show ?thesis
  proof
    fix x
    have step: "\<turnstile>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)"
      by (rule AX.provables_modus_ponens[OF CA.classic_analysis
            MinimumAxiomatization.provable_impp_refl[OF AX]])
    have intro: "\<turnstile>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p x))"
      by (rule NA.provable_contradiction_elim1)
    show "\<turnstile>\<^sub>p ((~~ (~~ x)) \<longrightarrow>\<^sub>p x)"
      by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX intro step])
  qed
qed

lemma ClassicAnalysis2PeirceLaw:
  shows "PeirceLaw impp provable"
proof -
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D"
    by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have BSC: "BasicSequentCalculus ?D"
    by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have MSC: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  interpret PD: ProvableFromDerivable provable ?D by fact
  interpret BSC: BasicSequentCalculus ?D by fact
  interpret MSC: MinimumSequentCalculus impp ?D by fact
  interpret NA: IntuitionisticNegAxiomatization impp negp provable by fact
  interpret CA: ClassicAnalysis impp negp provable by fact
  show ?thesis
  proof
    fix x y
    let ?A = "(x \<longrightarrow>\<^sub>p y) \<longrightarrow>\<^sub>p x"
    let ?G = "{?A}"
    let ?C = "insert (~~ x) ?G"
    let ?DX = "insert x ?C"
    have dnx: "?D ?DX (~~ x)" by (rule BSC.derivable_assum) simp
    have dx: "?D ?DX x" by (rule BSC.derivable_assum) simp
    have contra: "?D ?DX ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (rule derivables_weaken0[OF BSC PD NA.provable_contradiction_elim1])
    have x_to_y: "?D ?DX (x \<longrightarrow>\<^sub>p y)"
      by (rule MSC.derivables_modus_ponens[OF dnx contra])
    have dy: "?D ?DX y" by (rule MSC.derivables_modus_ponens[OF dx x_to_y])
    have imp_xy: "?D ?C (x \<longrightarrow>\<^sub>p y)" by (rule MSC.derivables_impp_intros[OF dy])
    have dA: "?D ?C ?A" by (rule BSC.derivable_assum) simp
    have x_under_nx: "?D ?C x" by (rule MSC.derivables_modus_ponens[OF imp_xy dA])
    have nx_to_x: "?D ?G ((~~ x) \<longrightarrow>\<^sub>p x)"
      by (rule MSC.derivables_impp_intros[OF x_under_nx])
    have classic: "?D ?G ((x \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p (((~~ x) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x))"
      by (rule derivables_weaken0[OF BSC PD CA.classic_analysis])
    have refl: "?D ?G (x \<longrightarrow>\<^sub>p x)"
      by (rule derivables_weaken0[OF BSC PD MinimumAxiomatization.provable_impp_refl[OF AX]])
    have step: "?D ?G (((~~ x) \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p x)"
      by (rule MSC.derivables_modus_ponens[OF refl classic])
    have result_x: "?D ?G x" by (rule MSC.derivables_modus_ponens[OF nx_to_x step])
    have result: "?D {} (?A \<longrightarrow>\<^sub>p x)" by (rule MSC.derivables_impp_intros[OF result_x])
    show "\<turnstile>\<^sub>p (?A \<longrightarrow>\<^sub>p x)" using result PD.provable_derivable[unfolded empty_context_def] by blast
  qed
qed

end

end

lemma ByContradiction2IntuitionisticNegAxiomatization:
  fixes negp ("~~ _" [70] 70)
  assumes BC: "ByContradiction impp negp provable"
  shows "IntuitionisticNegAxiomatization impp negp provable"
proof -
  have DNE: "DoubleNegElimination impp negp provable"
    by (rule ByContradiction2DoubleNegElimination[OF BC])
  let ?D = "MinimumProvable_Operations.Provable2Derivable impp provable"
  have DP: "DerivableFromProvable impp provable ?D"
    by (rule MinimumProvable_Operations.Provable2Derivable_Normal)
  have PD: "ProvableFromDerivable provable ?D"
    by (rule Axiomatization2SequentCalculus_GammaPD[OF DP])
  have BSC: "BasicSequentCalculus ?D"
    by (rule Axiomatization2SequentCalculus_bSC[OF DP AX])
  have MSC: "MinimumSequentCalculus impp ?D"
    by (rule Axiomatization2SequentCalculus_minSC[OF DP AX])
  interpret PD: ProvableFromDerivable provable ?D by fact
  interpret BSC: BasicSequentCalculus ?D by fact
  interpret MSC: MinimumSequentCalculus impp ?D by fact
  interpret BC: ByContradiction impp negp provable by fact
  interpret DNE: DoubleNegElimination impp negp provable by fact
  show ?thesis
  proof
    fix x y
    let ?A = "y \<longrightarrow>\<^sub>p x"
    let ?Bf = "~~ x"
    let ?G = "insert ?Bf (insert ?A {})"
    let ?NNY = "~~ (~~ y)"
    have h1: "?D ?G (?NNY \<longrightarrow>\<^sub>p x)"
    proof -
      let ?C = "insert ?NNY ?G"
      have dnny: "?D ?C ?NNY" by (rule BSC.derivable_assum) simp
      have dne_y: "?D ?C (?NNY \<longrightarrow>\<^sub>p y)"
        by (rule derivables_weaken0[OF BSC PD DNE.double_negp_elim])
      have dy: "?D ?C y" by (rule MSC.derivables_modus_ponens[OF dnny dne_y])
      have dA: "?D ?C ?A" by (rule BSC.derivable_assum) simp
      have dx: "?D ?C x" by (rule MSC.derivables_modus_ponens[OF dy dA])
      show ?thesis by (rule MSC.derivables_impp_intros[OF dx])
    qed
    have h2: "?D ?G (?NNY \<longrightarrow>\<^sub>p ?Bf)"
    proof -
      have dB: "?D (insert ?NNY ?G) ?Bf" by (rule BSC.derivable_assum) simp
      show ?thesis by (rule MSC.derivables_impp_intros[OF dB])
    qed
    have hbc: "?D ?G ((?NNY \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((?NNY \<longrightarrow>\<^sub>p ?Bf) \<longrightarrow>\<^sub>p (~~ y)))"
      by (rule derivables_weaken0[OF BSC PD BC.by_contradiction])
    have step: "?D ?G ((?NNY \<longrightarrow>\<^sub>p ?Bf) \<longrightarrow>\<^sub>p (~~ y))"
      by (rule MSC.derivables_modus_ponens[OF h1 hbc])
    have dny: "?D ?G (~~ y)" by (rule MSC.derivables_modus_ponens[OF h2 step])
    have iB: "?D (insert ?A {}) (?Bf \<longrightarrow>\<^sub>p (~~ y))"
      by (rule MSC.derivables_impp_intros[OF dny])
    have result: "?D {} (?A \<longrightarrow>\<^sub>p (?Bf \<longrightarrow>\<^sub>p (~~ y)))"
      by (rule MSC.derivables_impp_intros[OF iB])
    show "\<turnstile>\<^sub>p ((y \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (~~ y)))"
      using result PD.provable_derivable[unfolded empty_context_def] by blast
  next
    fix x y
    let ?A = "~~ x"
    let ?G = "{?A}"
    let ?C = "insert x ?G"
    let ?NY = "~~ y"
    have nx_to_x: "?D ?C (?NY \<longrightarrow>\<^sub>p x)"
    proof -
      have dx: "?D (insert ?NY ?C) x" by (rule BSC.derivable_assum) simp
      show ?thesis by (rule MSC.derivables_impp_intros[OF dx])
    qed
    have nx_to_A: "?D ?C (?NY \<longrightarrow>\<^sub>p ?A)"
    proof -
      have dA: "?D (insert ?NY ?C) ?A" by (rule BSC.derivable_assum) simp
      show ?thesis by (rule MSC.derivables_impp_intros[OF dA])
    qed
    have hbc: "?D ?C ((?NY \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((?NY \<longrightarrow>\<^sub>p ?A) \<longrightarrow>\<^sub>p y))"
      by (rule derivables_weaken0[OF BSC PD BC.by_contradiction])
    have step: "?D ?C ((?NY \<longrightarrow>\<^sub>p ?A) \<longrightarrow>\<^sub>p y)"
      by (rule MSC.derivables_modus_ponens[OF nx_to_x hbc])
    have dy: "?D ?C y" by (rule MSC.derivables_modus_ponens[OF nx_to_A step])
    have x_to_y: "?D ?G (x \<longrightarrow>\<^sub>p y)" by (rule MSC.derivables_impp_intros[OF dy])
    have result: "?D {} (?A \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      by (rule MSC.derivables_impp_intros[OF x_to_y])
    show "\<turnstile>\<^sub>p ((~~ x) \<longrightarrow>\<^sub>p (x \<longrightarrow>\<^sub>p y))"
      using result PD.provable_derivable[unfolded empty_context_def] by blast
  next
    fix x
    let ?P = "~~ (~~ x)"
    let ?NP = "~~ ?P"
    let ?G = "{x}"
    have h1: "?D ?G (?NP \<longrightarrow>\<^sub>p x)"
    proof -
      have dx: "?D (insert ?NP ?G) x" by (rule BSC.derivable_assum) simp
      show ?thesis by (rule MSC.derivables_impp_intros[OF dx])
    qed
    have h2: "?D ?G (?NP \<longrightarrow>\<^sub>p (~~ x))"
      by (rule derivables_weaken0[OF BSC PD DNE.double_negp_elim])
    have hbc: "?D ?G ((?NP \<longrightarrow>\<^sub>p x) \<longrightarrow>\<^sub>p ((?NP \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p ?P))"
      by (rule derivables_weaken0[OF BSC PD BC.by_contradiction])
    have step: "?D ?G ((?NP \<longrightarrow>\<^sub>p (~~ x)) \<longrightarrow>\<^sub>p ?P)"
      by (rule MSC.derivables_modus_ponens[OF h1 hbc])
    have dp: "?D ?G ?P" by (rule MSC.derivables_modus_ponens[OF h2 step])
    have result: "?D {} (x \<longrightarrow>\<^sub>p ?P)" by (rule MSC.derivables_impp_intros[OF dp])
    show "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p (~~ (~~ x)))"
      using result PD.provable_derivable[unfolded empty_context_def] by blast
  qed
qed

end

end
