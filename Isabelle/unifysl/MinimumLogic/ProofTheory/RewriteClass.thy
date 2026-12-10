theory RewriteClass
  imports "./Minimum"
begin

unbundle proper_relation_syntax


text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/ProofTheory/RewriteClass.v
  Rocq SHA-256: 3A5329E61F8391C4CE43A74DF8C4A9386D8D54621329226F51767EBCF3FAFB36
  Lean: Lean/unifysl/Unifysl/MinimumLogic/ProofTheory/RewriteClass.lean
  Lean SHA-256: DA33A19509875F56E6DAC8F69ED649368BF92EDE9D742C6E63BE2CF63238BE90

  Rocq Proper instances are propositions and proved rules here.  They are not
  installed as global Isabelle simp rules.
\<close>

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and provable :: "'e \<Rightarrow> bool"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
notation provable ("\<turnstile>\<^sub>p _" [40] 40)


lemma provable_impp_rewrite:
  "RewriteRelation (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)))"
  unfolding RewriteRelation_def by simp

context
  assumes AX: "MinimumAxiomatization impp provable"
begin
interpretation A: MinimumAxiomatization impp provable by fact

lemma provable_impp_refl_instance:
  shows "Reflexive (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)))"
  unfolding Reflexive_def by (blast intro: MinimumAxiomatization.provable_impp_refl[OF AX])

lemma provable_proper_impp:
  "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r (\<longrightarrow>)) provable"
proof -
  have pointwise: "\<turnstile>\<^sub>p y"
    if xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
    and px: "\<turnstile>\<^sub>p x"
    for x y
  by (rule MinimumAxiomatization.provables_modus_ponens[OF AX xy px])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


lemma provables_impp_proper_impp:
  "Proper ((\<lambda>x y. (\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x))) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r (\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))))) impp"
proof -
  have pointwise: "\<turnstile>\<^sub>p ((x1 \<longrightarrow>\<^sub>p y1) \<longrightarrow>\<^sub>p (x2 \<longrightarrow>\<^sub>p y2))"
    if xx: "\<turnstile>\<^sub>p (x2 \<longrightarrow>\<^sub>p x1)"
    and yy: "\<turnstile>\<^sub>p (y1 \<longrightarrow>\<^sub>p y2)"
    for x2 x1 y1 y2
  proof -
    have cov: "\<turnstile>\<^sub>p ((x1 \<longrightarrow>\<^sub>p y1) \<longrightarrow>\<^sub>p (x1 \<longrightarrow>\<^sub>p y2))"
      by (rule MinimumAxiomatization.aux_minimun_rule01[OF AX yy])
    have contra: "\<turnstile>\<^sub>p ((x1 \<longrightarrow>\<^sub>p y2) \<longrightarrow>\<^sub>p (x2 \<longrightarrow>\<^sub>p y2))"
    proof -
        have h00: "\<turnstile>\<^sub>p ((x1 \<longrightarrow>\<^sub>p y2) \<longrightarrow>\<^sub>p ((x2 \<longrightarrow>\<^sub>p x1) \<longrightarrow>\<^sub>p (x2 \<longrightarrow>\<^sub>p y2)))"
        by (rule MinimumAxiomatization.aux_minimun_theorem00[OF AX])
      have sw: "\<turnstile>\<^sub>p (((x1 \<longrightarrow>\<^sub>p y2) \<longrightarrow>\<^sub>p ((x2 \<longrightarrow>\<^sub>p x1) \<longrightarrow>\<^sub>p (x2 \<longrightarrow>\<^sub>p y2))) \<longrightarrow>\<^sub>p ((x2 \<longrightarrow>\<^sub>p x1) \<longrightarrow>\<^sub>p ((x1 \<longrightarrow>\<^sub>p y2) \<longrightarrow>\<^sub>p (x2 \<longrightarrow>\<^sub>p y2))))"
        by (rule MinimumAxiomatization.provable_impp_arg_switch[OF AX])
      have lifted: "\<turnstile>\<^sub>p ((x2 \<longrightarrow>\<^sub>p x1) \<longrightarrow>\<^sub>p ((x1 \<longrightarrow>\<^sub>p y2) \<longrightarrow>\<^sub>p (x2 \<longrightarrow>\<^sub>p y2)))"
        by (rule A.provables_modus_ponens[OF sw h00])
      show ?thesis by (rule A.provables_modus_ponens[OF lifted xx])
    qed
    show ?thesis by (rule MinimumAxiomatization.aux_minimun_rule02[OF AX cov contra])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


lemma provable_proper_derivable1:
  fixes derivable1 (infix "|--" 40)
  assumes DP: "Derivable1FromProvable impp provable derivable1"
  shows "Proper (derivable1 \<Rightarrow>\<^sub>r (\<longrightarrow>)) provable"
proof -
  have pointwise: "\<turnstile>\<^sub>p y"
    if dxy: "x |-- y"
    and px: "\<turnstile>\<^sub>p x"
    for x y
  proof -
    interpret DP: Derivable1FromProvable impp provable derivable1 by fact
    have "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" using dxy DP.derivable1_provable by blast
    then show ?thesis by (rule provable_proper_impp[proper_rule, OF _ px])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


end

context
  fixes derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool"
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
    and PD: "ProvableFromDerivable provable derivable"
begin
notation derivable (infix "|---" 40)


interpretation M: MinimumSequentCalculus impp derivable by fact

lemma derivable_proper_impp:
  "Proper ((=) \<Rightarrow>\<^sub>r ((\<lambda>x y. (\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y))) \<Rightarrow>\<^sub>r (\<longrightarrow>))) derivable"
proof -
  have pointwise: "\<Phi> |--- y"
    if pxy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)"
    and dx: "\<Phi> |--- x"
    for x y \<Phi>
  proof -
    have di: "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)"
      by (rule derivables_weaken0[OF B PD pxy])
    show ?thesis by (rule M.derivables_modus_ponens[OF dx di])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


context
  fixes derivable1 :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool"
  assumes DP: "Derivable1FromProvable impp provable derivable1"
begin
notation derivable1 (infix "|--" 40)


interpretation DP: Derivable1FromProvable impp provable derivable1 by fact

lemma derivable_proper_derivable1:
  "Proper ((=) \<Rightarrow>\<^sub>r (derivable1 \<Rightarrow>\<^sub>r (\<longrightarrow>))) derivable"
proof -
  have pointwise: "\<Phi> |--- y"
    if dxy: "x |-- y"
    and dx: "\<Phi> |--- x"
    for x y \<Phi>
  proof -
    have "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" using dxy DP.derivable1_provable by blast
    then show ?thesis by (rule derivable_proper_impp[proper_rule, OF refl _ dx])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


end

end

context
  fixes logic_equiv
  assumes EP: "EquivProvable impp provable logic_equiv"
begin
notation logic_equiv (infix "--||--" 39)

interpretation EP: EquivProvable impp provable logic_equiv by fact

context
  assumes AX: "MinimumAxiomatization impp provable"
begin

lemma provable_proper_equiv:
  "Proper (logic_equiv \<Rightarrow>\<^sub>r (\<longleftrightarrow>)) provable"
proof -
  have pointwise: "(\<turnstile>\<^sub>p x) \<longleftrightarrow> (\<turnstile>\<^sub>p y)"
    if eq: "x --||-- y"
    for x y
  proof -
    from eq have xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)"
      using EP.logic_equiv_provable by blast+
    show ?thesis
      by (blast intro: MinimumAxiomatization.provables_modus_ponens[OF AX xy]
          MinimumAxiomatization.provables_modus_ponens[OF AX yx])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


end

lemma derivable_proper_equiv:
  fixes derivable (infix "|---" 40)
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
    and PD: "ProvableFromDerivable provable derivable"
  shows "Proper ((=) \<Rightarrow>\<^sub>r (logic_equiv \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) derivable"
proof -
  have pointwise: "(\<Phi> |--- x) \<longleftrightarrow> (\<Phi> |--- y)"
    if eq: "x --||-- y"
    for x \<Phi> y
  proof -
    from eq have xy: "\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)" and yx: "\<turnstile>\<^sub>p (y \<longrightarrow>\<^sub>p x)"
      using EP.logic_equiv_provable by blast+
    show ?thesis
      by (blast intro: derivable_proper_impp[proper_rule, OF B M PD refl xy]
          derivable_proper_impp[proper_rule, OF B M PD refl yx])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


end

lemma imp_derivable:
  fixes derivable (infix "|---" 40)
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
  shows "(\<forall>\<Phi> x y. (\<Phi> |--- (x \<longrightarrow>\<^sub>p y))) \<longleftrightarrow>
    (\<forall>\<Phi> x y. (\<Phi> |--- x) \<longrightarrow> (\<Phi> |--- y))"
proof
  interpret M: MinimumSequentCalculus impp derivable by fact
  assume all_imp: "\<forall>\<Phi> x y. (\<Phi> |--- (x \<longrightarrow>\<^sub>p y))"
  show "\<forall>\<Phi> x y. (\<Phi> |--- x) \<longrightarrow> (\<Phi> |--- y)"
    by (blast intro: M.derivables_modus_ponens all_imp[rule_format])
next
  interpret B: BasicSequentCalculus derivable by fact
  interpret M: MinimumSequentCalculus impp derivable by fact
  assume all_rule: "\<forall>\<Phi> x y. (\<Phi> |--- x) \<longrightarrow> (\<Phi> |--- y)"
  show "\<forall>\<Phi> x y. (\<Phi> |--- (x \<longrightarrow>\<^sub>p y))"
  proof (intro allI)
    fix \<Phi> x y
    have dx: "(insert x \<Phi>) |--- x" by (rule B.derivable_assum) simp
    have dy: "(insert x \<Phi>) |--- y" using all_rule dx by blast
    show "\<Phi> |--- (x \<longrightarrow>\<^sub>p y)" by (rule M.derivables_impp_intros[OF dy])
  qed
qed

end

unbundle no proper_relation_syntax

end
