theory BasicSequentCalculus
  imports
    "./TheoryOfSequentCalculus"
    "HOL-Eisbach.Eisbach"
begin

text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/ProofTheory/BasicSequentCalculus.v
  Rocq SHA-256: 688809E0216D6092C74E0BB95728D1E121E7030882B905B05B0832178C0A1E1B
  Lean: Lean/unifysl/Unifysl/GeneralLogic/ProofTheory/BasicSequentCalculus.lean
  Lean SHA-256: 985C6BB0A59779E44DFEF42C1FCE848A663B90E05A2640D9DE202E72D5615805
\<close>

locale BasicSequentCalculus = Derivable derivable
  for derivable :: "'e logic_context \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes deduction_weaken:
      "\<And>\<Phi> \<Psi> x. \<Phi> \<subseteq> \<Psi> \<Longrightarrow> (\<Phi> |--- x) \<Longrightarrow> (\<Psi> |--- x)"
    and derivable_assum:
      "\<And>\<Phi> x. x \<in> \<Phi> \<Longrightarrow> (\<Phi> |--- x)"
    and deduction_subst:
      "\<And>\<Phi> \<Psi> y. (\<And>x. x \<in> \<Psi> \<Longrightarrow> (\<Phi> |--- x)) \<Longrightarrow>
        ((\<Phi> \<union> \<Psi>) |--- y) \<Longrightarrow> (\<Phi> |--- y)"

locale FiniteWitnessedSequentCalculus = Derivable derivable
  for derivable :: "'e logic_context \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable_finite_witnessed:
    "\<And>\<Phi> y. (\<Phi> |--- y) \<Longrightarrow>
      \<exists>xs. list_all (\<lambda>x. x \<in> \<Phi>) xs \<and> (set xs |--- y)"

context BasicSequentCalculus
begin
notation derivable (infix "|---" 40)


lemma deduction_subst1:
  "(\<Phi> |--- x) \<Longrightarrow> ((insert x \<Phi>) |--- y) \<Longrightarrow> (\<Phi> |--- y)"
  by (rule deduction_subst[where \<Psi>="{x}"]) auto

lemma derivable_trans:
  assumes each: "\<And>x. x \<in> \<Psi> \<Longrightarrow> (\<Phi> |--- x)"
    and d: "\<Psi> |--- y"
  shows "\<Phi> |--- y"
proof -
  have big: "(\<Phi> \<union> \<Psi>) |--- y"
    by (rule deduction_weaken[OF _ d]) auto
  show ?thesis
    apply (rule deduction_subst[where \<Psi>=\<Psi>])
     apply (rule each)
     apply assumption
    apply (rule big)
    done
qed

lemma deduction_weaken1:
  "(\<Phi> |--- y) \<Longrightarrow> ((insert x \<Phi>) |--- y)"
  by (rule deduction_weaken) auto

lemma derivable_assum1: "(insert x \<Phi>) |--- x"
  by (rule derivable_assum) simp

lemma contextual_derivable_finite_witnessed:
  assumes FW: "FiniteWitnessedSequentCalculus derivable"
    and d: "(\<Phi> \<union> \<Psi>) |--- y"
  shows "\<exists>xs. list_all (\<lambda>x. x \<in> \<Psi>) xs \<and>
    ((\<Phi> \<union> set xs) |--- y)"
proof -
  interpret FW: FiniteWitnessedSequentCalculus derivable by fact
  have W: "Derivable.DeductionWeaken derivable"
    unfolding Derivable.DeductionWeaken_def by (blast intro: deduction_weaken)
  have F: "Derivable.DerivableFiniteWitnessed derivable"
    unfolding Derivable.DerivableFiniteWitnessed_def
    by (blast intro: FW.derivable_finite_witnessed)
  have C: "Derivable.ContextualDerivableFiniteWitnessed derivable"
    by (rule Derivable.DeductionWeaken_DerivableFiniteWitnessed_2_ContextualDerivableFiniteWitnessed
        [OF W F])
  show ?thesis using C d unfolding Derivable.ContextualDerivableFiniteWitnessed_def by blast
qed

end

method solve_assum =
  (assumption | rule BasicSequentCalculus.derivable_assum1 |
    rule BasicSequentCalculus.deduction_weaken1, solve_assum)

lemma WeakSubst12BasicSequentCalculus:
  assumes W: "BasicSequentCalculus_weak derivable"
    and S: "BasicSequentCalculus_subst derivable"
  shows "BasicSequentCalculus derivable"
proof -
  interpret W: BasicSequentCalculus_weak derivable by fact
  interpret S: BasicSequentCalculus_subst derivable by fact
  show ?thesis
    by unfold_locales
      (auto intro: W.deduction_weaken_primitive W.derivable_assum_primitive
        S.deduction_subst_primitive)
qed

end
