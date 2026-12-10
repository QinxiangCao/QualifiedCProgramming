theory PredicateSeparationLogic
  imports
    "./ModelLanguageSeparationLogic"
    "../../PropositionalLogic/ShallowEmbedded/PredicatePropositionalLogic"
    "../ProofTheory/TheoryOfSeparationAxioms"
    "../Model/OrderedSA"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ShallowEmbedded/PredicateSeparationLogic.v
  Rocq SHA-256: F4817F5790D19F1C2A0574775561DA089E2B9B1E55544D13050CD7463EB153D5
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ShallowEmbedded/PredicateSeparationLogic.lean
  Lean SHA-256: FF6C7B156182688816411A339BF52F523C72A8DC2911DE3151736318A8D70984

  Rocq's implicit Join and Unit inputs are owned by operation contexts.
  Distinct interpretations can select distinct operations on the same carrier.
\<close>

context Join
begin

definition Pred_sepconL where
  "Pred_sepconL = WeakSemantics_sepcon join"


definition Pred_wandL where
  "Pred_wandL = WeakSemantics_wand join"

end

context Unit
begin

definition Pred_empL where
  "Pred_empL = EmpSemantics_emp is_unit"

end

lemma Pred_fsepconSM:
  fixes J :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  shows "SepconSemantics (Join.Pred_sepconL J) J unit_Kworlds unit_kMD () Pred_SM"
  unfolding Join.Pred_sepconL_def
proof
  fix x y
  show "KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () (WeakSemantics_sepcon J x y) =
      WeakSemantics_sepcon_on (unit_Kworlds ()) J
        (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () x)
        (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () y)"
    unfolding KripkeSemantics.Kdenotation_def unit_Kworlds_def unit_kMD_def Pred_SM_def by simp
qed


interpretation Pred_fsepconSM: SepconSemantics "(Join.Pred_sepconL J)" "J" "unit_Kworlds" "unit_kMD" "()" "Pred_SM" for J
  by (rule Pred_fsepconSM)





lemma Pred_fwandSM:
  fixes J :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  shows "WandSemantics (Join.Pred_wandL J) J unit_Kworlds unit_kMD () Pred_SM"
  unfolding Join.Pred_wandL_def
proof
  fix x y
  show "KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () (WeakSemantics_wand J x y) =
      WeakSemantics_wand_on (unit_Kworlds ()) J
        (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () x)
        (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () y)"
    unfolding KripkeSemantics.Kdenotation_def unit_Kworlds_def unit_kMD_def Pred_SM_def by simp
qed


interpretation Pred_fwandSM: WandSemantics "(Join.Pred_wandL J)" "J" "unit_Kworlds" "unit_kMD" "()" "Pred_SM" for J
  by (rule Pred_fwandSM)





lemma Pred_empSM:
  fixes U :: "'a \<Rightarrow> bool"
  shows "EmpSemantics (Unit.Pred_empL U) U unit_Kworlds unit_kMD () Pred_SM"
  unfolding Unit.Pred_empL_def
proof
  show "KripkeSemantics.Kdenotation unit_Kworlds unit_kMD Pred_SM () (EmpSemantics_emp U) =
      EmpSemantics_emp_on (unit_Kworlds ()) U"
    unfolding KripkeSemantics.Kdenotation_def unit_Kworlds_def unit_kMD_def Pred_SM_def
      EmpSemantics_emp_on_def EmpSemantics_emp_def by simp
qed


interpretation Pred_empSM: EmpSemantics "(Unit.Pred_empL U)" "U" "unit_Kworlds" "unit_kMD" "()" "Pred_SM" for U
  by (rule Pred_empSM)





lemma Pred_sepconAX:
  fixes J :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes SA: "SeparationAlgebra J"
  shows "SepconAxiomatization Pred_minL (Join.Pred_sepconL J) Pred_Gamma"
proof -
  have S: "SepconAxiomatization Model2Impp (Join.Model_sepconL J) Model2Provable"
    by (rule SeparationAlgebra2SepconAxiomatization[OF SA])
  show ?thesis using S
    unfolding Pred_minL_def Model2Impp_def Join.Pred_sepconL_def Join.Model_sepconL_def
      Pred_Gamma_def Model2Provable_def Trivial.Semantics.impp_def .
qed

lemma Pred_sepconAX_weak:
  fixes J :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes SA: "SeparationAlgebra J"
  shows "SepconAxiomatization_weak Pred_minL (Join.Pred_sepconL J) Pred_Gamma"
proof -
  have S: "SepconAxiomatization Pred_minL (Join.Pred_sepconL J) Pred_Gamma"
    by (rule Pred_sepconAX[OF SA])
  show ?thesis
  proof
    fix x y
    show "Pred_Gamma (Pred_minL (Join.Pred_sepconL J x y) (Join.Pred_sepconL J y x))"
      by (rule SepconAxiomatization.provable_sepcon_comm_impp[OF S])
  next
    fix x y z
    show "Pred_Gamma (Pred_minL (Join.Pred_sepconL J x (Join.Pred_sepconL J y z))
      (Join.Pred_sepconL J (Join.Pred_sepconL J x y) z))"
      by (rule SepconAxiomatization.provable_sepcon_assoc1[OF S])
  qed
qed

lemma Pred_wandAX:
  fixes J :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  shows "WandAxiomatization Pred_minL (Join.Pred_sepconL J) (Join.Pred_wandL J) Pred_Gamma"
proof
  fix x y z
  show "Pred_Gamma (Pred_minL (Join.Pred_sepconL J x y) z) =
      Pred_Gamma (Pred_minL x (Join.Pred_wandL J y z))"
    unfolding Pred_Gamma_def Pred_minL_def Join.Pred_sepconL_def Join.Pred_wandL_def
      Trivial.Semantics.impp_def WeakSemantics_sepcon_def WeakSemantics_wand_def by blast
qed


interpretation Pred_wandAX: WandAxiomatization "Pred_minL" "(Join.Pred_sepconL J)" "(Join.Pred_wandL J)" "Pred_Gamma" for J
  by (rule Pred_wandAX)





lemma Pred_gcsGamma:
  fixes J :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes SA: "SeparationAlgebra J"
    and Inc: "IncreasingSeparationAlgebra (=) J"
  shows "GarbageCollectSeparationLogic Pred_minL (Join.Pred_sepconL J) Pred_Gamma"
proof -
  interpret SA: SeparationAlgebra J by fact
  interpret Inc: IncreasingSeparationAlgebra "(=)" J by fact
  show ?thesis
  proof
    fix x y
    show "Pred_Gamma (Pred_minL (Join.Pred_sepconL J x y) x)"
    proof (unfold Pred_Gamma_def Pred_minL_def Join.Pred_sepconL_def
        Trivial.Semantics.impp_def WeakSemantics_sepcon_def, intro allI, simp only: mem_Collect_eq,
        intro impI)
      fix m
      assume h: "\<exists>m1 m2. J m1 m2 m \<and> m1 \<in> x \<and> m2 \<in> y"
      then obtain m1 m2 where j: "J m1 m2 m" and x1: "m1 \<in> x" by blast
      have j': "J m2 m1 m" by (rule SA.join_comm[OF j])
      have "m1 = m" using Inc.all_increasing[of m2] j'
        unfolding OrderedSA_Operations.increasing_def by blast
      with x1 show "m \<in> x" by simp
    qed
  qed
qed

lemma Pred_EmpsGamma:
  fixes U :: "'a \<Rightarrow> bool"
    and J :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes UJO: "UnitJoinOrderRelation (=) U J"
  shows "EmpAxiomatization Pred_minL (Join.Pred_sepconL J) (Unit.Pred_empL U) Pred_Gamma"
proof -
  interpret UJO: UnitJoinOrderRelation "(=)" U J by fact
  show ?thesis
  proof
    fix x
    show "Pred_Gamma (Pred_minL (Join.Pred_sepconL J x (Unit.Pred_empL U)) x)"
      unfolding Pred_Gamma_def Pred_minL_def Join.Pred_sepconL_def Unit.Pred_empL_def
        Trivial.Semantics.impp_def WeakSemantics_sepcon_def EmpSemantics_emp_def
      using UJO.unit_join_order_min_2 by blast
  next
    fix x
    show "Pred_Gamma (Pred_minL x (Join.Pred_sepconL J x (Unit.Pred_empL U)))"
      unfolding Pred_Gamma_def Pred_minL_def Join.Pred_sepconL_def Unit.Pred_empL_def
        Trivial.Semantics.impp_def WeakSemantics_sepcon_def EmpSemantics_emp_def
      using UJO.unit_join_order_min_1 by blast
  qed
qed

end
