theory ModelLanguageSeparationLogic
  imports
    "../../PropositionalLogic/ShallowEmbedded/ModelLanguagePropositionalLogic"
    "../../MetaLogicInj/ShallowEmbedded/ModelLanguageMetaLogic"
    "../Semantics/WeakSemantics"
    "../Semantics/EmpSemantics"
    "../Semantics/FlatSemantics"
    "../ProofTheory/SeparationLogic"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/ShallowEmbedded/ModelLanguageSeparationLogic.v
  Rocq SHA-256: 80B0AC5F3D833DB63659008BCE67380E2B838BF19A46320D84274682B25AAF89
  Lean: Lean/unifysl/Unifysl/SeparationLogic/ShallowEmbedded/ModelLanguageSeparationLogic.lean
  Lean SHA-256: 07121BA1F84639A3E1D65498D54DF8062F6B4A99361095BCDA2CECD35D687324

  Rocq's implicit Join and Unit instances are selected by operation contexts.
  Their exported constants retain the operations; no algebra laws are added.
\<close>

context Join
begin

definition Model_sepconL where
  "Model_sepconL = WeakSemantics_sepcon join"

end

locale SepconDefinition_Join =
  Join join + SepconLanguage sepcon
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and sepcon :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" +
  assumes join2sepcon: "\<And>x y. (x \<star>\<^sub>p y) = WeakSemantics_sepcon join x y"

context Join
begin

definition Join2Sepcon where
  "Join2Sepcon = WeakSemantics_sepcon join"

lemma Join2Sepcon_Normal:
  "SepconDefinition_Join join Join2Sepcon"
  by standard (simp add: Join2Sepcon_def)


definition Model_wandL where
  "Model_wandL = WeakSemantics_wand join"

end

locale WandDefinition_Join =
  Join join + WandLanguage wand
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and wand :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" +
  assumes join2wand: "\<And>x y. (x -\<star>\<^sub>p y) = WeakSemantics_wand join x y"

context Join
begin

definition Join2Wand where
  "Join2Wand = WeakSemantics_wand join"

lemma Join2Wand_Normal:
  "WandDefinition_Join join Join2Wand"
  by standard (simp add: Join2Wand_def)


definition sepconL where
  "sepconL = Model_sepconL"

end

lemma sepconSM:
  fixes J :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
  shows "SepconSemantics (Join.sepconL J) J unit_Kworlds unit_kMD () SM"
  unfolding Join.sepconL_def Join.Model_sepconL_def
proof
  fix x y
  show "KripkeSemantics.Kdenotation unit_Kworlds unit_kMD SM () (WeakSemantics_sepcon J x y) =
      WeakSemantics_sepcon_on (unit_Kworlds ()) J
        (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD SM () x)
        (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD SM () y)"
    unfolding KripkeSemantics.Kdenotation_def unit_Kworlds_def unit_kMD_def SM_def by simp
qed


interpretation sepconSM: SepconSemantics "(Join.sepconL J)" "J" "unit_Kworlds" "unit_kMD" "()" "SM" for J
  by (rule sepconSM)





lemma SeparationAlgebra2SepconAxiomatization:
  fixes J :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
  assumes SA: "SeparationAlgebra J"
  shows "SepconAxiomatization Model2Impp (Join.Model_sepconL J) Model2Provable"
proof -
  interpret SA: SeparationAlgebra J by fact
  show ?thesis
  proof
    fix x y
    show "Model2Provable
      (Model2Impp (Join.Model_sepconL J x y) (Join.Model_sepconL J y x))"
      unfolding Model2Provable_def Model2Impp_def Join.Model_sepconL_def
        WeakSemantics_sepcon_def
      using SA.join_comm by blast
  next
    fix x y z
    show "Model2Provable (Model2Impp
      (Join.Model_sepconL J x (Join.Model_sepconL J y z))
      (Join.Model_sepconL J (Join.Model_sepconL J x y) z))"
    proof (unfold Model2Provable_def Model2Impp_def Join.Model_sepconL_def
        WeakSemantics_sepcon_def, intro allI, simp only: mem_Collect_eq, intro impI)
      fix m
      assume h: "\<exists>mx myz. J mx myz m \<and> mx \<in> x \<and>
        (\<exists>my mz. J my mz myz \<and> my \<in> y \<and> mz \<in> z)"
      then obtain mx myz my mz where
          outer: "J mx myz m" and inner: "J my mz myz"
          and xx: "mx \<in> x" and yy: "my \<in> y" and zz: "mz \<in> z"
        by blast
      obtain myx where myx: "J my mx myx" and total: "J mz myx m"
        using SA.join_assoc[OF SA.join_comm[OF inner] SA.join_comm[OF outer]] by blast
      have xy: "J mx my myx" by (rule SA.join_comm[OF myx])
      have out: "J myx mz m" by (rule SA.join_comm[OF total])
      show "\<exists>mxy mz'. J mxy mz' m \<and>
          (\<exists>mx' my'. J mx' my' mxy \<and> mx' \<in> x \<and> my' \<in> y) \<and> mz' \<in> z"
        using out xy xx yy zz by blast
    qed
  next
    fix x1 x2 y1 y2 :: "'m Model_L"
    assume xx: "Model2Provable (Model2Impp x1 x2)"
      and yy: "Model2Provable (Model2Impp y1 y2)"
    show "Model2Provable (Model2Impp
      (Join.Model_sepconL J x1 y1) (Join.Model_sepconL J x2 y2))"
      using xx yy unfolding Model2Provable_def Model2Impp_def Join.Model_sepconL_def
        WeakSemantics_sepcon_def by blast
  qed
qed

context Unit
begin

definition Unit2Emp where
  "Unit2Emp = EmpSemantics_emp is_unit"

end

locale EmpDefinition_Unit =
  Unit is_unit + EmpLanguage emp
  for is_unit :: "'m \<Rightarrow> bool" and emp :: "'m Model_L" +
  assumes unit2emp: "emp = EmpSemantics_emp is_unit"

context Unit
begin

lemma Unit2Emp_Normal:
  "EmpDefinition_Unit is_unit Unit2Emp"
  by standard (simp add: Unit2Emp_def)

end

lemma SeparationAlgebra2SepconDeduction:
  fixes J :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
  assumes SA: "SeparationAlgebra J"
  shows "SepconDeduction (Join.Join2Sepcon J)
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof -
  interpret SA: SeparationAlgebra J by fact
  have AX: "SepconAxiomatization Model2Impp (Join.Model_sepconL J) Model2Provable"
    by (rule SeparationAlgebra2SepconAxiomatization[OF SA])
  have DP: "Derivable1FromProvable Model2Impp Model2Provable Model2Derivable1"
  proof
    fix x y
    show "Model2Derivable1 x y \<longleftrightarrow> Model2Provable (Model2Impp x y)"
      unfolding Model2Derivable1_def Model2Provable_def Model2Impp_def by blast
  qed
  have D: "SepconDeduction (Join.Model_sepconL J) Model2Derivable1"
    by (rule Axiomatization2Deduction_sepconD[OF DP AX])
  show ?thesis using D unfolding Join.Join2Sepcon_def Join.Model_sepconL_def .
qed

lemma SeparationAlgebra2WandDeduction:
  fixes J :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
  shows "WandDeduction (Join.Join2Sepcon J) (Join.Join2Wand J)
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof
  fix x y z
  show "Model2Derivable1 (Join.Join2Sepcon J x y) z =
      Model2Derivable1 x (Join.Join2Wand J y z)"
    unfolding Model2Derivable1_def Join.Join2Sepcon_def Join.Join2Wand_def
      WeakSemantics_sepcon_def WeakSemantics_wand_def by blast
qed

lemma Model2EmpDeduction:
  fixes U :: "'m \<Rightarrow> bool" and J :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
  assumes UJ: "UnitJoinRelation U J"
  shows "EmpDeduction (Join.Join2Sepcon J) (Unit.Unit2Emp U)
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof -
  interpret UJ: UnitJoinRelation U J by fact
  show ?thesis
  proof
    fix x
    show "Model2Derivable1 (Join.Join2Sepcon J x (Unit.Unit2Emp U)) x"
      unfolding Model2Derivable1_def Join.Join2Sepcon_def Unit.Unit2Emp_def
        WeakSemantics_sepcon_def EmpSemantics_emp_def
      using UJ.unit_spec by blast
  next
    fix x
    show "Model2Derivable1 x (Join.Join2Sepcon J x (Unit.Unit2Emp U))"
      unfolding Model2Derivable1_def Join.Join2Sepcon_def Unit.Unit2Emp_def
        WeakSemantics_sepcon_def EmpSemantics_emp_def
      using UJ.unit_join by blast
  qed
qed

end
