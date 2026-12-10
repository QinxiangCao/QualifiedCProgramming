theory Selected_Foundation_Export
  imports "../../Remigration_Foundation_Test" "../../FloatLib_Test" "../../CNotation_Source_Consistency_Test"
    "../../CNotation_Test" "../../CNotation_Constructor_Test" "../../CNotation_Syntax_Test"
    "../../CNotation_Expression_Syntax_Test" "../../CNotation_Anonymous_Goals_Test" "../../CNotation_Contract_Test"
    "../../Foundation_Interface_Test" "../../Foundation_Parameter_Test"
    "../../IntLib_Behavior_Test" "../../Mem_Behavior_Test" "../../CNotation_Behavior_Test"
    "../../Float_Interface_Test" "../../Float_Round_Entrypoint_Test" "../../Float_Public_Statements_Test"
    "../../Mem_Source_Statements_Test" "../../IntLib_Source_Statements_Test"
    "../../CArch_Source_Contract_Test" "../../CArch_Source_Bodies_Test" "../../CArch_Vector_Recursion_Test"
    "../../CArch_Source_Statements_Test" "../../CArch_Operations_Test"
begin
lemma foundation_ordered_premise_currying:
  "((P \<and> Q) \<longrightarrow> R) \<longleftrightarrow> (P \<longrightarrow> Q \<longrightarrow> R)"
  by blast

lemma foundation_byte_radix: "(2::int)^8 = 256"
  by simp






end
