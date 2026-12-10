theory SetsFixedpoints_Test
  imports FP.SetsFixedpoints
begin

ML \<open>
  val operation_definitions =
    [@{thm SetsFixedpoints_Operations.lower_than_fx_def},
     @{thm SetsFixedpoints_Operations.sseq_mono_def},
     @{thm SetsFixedpoints_Operations.sfixpoint_def},
     @{thm SSeq_Continuous_Operations.sseq_continuous_def},
     @{thm SetsFixedpoints_Operations.Lfix_def},
     @{thm SetsFixedpoints_Operations.Gfix_def}];
  val _ = List.app (fn thm =>
    if Thm.nprems_of thm = 0 then ()
    else error "an FP operation definition acquired a property premise")
    operation_definitions;
\<close>

context SetsFixedpoints_Context
begin

lemma Lfix_uses_empty_and_forward_iteration:
  "Lfix f = indexed_union (\<lambda>n. (f ^^ n) empty)"
  by (simp add: Lfix_def)

lemma Gfix_uses_lower_than_fx:
  "Gfix f = general_union (lower_than_fx f)"
  by (simp add: Gfix_def)

lemma rconcat_direction:
  "rconcat X Y v a trace c \<longleftrightarrow>
    (\<exists>b t2 t1. t1 @ t2 = trace \<and> X a t1 b \<and> Y v b t2 c)"
  by (rule rconcat_def)

end
end
