theory Selected_Array2Lib_Instances_Test imports "SimpleC_SL.Array2Lib" begin
ML_file "Selected_Array2_Dependent_Instance_Requests.ML"
context Array2LibSig
begin
ML \<open>
  val {constants,...}=Consts.dest(Proof_Context.consts_of @{context});
  val names=map #1 constants;
  val _=List.app(fn(a,_)=>if exists(String.isSuffix("."^a^".full"))names then () else error("matrix alias missing: "^a)) dependent_instance_requests;
\<close>
lemma bool_matrix_row_count:
  fixes rows :: "int list list"
  shows "derivable1 (BoolArray2.full x n m rows) (coq_prop (Zlength rows=n))"
  by (rule BoolArray2.full_Zlength)
lemma bool_matrix_forget:
  fixes rows :: "int list list"
  shows "derivable1 (BoolArray2.full x n m rows) (BoolArray2.undef_full x n m)"
  by (rule BoolArray2.full_to_undef_full)
lemma bool_matrix_row_source_alias:
  fixes row :: "int list"
  shows "BoolArray2.row_store m x i row = BoolArray.full (BoolArray2.row_addr x m i) m row"
  by (rule BoolArray2.row_store_def)


end
end
