theory Selected_PtrArray2Lib_Instances_Test imports "SimpleC_SL.PtrArray2Lib" begin
ML_file "Selected_Ptr_Dependent_Instance_Requests.ML"
context PtrArray2LibSig
begin
ML \<open>
  val {constants,...}=Consts.dest(Proof_Context.consts_of @{context});
  val names=map #1 constants;
  val _=List.app(fn(a,_)=>if exists(String.isSuffix("."^a^".full"))names then ()else error("pointer matrix alias missing: "^a))dependent_instance_requests;
\<close>
lemma bool_pointer_row_count:
  fixes rows :: "int list list"
  shows "derivable1 (BoolPtrArray2.full x n rows) (coq_prop (Zlength rows=n))"
  by (rule BoolPtrArray2.full_Zlength)
lemma bool_pointer_undefined_table:
  "BoolPtrArray2.undef_full x n = PtrArray.undef_full x n"
  by (rule BoolPtrArray2.undef_full_def)
lemma bool_pointed_row:
  fixes row :: "int list"
  shows "BoolPtrArray2.row_block (p,row) = BoolArray.full p (Zlength row) row"
  by (simp add: BoolPtrArray2.row_block_def)

end
end
