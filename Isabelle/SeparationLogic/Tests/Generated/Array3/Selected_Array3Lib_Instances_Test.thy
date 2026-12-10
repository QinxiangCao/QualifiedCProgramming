theory Selected_Array3Lib_Instances_Test imports "SimpleC_SL.Array3Lib" begin
ML_file "Selected_Array3_Dependent_Instance_Requests.ML"
context Array3LibSig
begin
ML \<open>
  val {constants,...}=Consts.dest(Proof_Context.consts_of @{context});
  val names=map #1 constants;
  val _=List.app(fn(a,_)=>if exists(String.isSuffix("."^a^".full"))names then () else error("matrix alias missing: "^a)) dependent_instance_requests;
\<close>
lemma bool_cube_plane_count:
  fixes planes :: "int list list list"
  shows "derivable1 (BoolArray3.full x n m k planes) (coq_prop (Zlength planes=n))"
  by (rule BoolArray3.full_Zlength)
lemma bool_cube_forget:
  fixes planes :: "int list list list"
  shows "derivable1 (BoolArray3.full x n m k planes) (BoolArray3.undef_full x n m k)"
  by (rule BoolArray3.full_to_undef_full)
lemma bool_cube_plane_source_alias:
  fixes plane :: "int list list"
  shows "BoolArray3.plane_store m k x i plane = BoolArray2.full (BoolArray3.plane_addr x m k i) m k plane"
  by (rule BoolArray3.plane_store_def)

end
end
