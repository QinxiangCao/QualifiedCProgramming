theory Selected_ArrayLib_Instances_Test imports "SimpleC_SL.ArrayLib" begin

ML_file "Selected_Array_Array_Instance_Requests.ML"

context ArrayLibSig
begin
ML \<open>
  val {constants,...}=Consts.dest (Proof_Context.consts_of @{context});
  val names=map #1 constants |> filter (String.isSuffix ".full");
  val _=List.app (fn (m,a)=>
    if exists (String.isSuffix ("."^a^".full")) names andalso
       not (exists (String.isSuffix ("."^m^".full")) names) then ()
    else error ("array functor naming leaked into element interface: "^a)) array_instance_requests;
\<close>
interpretation bool_ops: StoreBoolAsElement
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
  endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes
  endian_merge_short endian_merge_int endian_merge_int64
  sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type
  eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales
lemma bool_stride_one: "bool_ops.sizeA = 1"
  by (simp add: bool_ops.sizeA_def cnote.sizeof_bool)
lemma bool_value_condition:
  "m \<in> bool_ops.storeA p i v \<Longrightarrow> v=0 \<or> v=1"
  unfolding bool_ops.storeA_def store_bool_def andp_def coq_prop_def by blast
lemma bool_array_forget:
  fixes xs :: "int list"
  shows "derivable1 (BoolArray.full p n xs) (BoolArray.undef_full p n)"
  by (rule BoolArray.full_to_undef_full)
lemma bool_array_split:
  fixes xs :: "int list"
  assumes "0 \<le> n" "n \<le> m"
  shows "derivable1 (BoolArray.full p m xs)
    (sepcon (BoolArray.full p n (sublist 0 n xs))
      (BoolArray.full (p+n) (m-n) (sublist n m xs)))"
  using BoolArray.full_split_to_full[OF assms,of p xs]
  by (simp add: bool_ops.sizeA_def cnote.sizeof_bool)

interpretation finite_ops: StoreFiniteFloatAsElement
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
  endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes
  endian_merge_short endian_merge_int endian_merge_int64
  sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type
  eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales
lemma finite_array_value_condition:
  "m \<in> finite_ops.storeA p i v \<Longrightarrow> fp32_isFinite v"
  unfolding finite_ops.storeA_def store_finite_float_def andp_def coq_prop_def by blast

lemma pointer_array_source_stride:
  fixes xs :: "int list"
  assumes "0 \<le> n" "n \<le> m"
  shows "derivable1 (PtrArray.full p m xs)
    (sepcon (PtrArray.full p n (sublist 0 n xs))
      (PtrArray.full (p+n*ptr_size_Z) (m-n) (sublist n m xs)))"
  using PtrArray.full_split_to_full[OF assms,of p xs]
  by (simp add: StorePtrAsElement.sizeA_def)


end



end
