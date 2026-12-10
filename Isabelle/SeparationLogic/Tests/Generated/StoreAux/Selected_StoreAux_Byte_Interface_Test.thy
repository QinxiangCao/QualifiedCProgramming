theory Selected_StoreAux_Byte_Interface_Test imports "SimpleC_SL.StoreAux" begin

context StoreLibSig
begin
lemma byte_vector_empty:
  "store_n_bytes p 0 [] = emp"
  by (simp add: store_n_bytes_def)
lemma byte_vector_step:
  "store_n_bytes p (Suc n) (b#bs) = sepcon (mstore p b) (store_n_bytes (p+1) n bs)"
  by (simp add: store_n_bytes_def)
lemma undefined_vector_invalid:
  "\<not> vector_wf n bs \<Longrightarrow> store_n_bytes_noninit p n bs = coq_prop False"
  by (simp add: store_n_bytes_noninit_def)
lemma undefined_vector_valid:
  "vector_wf n bs \<Longrightarrow> store_n_bytes_noninit p n bs = store_bytes_noninit p n"
  by (simp add: store_n_bytes_noninit_def)
lemma merged_vector_length:
  "m \<in> store_n_bytes_Z p n v \<Longrightarrow>
    \<exists>bs. vector_wf n bs \<and> merge_n_bytes n bs v \<and> m \<in> store_n_bytes p n bs"
  unfolding store_n_bytes_Z_def exp_def andp_def coq_prop_def by blast

lemma pointer_full_source_validity:
  "derivable1 (store_ptr p v) (coq_prop (isvalidptr p \<and> valid_ptr_value v))"
  by (rule valid_store_ptr)

lemma bool_value_guard:
  "m \<in> store_bool p v \<Longrightarrow> v = 0 \<or> v = 1"
  unfolding store_bool_def andp_def coq_prop_def by blast

lemma bool_wrong_integer_rejected:
  "m \<notin> store_bool p (2::int)"
  using bool_value_guard[where m=m and p=p and v="2::int"] by auto

lemma byte_sequence_forgetting:
  "vector_wf n bs \<Longrightarrow>
    derivable1 (store_bytes p n bs) (store_bytes_noninit p n)"
  by (rule store_bytes_store_bytes_noninit)

lemma pointer_and_integer_instances:
  "ptr_size = 4 \<Longrightarrow> addr_max_unsigned = Int.max_unsigned \<Longrightarrow>
    derivable1 (store_ptr p v) (store_uint p v)"
  by (rule store_ptr_store_uint)
end
end
