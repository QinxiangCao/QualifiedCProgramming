theory StoreAux_Test
  imports SimpleC_SL.StoreAux
begin

lemma byte_order:
  "BigEndian.merge_int 1 2 3 4 16909060"
  by (simp add: BigEndian.merge_int_def)

lemma length_guard:
  "BigEndian.merge_n_bytes 2 [255,255] (-1)"
  using BigEndian.merge_short_equiv_merge_n_bytes[of 255 255 "-1"]
  by (simp add: BigEndian.merge_short_def)

context DerivedPredSig_Internal
begin

lemma generic_store_core:
  "store_n_bytes p [] = emp"
  by simp

end

context DerivedPredSig_Internal
begin

lemma store_2byte_uses_the_locale_merge_operation:
  "store_2byte x v =
    exp (\<lambda>bs :: int list.
      \<lceil>merge_n_bytes 2 bs v\<rceil>\<^sub>p && store_bytes x bs)"
  by (simp add: store_2byte_def store_n_bytes_Z_base_def)

lemma store_int_uses_the_endian_specific_four_byte_store:
  "store_int x v =
    \<lceil>isvalidptr_int addr_max_unsigned x \<and>
      int_min_signed \<le> v \<and> v \<le> int_max_signed\<rceil>\<^sub>p &&
      store_4byte x v"
  by (rule store_int_def)

lemma bool_store_accepts_zero_and_one_guards:
  "store_bool x 0 =
      \<lceil>isvalidptr_char addr_max_unsigned x\<rceil>\<^sub>p && store_byte x 0 \<and>
   store_bool x 1 =
      \<lceil>isvalidptr_char addr_max_unsigned x\<rceil>\<^sub>p && store_byte x 1"
  by (simp add: store_bool_def)

lemma bool_store_rejects_non_bits:
  "store_bool x (-1) |-- \<lceil>False\<rceil>\<^sub>p \<and>
   store_bool x 2 |-- \<lceil>False\<rceil>\<^sub>p"
  unfolding store_bool_def derivable1_def andp_def coq_prop_def by simp

lemma bool_store_forgets_initialization:
  "store_bool x v |-- undef_store_bool x"
  by (rule store_bool_undef_store_bool)

lemma bool_store_has_unit_alignment:
  "store_bool x v |-- store_align_n 1 \<and>
   undef_store_bool x |-- store_align_n 1"
  using store_bool_align undef_store_bool_align by blast

lemma bool_poly_dispatch:
  "poly_store FET_bool x v = store_bool x v \<and>
   poly_undef_store FET_bool x = undef_store_bool x \<and>
   typed_poly_store FET_bool x (FETV_Z v) = store_bool x v"
  by (simp add: poly_store_def poly_undef_store_def typed_poly_store_def)

end

end
