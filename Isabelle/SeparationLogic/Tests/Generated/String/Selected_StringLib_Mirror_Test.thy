theory Selected_StringLib_Mirror_Test imports "SimpleC_SL.StringLib" begin
lemma byte_255_roundtrip:
  "StringLibSig.AsciiToZ (StringLibSig.ZToAscii 255) = 255"
  by (simp add: StringLibSig.AsciiToZ_def StringLibSig.ZToAscii_def)
lemma negative_byte_wrap:
  "StringLibSig.AsciiToZ (StringLibSig.ZToAscii (-1)) = 255"
  by (simp add: StringLibSig.AsciiToZ_def StringLibSig.ZToAscii_def)
lemma source_trailing_terminator:
  "StringLibSig.c_string [65,66] = [65,66,0]"
  by (simp add: StringLibSig.c_string_def)
lemma source_padding:
  "StringLibSig.StringToList [char_of (65::nat)] 3 = [65,0,0]"
proof -
  have size: "nat (3::int) = Suc (Suc (Suc 0))" by simp
  show ?thesis
    unfolding StringLibSig.StringToList_def
    by (simp only: size StringLibSig.StringToList_nat.simps;
        simp add: StringLibSig.AsciiToZ_def)
qed
lemma negative_length_clamps:
  "StringLibSig.StringToList s (-1) = []" by (simp add: StringLibSig.StringToList_def)
lemma source_zero_invalid:
  "\<not> StringLibSig.valid_stringLit [char_of (0::nat)]"
  by (simp add: StringLibSig.valid_stringLit_def StringLibSig.valid_string_def StringLibSig.StringToList_def
    StringLibSig.StringLength_def StringLibSig.AsciiToZ_def StringLibSig.valid_char_def)
lemma source_extended_byte_valid:
  "StringLibSig.valid_char 255" by (simp add: StringLibSig.valid_char_def)

context StringLibSig
begin
lemma source_GlobalStrings_forced_empty:
  "GlobalStrings literal_map = {}"
  using GlobalStrings_split[where LitMap=literal_map and s="[char_of (0::nat)]"] source_zero_invalid
  unfolding derivable1_def sepcon_def store_stringLit_def andp_def coq_prop_def by blast
end

context StringLib_Properties
begin
interpretation empty_globals: StringLibSig
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
  endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes
  endian_merge_short endian_merge_int endian_merge_int64
  sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type
  eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  "\<lambda>L. {}" "\<lambda>L l. {}"
  by (unfold_locales; auto simp: derivable1_def sepcon_def)
end

ML_file "Selected_String_Dependent_Source_Requests.ML"

end
