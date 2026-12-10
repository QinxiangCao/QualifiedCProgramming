theory CArch_Vector_Recursion_Test imports "SimpleC_SL.CArch" begin

text \<open>Source Vector recursion, observed only on well-typed inputs.
  Integer bytes are not restricted to the interval 0..255.\<close>

lemma source_bytes_eqm_zero:
  "BigEndian.bytes_eqm 0 [] []" "LittleEndian.bytes_eqm 0 [] []"
  by simp_all

lemma source_bytes_eqm_step:
  assumes "vector_wf n xs" "vector_wf n ys"
  shows "BigEndian.bytes_eqm (Suc n) (x#xs) (y#ys) \<longleftrightarrow>
    Byte.eqm x y \<and> BigEndian.bytes_eqm n xs ys"
    "LittleEndian.bytes_eqm (Suc n) (x#xs) (y#ys) \<longleftrightarrow>
    Byte.eqm x y \<and> LittleEndian.bytes_eqm n xs ys"
  by simp_all

lemma source_decode_zero:
  "BigEndian.n_bytes_to_Z 0 [] = 0" "LittleEndian.n_bytes_to_Z 0 [] = 0"
  by simp_all

lemma source_decode_step:
  assumes "vector_wf n xs"
  shows "BigEndian.n_bytes_to_Z (Suc n) (x#xs) =
    (x mod 2^8) * 2^(8*n) + BigEndian.n_bytes_to_Z n xs"
    "LittleEndian.n_bytes_to_Z (Suc n) (x#xs) =
    x mod 2^8 + 2^8 * LittleEndian.n_bytes_to_Z n xs"
  by simp_all

lemma source_encode_zero:
  "BigEndian.Z_to_n_bytes v 0 = []" "LittleEndian.Z_to_n_bytes v 0 = []"
  by simp_all

lemma source_encode_step:
  "BigEndian.Z_to_n_bytes v (Suc n) =
    (v div 2^(8*n) mod 2^8) # BigEndian.Z_to_n_bytes v n"
  "LittleEndian.Z_to_n_bytes v (Suc n) =
    (v mod 2^8) # LittleEndian.Z_to_n_bytes (v div 2^8) n"
  by simp_all

lemma source_vector_result_guards:
  "vector_wf n (BigEndian.Z_to_n_bytes v n)"
  "vector_wf n (LittleEndian.Z_to_n_bytes v n)"
  by simp_all

lemma reject_wrong_length:
  "\<not> BigEndian.bytes_eqm 2 [x] [y]"
  "\<not> LittleEndian.bytes_eqm 2 [x] [y]"
  "\<not> BigEndian.merge_n_bytes 2 [x] v"
  "\<not> LittleEndian.merge_n_bytes 2 [x] v"
  using BigEndian.bytes_eqm_wf_left[of 2 "[x]" "[y]"]
    LittleEndian.bytes_eqm_wf_left[of 2 "[x]" "[y]"]
  by (auto simp: BigEndian.merge_n_bytes_def LittleEndian.merge_n_bytes_def vector_wf_def)

lemma source_integer_byte_boundary:
  "BigEndian.n_bytes_to_Z 2 [-1, 256] = 65280"
  "LittleEndian.n_bytes_to_Z 2 [-1, 256] = 255"
  "BigEndian.Z_to_n_bytes (-257) 2 = [254,255]"
  "LittleEndian.Z_to_n_bytes (-257) 2 = [255,254]"
  by (simp_all add: numeral_eq_Suc)

lemma concrete_endian_instances:
  "CEndianSig_Internal BigEndian.bytes_eqm BigEndian.n_bytes_to_Z BigEndian.Z_to_n_bytes
    BigEndian.merge_n_bytes BigEndian.merge_short BigEndian.merge_int BigEndian.merge_int64"
  "CEndianSig_Internal LittleEndian.bytes_eqm LittleEndian.n_bytes_to_Z LittleEndian.Z_to_n_bytes
    LittleEndian.merge_n_bytes LittleEndian.merge_short LittleEndian.merge_int LittleEndian.merge_int64"
  by (fact BigEndian.endian.CEndianSig_Internal_axioms,
      fact LittleEndian.endian.CEndianSig_Internal_axioms)

end
