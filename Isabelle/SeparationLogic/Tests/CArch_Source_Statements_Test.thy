theory CArch_Source_Statements_Test imports "SimpleC_SL.CArch" begin
lemma source_statement_Arch32_ptr_size_pos:
  shows "0 < Arch32.ptr_size_Z"
  using Arch32.ptr_size_pos
  by auto

lemma source_statement_Arch32_ptr_size_32_or_64:
  shows "Arch32.ptr_size = 4 \<or> Arch32.ptr_size = 8"
  using Arch32.ptr_size_32_or_64
  by auto

lemma source_statement_Arch32_ptr_align_pos:
  shows "0 < Arch32.ptr_align"
  using Arch32.ptr_align_pos
  by auto

lemma source_statement_Arch32_ptr_aligned_aligned_4:
  fixes x :: int
  shows "Arch32.aligned Arch32.ptr_align x \<longrightarrow> x mod 4 = 0"
  using Arch32.ptr_aligned_aligned_4[where ?x.0="x"]
  by auto

lemma source_statement_Arch32_addr_max_unsigned_ge_7:
  shows "7 \<le> Arch32.addr_max_unsigned"
  using Arch32.addr_max_unsigned_ge_7
  by auto

lemma source_statement_Arch32_ptr_size_fits_addr:
  shows "Arch32.ptr_size_Z - 1 \<le> Arch32.addr_max_unsigned"
  using Arch32.ptr_size_fits_addr
  by auto

lemma source_statement_Arch32_int_max_fits_addr:
  shows "Int.max_unsigned \<le> Arch32.addr_max_unsigned"
  using Arch32.int_max_fits_addr
  by auto

lemma source_statement_Arch64_ptr_size_pos:
  shows "0 < Arch64.ptr_size_Z"
  using Arch64.ptr_size_pos
  by auto

lemma source_statement_Arch64_ptr_size_32_or_64:
  shows "Arch64.ptr_size = 4 \<or> Arch64.ptr_size = 8"
  using Arch64.ptr_size_32_or_64
  by auto

lemma source_statement_Arch64_ptr_align_pos:
  shows "0 < Arch64.ptr_align"
  using Arch64.ptr_align_pos
  by auto

lemma source_statement_Arch64_ptr_aligned_aligned_4:
  fixes x :: int
  shows "Arch64.aligned Arch64.ptr_align x \<longrightarrow> x mod 4 = 0"
  using Arch64.ptr_aligned_aligned_4[where ?x.0="x"]
  by auto

lemma source_statement_Arch64_addr_max_unsigned_ge_7:
  shows "7 \<le> Arch64.addr_max_unsigned"
  using Arch64.addr_max_unsigned_ge_7
  by auto

lemma source_statement_Arch64_ptr_size_fits_addr:
  shows "Arch64.ptr_size_Z - 1 \<le> Arch64.addr_max_unsigned"
  using Arch64.ptr_size_fits_addr
  by auto

lemma source_statement_Arch64_int_max_fits_addr:
  shows "Int.max_unsigned \<le> Arch64.addr_max_unsigned"
  using Arch64.int_max_fits_addr
  by auto

lemma source_statement_BigEndian_n_bytes_to_Z_cons:
  fixes b :: int
  fixes n :: nat
  fixes v :: "int list"
  assumes "vector_wf n v"
  shows "BigEndian.n_bytes_to_Z (Suc n) (b # v) = (b mod 2^8) * 2 ^ (8 * n) + BigEndian.n_bytes_to_Z n v"
  using BigEndian.n_bytes_to_Z_cons[where ?b.0="b" and ?n.0="n" and ?values.0="v"] assms
  by auto

lemma source_statement_BigEndian_Z_to_n_bytes_succ:
  fixes v :: int
  fixes length :: nat
  shows "BigEndian.Z_to_n_bytes v (Suc length) = (v div 2 ^ (8 * length) mod 2^8 # BigEndian.Z_to_n_bytes v length)"
  using BigEndian.Z_to_n_bytes_succ[where ?len.0="length" and ?value.0="v"]
  by auto

lemma source_statement_BigEndian_eqm_bytes_to_Z_eq:
  fixes n :: nat
  fixes v1 v2 :: "int list"
  assumes "vector_wf n v1" "vector_wf n v2"
  shows "BigEndian.bytes_eqm n v1 v2 \<longrightarrow> BigEndian.n_bytes_to_Z n v1 = BigEndian.n_bytes_to_Z n v2"
  using BigEndian.eqm_bytes_to_Z_eq[where ?n.0="n"] assms
  by auto

lemma source_statement_BigEndian_Z_to_n_bytes_to_Z:
  fixes v :: int
  fixes length :: nat
  shows "BigEndian.n_bytes_to_Z length (BigEndian.Z_to_n_bytes v length) = v mod (2 ^ (8 * length))"
  using BigEndian.Z_to_n_bytes_to_Z[where ?v.0="v" and ?len.0="length"]
  by auto

lemma source_statement_BigEndian_n_bytes_to_Z_range:
  fixes n :: nat
  fixes v :: "int list"
  assumes "vector_wf n v"
  shows "0 \<le> BigEndian.n_bytes_to_Z n v \<and> BigEndian.n_bytes_to_Z n v < 2 ^ (8 * n)"
  using BigEndian.n_bytes_to_Z_range[where ?n.0="n" and ?input_bytes.0="v"] assms
  by auto

lemma source_statement_BigEndian_merge_n_bytes_self:
  fixes n :: nat
  fixes v :: "int list"
  assumes "vector_wf n v"
  shows "BigEndian.merge_n_bytes n v (BigEndian.n_bytes_to_Z n v)"
  using BigEndian.merge_n_bytes_self[where ?n.0="n" and ?values.0="v"] assms
  by auto

lemma source_statement_BigEndian_merge_byte_equiv_merge_n_bytes:
  fixes x y :: int
  shows "Byte.eqm x y \<longleftrightarrow> BigEndian.merge_n_bytes 1 [x] y"
  using BigEndian.merge_byte_equiv_merge_n_bytes[where ?x.0="x" and ?y.0="y"]
  by auto

lemma source_statement_BigEndian_merge_short_equiv_merge_n_bytes:
  fixes x1 x2 y :: int
  shows "BigEndian.merge_short x1 x2 y \<longleftrightarrow> BigEndian.merge_n_bytes 2 [x1, x2] y"
  using BigEndian.merge_short_equiv_merge_n_bytes[where ?x1.0="x1" and ?x2.0="x2" and ?y.0="y"]
  by auto

lemma source_statement_BigEndian_merge_int_equiv_merge_n_bytes:
  fixes x1 x2 x3 x4 y :: int
  shows "BigEndian.merge_int x1 x2 x3 x4 y \<longleftrightarrow> BigEndian.merge_n_bytes 4 [x1, x2, x3, x4] y"
  using BigEndian.merge_int_equiv_merge_n_bytes[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?y.0="y"]
  by auto

lemma source_statement_BigEndian_merge_int64_equiv_merge_n_bytes:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 y :: int
  shows "BigEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow> BigEndian.merge_n_bytes 8 [x1, x2, x3, x4, x5, x6, x7, x8] y"
  using BigEndian.merge_int64_equiv_merge_n_bytes[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?x5.0="x5" and ?x6.0="x6" and ?x7.0="x7" and ?x8.0="x8" and ?y.0="y"]
  by auto

lemma source_statement_BigEndian_merge_short_eqm:
  fixes x1 x2 y1 y2 v :: int
  shows "Byte.eqm x1 y1 \<longrightarrow> Byte.eqm x2 y2 \<longrightarrow> BigEndian.merge_short x1 x2 v \<longrightarrow> BigEndian.merge_short y1 y2 v"
  using BigEndian.merge_short_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?y1.0="y1" and ?y2.0="y2" and ?value.0="v"]
  by auto

lemma source_statement_BigEndian_merge_int_eqm:
  fixes x1 x2 x3 x4 y1 y2 y3 y4 v :: int
  shows "Byte.eqm x1 y1 \<longrightarrow> Byte.eqm x2 y2 \<longrightarrow> Byte.eqm x3 y3 \<longrightarrow> Byte.eqm x4 y4 \<longrightarrow> BigEndian.merge_int x1 x2 x3 x4 v \<longrightarrow> BigEndian.merge_int y1 y2 y3 y4 v"
  using BigEndian.merge_int_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?y1.0="y1" and ?y2.0="y2" and ?y3.0="y3" and ?y4.0="y4" and ?value.0="v"]
  by auto

lemma source_statement_BigEndian_merge_int64_eqm:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 y1 y2 y3 y4 y5 y6 y7 y8 v :: int
  shows "Byte.eqm x1 y1 \<longrightarrow> Byte.eqm x2 y2 \<longrightarrow> Byte.eqm x3 y3 \<longrightarrow> Byte.eqm x4 y4 \<longrightarrow> Byte.eqm x5 y5 \<longrightarrow> Byte.eqm x6 y6 \<longrightarrow> Byte.eqm x7 y7 \<longrightarrow> Byte.eqm x8 y8 \<longrightarrow> BigEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v \<longrightarrow> BigEndian.merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 v"
  using BigEndian.merge_int64_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?x5.0="x5" and ?x6.0="x6" and ?x7.0="x7" and ?x8.0="x8" and ?y1.0="y1" and ?y2.0="y2" and ?y3.0="y3" and ?y4.0="y4" and ?y5.0="y5" and ?y6.0="y6" and ?y7.0="y7" and ?y8.0="y8" and ?value.0="v"]
  by auto

lemma source_statement_BigEndian_merge_short_value_eqm:
  fixes x1 x2 v v' :: int
  shows "v mod 2^16 = v' mod 2^16 \<longrightarrow> BigEndian.merge_short x1 x2 v \<longrightarrow> BigEndian.merge_short x1 x2 v'"
  using BigEndian.merge_short_value_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?value.0="v" and ?value'.0="v'"]
  by auto

lemma source_statement_BigEndian_merge_int_value_eqm:
  fixes x1 x2 x3 x4 v v' :: int
  shows "v mod 2^32 = v' mod 2^32 \<longrightarrow> BigEndian.merge_int x1 x2 x3 x4 v \<longrightarrow> BigEndian.merge_int x1 x2 x3 x4 v'"
  using BigEndian.merge_int_value_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?value.0="v" and ?value'.0="v'"]
  by auto

lemma source_statement_BigEndian_merge_int64_value_eqm:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 v v' :: int
  shows "v mod 2^64 = v' mod 2^64 \<longrightarrow> BigEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v \<longrightarrow> BigEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v'"
  using BigEndian.merge_int64_value_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?x5.0="x5" and ?x6.0="x6" and ?x7.0="x7" and ?x8.0="x8" and ?value.0="v" and ?value'.0="v'"]
  by auto

lemma source_statement_LittleEndian_n_bytes_to_Z_cons:
  fixes b :: int
  fixes n :: nat
  fixes v :: "int list"
  assumes "vector_wf n v"
  shows "LittleEndian.n_bytes_to_Z (Suc n) (b # v) = b mod 2^8 + 2^8 * LittleEndian.n_bytes_to_Z n v"
  using LittleEndian.n_bytes_to_Z_cons[where ?b.0="b" and ?n.0="n" and ?values.0="v"] assms
  by auto

lemma source_statement_LittleEndian_eqm_bytes_to_Z_eq:
  fixes n :: nat
  fixes v1 v2 :: "int list"
  assumes "vector_wf n v1" "vector_wf n v2"
  shows "LittleEndian.bytes_eqm n v1 v2 \<longrightarrow> LittleEndian.n_bytes_to_Z n v1 = LittleEndian.n_bytes_to_Z n v2"
  using LittleEndian.eqm_bytes_to_Z_eq[where ?n.0="n"] assms
  by auto

lemma source_statement_LittleEndian_Z_to_n_bytes_to_Z:
  fixes v :: int
  fixes length :: nat
  shows "LittleEndian.n_bytes_to_Z length (LittleEndian.Z_to_n_bytes v length) = v mod (2 ^ (8 * length))"
  using LittleEndian.Z_to_n_bytes_to_Z[where ?v.0="v" and ?len.0="length"]
  by auto

lemma source_statement_LittleEndian_n_bytes_to_Z_range:
  fixes n :: nat
  fixes v :: "int list"
  assumes "vector_wf n v"
  shows "0 \<le> LittleEndian.n_bytes_to_Z n v \<and> LittleEndian.n_bytes_to_Z n v < 2 ^ (8 * n)"
  using LittleEndian.n_bytes_to_Z_range[where ?n.0="n" and ?input_bytes.0="v"] assms
  by auto

lemma source_statement_LittleEndian_merge_n_bytes_self:
  fixes n :: nat
  fixes v :: "int list"
  assumes "vector_wf n v"
  shows "LittleEndian.merge_n_bytes n v (LittleEndian.n_bytes_to_Z n v)"
  using LittleEndian.merge_n_bytes_self[where ?n.0="n" and ?input_bytes.0="v"] assms
  by auto

lemma source_statement_LittleEndian_merge_byte_equiv_merge_n_bytes:
  fixes x y :: int
  shows "Byte.eqm x y \<longleftrightarrow> LittleEndian.merge_n_bytes 1 [x] y"
  using LittleEndian.merge_byte_equiv_merge_n_bytes[where ?x.0="x" and ?y.0="y"]
  by auto

lemma source_statement_LittleEndian_merge_short_equiv_merge_n_bytes:
  fixes x1 x2 y :: int
  shows "LittleEndian.merge_short x1 x2 y \<longleftrightarrow> LittleEndian.merge_n_bytes 2 [x1, x2] y"
  using LittleEndian.merge_short_equiv_merge_n_bytes[where ?x1.0="x1" and ?x2.0="x2" and ?y.0="y"]
  by auto

lemma source_statement_LittleEndian_merge_int_equiv_merge_n_bytes:
  fixes x1 x2 x3 x4 y :: int
  shows "LittleEndian.merge_int x1 x2 x3 x4 y \<longleftrightarrow> LittleEndian.merge_n_bytes 4 [x1, x2, x3, x4] y"
  using LittleEndian.merge_int_equiv_merge_n_bytes[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?y.0="y"]
  by auto

lemma source_statement_LittleEndian_merge_int64_equiv_merge_n_bytes:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 y :: int
  shows "LittleEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow> LittleEndian.merge_n_bytes 8 [x1, x2, x3, x4, x5, x6, x7, x8] y"
  using LittleEndian.merge_int64_equiv_merge_n_bytes[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?x5.0="x5" and ?x6.0="x6" and ?x7.0="x7" and ?x8.0="x8" and ?y.0="y"]
  by auto

lemma source_statement_LittleEndian_merge_short_eqm:
  fixes x1 x2 y1 y2 v :: int
  shows "Byte.eqm x1 y1 \<longrightarrow> Byte.eqm x2 y2 \<longrightarrow> LittleEndian.merge_short x1 x2 v \<longrightarrow> LittleEndian.merge_short y1 y2 v"
  using LittleEndian.merge_short_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?y1.0="y1" and ?y2.0="y2" and ?value.0="v"]
  by auto

lemma source_statement_LittleEndian_merge_int_eqm:
  fixes x1 x2 x3 x4 y1 y2 y3 y4 v :: int
  shows "Byte.eqm x1 y1 \<longrightarrow> Byte.eqm x2 y2 \<longrightarrow> Byte.eqm x3 y3 \<longrightarrow> Byte.eqm x4 y4 \<longrightarrow> LittleEndian.merge_int x1 x2 x3 x4 v \<longrightarrow> LittleEndian.merge_int y1 y2 y3 y4 v"
  using LittleEndian.merge_int_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?y1.0="y1" and ?y2.0="y2" and ?y3.0="y3" and ?y4.0="y4" and ?value.0="v"]
  by auto

lemma source_statement_LittleEndian_merge_int64_eqm:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 y1 y2 y3 y4 y5 y6 y7 y8 v :: int
  shows "Byte.eqm x1 y1 \<longrightarrow> Byte.eqm x2 y2 \<longrightarrow> Byte.eqm x3 y3 \<longrightarrow> Byte.eqm x4 y4 \<longrightarrow> Byte.eqm x5 y5 \<longrightarrow> Byte.eqm x6 y6 \<longrightarrow> Byte.eqm x7 y7 \<longrightarrow> Byte.eqm x8 y8 \<longrightarrow> LittleEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v \<longrightarrow> LittleEndian.merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 v"
  using LittleEndian.merge_int64_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?x5.0="x5" and ?x6.0="x6" and ?x7.0="x7" and ?x8.0="x8" and ?y1.0="y1" and ?y2.0="y2" and ?y3.0="y3" and ?y4.0="y4" and ?y5.0="y5" and ?y6.0="y6" and ?y7.0="y7" and ?y8.0="y8" and ?value.0="v"]
  by auto

lemma source_statement_LittleEndian_merge_short_value_eqm:
  fixes x1 x2 v v' :: int
  shows "v mod 2^16 = v' mod 2^16 \<longrightarrow> LittleEndian.merge_short x1 x2 v \<longrightarrow> LittleEndian.merge_short x1 x2 v'"
  using LittleEndian.merge_short_value_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?value.0="v" and ?value'.0="v'"]
  by auto

lemma source_statement_LittleEndian_merge_int_value_eqm:
  fixes x1 x2 x3 x4 v v' :: int
  shows "v mod 2^32 = v' mod 2^32 \<longrightarrow> LittleEndian.merge_int x1 x2 x3 x4 v \<longrightarrow> LittleEndian.merge_int x1 x2 x3 x4 v'"
  using LittleEndian.merge_int_value_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?value.0="v" and ?value'.0="v'"]
  by auto

lemma source_statement_LittleEndian_merge_int64_value_eqm:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 v v' :: int
  shows "v mod 2^64 = v' mod 2^64 \<longrightarrow> LittleEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v \<longrightarrow> LittleEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v'"
  using LittleEndian.merge_int64_value_eqm[where ?x1.0="x1" and ?x2.0="x2" and ?x3.0="x3" and ?x4.0="x4" and ?x5.0="x5" and ?x6.0="x6" and ?x7.0="x7" and ?x8.0="x8" and ?value.0="v" and ?value'.0="v'"]
  by auto

end
