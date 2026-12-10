theory CArch_Source_Bodies_Test imports "SimpleC_SL.CArch" begin
lemma source_body_Arch32_ptr_size:
  shows "Arch32.ptr_size = 4"
  by (simp add: Arch32.ptr_size_def)

lemma source_body_Arch32_ptr_align:
  shows "Arch32.ptr_align = 4"
  by (simp add: Arch32.ptr_align_def)

lemma source_body_Arch32_addr_max_unsigned:
  shows "Arch32.addr_max_unsigned = Int.max_unsigned"
  by (simp add: Arch32.addr_max_unsigned_def)

lemma source_body_Arch32_ptr_size_Z:
  shows "Arch32.ptr_size_Z = int Arch32.ptr_size"
  by (simp add: Arch32.ptr_size_Z_def)

lemma source_body_Arch32_ptr_width_Z:
  shows "Arch32.ptr_width_Z = 8 * Arch32.ptr_size_Z"
  by (simp add: Arch32.ptr_width_Z_def)

lemma source_body_Arch32_aligned:
  fixes align p :: int
  shows "Arch32.aligned align p \<longleftrightarrow> p mod align = 0"
  by (simp add: Arch32.aligned_def)

lemma source_body_Arch32_valid_addr_range:
  fixes p len :: int
  shows "Arch32.valid_addr_range p len \<longleftrightarrow> 0 \<le> p \<and> 0 \<le> len \<and> p + len - 1 \<le> Arch32.addr_max_unsigned"
  by (simp add: Arch32.valid_addr_range_def)

lemma source_body_Arch32_valid_object:
  fixes p len align :: int
  shows "Arch32.valid_object p len align \<longleftrightarrow> Arch32.valid_addr_range p len \<and> Arch32.aligned align p"
  by (simp add: Arch32.valid_object_def)

lemma source_body_Arch32_valid_ptr_value:
  fixes v :: int
  shows "Arch32.valid_ptr_value v \<longleftrightarrow> 0 \<le> v \<and> v \<le> Arch32.addr_max_unsigned"
  by (simp add: Arch32.valid_ptr_value_def)

lemma source_body_Arch64_ptr_size:
  shows "Arch64.ptr_size = 8"
  by (simp add: Arch64.ptr_size_def)

lemma source_body_Arch64_ptr_align:
  shows "Arch64.ptr_align = 8"
  by (simp add: Arch64.ptr_align_def)

lemma source_body_Arch64_addr_max_unsigned:
  shows "Arch64.addr_max_unsigned = Int64.max_unsigned"
  by (simp add: Arch64.addr_max_unsigned_def)

lemma source_body_Arch64_ptr_size_Z:
  shows "Arch64.ptr_size_Z = int Arch64.ptr_size"
  by (simp add: Arch64.ptr_size_Z_def)

lemma source_body_Arch64_ptr_width_Z:
  shows "Arch64.ptr_width_Z = 8 * Arch64.ptr_size_Z"
  by (simp add: Arch64.ptr_width_Z_def)

lemma source_body_Arch64_aligned:
  fixes align p :: int
  shows "Arch64.aligned align p \<longleftrightarrow> p mod align = 0"
  by (simp add: Arch64.aligned_def)

lemma source_body_Arch64_valid_addr_range:
  fixes p len :: int
  shows "Arch64.valid_addr_range p len \<longleftrightarrow> 0 \<le> p \<and> 0 \<le> len \<and> p + len - 1 \<le> Arch64.addr_max_unsigned"
  by (simp add: Arch64.valid_addr_range_def)

lemma source_body_Arch64_valid_object:
  fixes p len align :: int
  shows "Arch64.valid_object p len align \<longleftrightarrow> Arch64.valid_addr_range p len \<and> Arch64.aligned align p"
  by (simp add: Arch64.valid_object_def)

lemma source_body_Arch64_valid_ptr_value:
  fixes v :: int
  shows "Arch64.valid_ptr_value v \<longleftrightarrow> 0 \<le> v \<and> v \<le> Arch64.addr_max_unsigned"
  by (simp add: Arch64.valid_ptr_value_def)

lemma source_body_BigEndian_merge_n_bytes:
  fixes x :: int
  fixes n :: nat and v :: "int list"
  assumes "vector_wf n v"
  shows "BigEndian.merge_n_bytes n v x \<longleftrightarrow> x mod (2 ^ (8 * n)) = BigEndian.n_bytes_to_Z n v"
  using assms
  by (simp add: BigEndian.merge_n_bytes_def)

lemma source_body_BigEndian_merge_short:
  fixes x1 x2 y :: int
  shows "BigEndian.merge_short x1 x2 y \<longleftrightarrow> y mod (2^16) = x1 mod (2^8) * (2^8) + x2 mod (2^8)"
  by (simp add: BigEndian.merge_short_def)

lemma source_body_BigEndian_merge_int:
  fixes x1 x2 x3 x4 y :: int
  shows "BigEndian.merge_int x1 x2 x3 x4 y \<longleftrightarrow> y mod (2^32) = x1 mod (2^8) * (2^24) + x2 mod (2^8) * (2^16) + x3 mod (2^8) * (2^8) + x4 mod (2^8)"
  by (simp add: BigEndian.merge_int_def)

lemma source_body_BigEndian_merge_int64:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 y :: int
  shows "BigEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow> y mod (2^64) = x1 mod (2^8) * (2^56) + x2 mod (2^8) * (2^48) + x3 mod (2^8) * (2^40) + x4 mod (2^8) * (2^32) + x5 mod (2^8) * (2^24) + x6 mod (2^8) * (2^16) + x7 mod (2^8) * (2^8) + x8 mod (2^8)"
  by (simp add: BigEndian.merge_int64_def)

lemma source_body_LittleEndian_merge_n_bytes:
  fixes x :: int
  fixes n :: nat and v :: "int list"
  assumes "vector_wf n v"
  shows "LittleEndian.merge_n_bytes n v x \<longleftrightarrow> x mod (2 ^ (8 * n)) = LittleEndian.n_bytes_to_Z n v"
  using assms
  by (simp add: LittleEndian.merge_n_bytes_def)

lemma source_body_LittleEndian_merge_short:
  fixes x1 x2 y :: int
  shows "LittleEndian.merge_short x1 x2 y \<longleftrightarrow> y mod (2^16) = x1 mod (2^8) + x2 mod (2^8) * (2^8)"
  by (simp add: LittleEndian.merge_short_def)

lemma source_body_LittleEndian_merge_int:
  fixes x1 x2 x3 x4 y :: int
  shows "LittleEndian.merge_int x1 x2 x3 x4 y \<longleftrightarrow> y mod (2^32) = x1 mod (2^8) + x2 mod (2^8) * (2^8) + x3 mod (2^8) * (2^16) + x4 mod (2^8) * (2^24)"
  by (simp add: LittleEndian.merge_int_def)

lemma source_body_LittleEndian_merge_int64:
  fixes x1 x2 x3 x4 x5 x6 x7 x8 y :: int
  shows "LittleEndian.merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow> y mod (2^64) = x1 mod (2^8) + x2 mod (2^8) * (2^8) + x3 mod (2^8) * (2^16) + x4 mod (2^8) * (2^24) + x5 mod (2^8) * (2^32) + x6 mod (2^8) * (2^40) + x7 mod (2^8) * (2^48) + x8 mod (2^8) * (2^56)"
  by (simp add: LittleEndian.merge_int64_def)

end
