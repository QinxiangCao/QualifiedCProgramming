theory Foundation_Interface_Test
  imports SimpleC_SL.FloatLib SimpleC_SL.CNotation SimpleC_SL.IntLib
begin

lemma payload_carriers:
  "fp32_nan_payload = (Num.One::positive) \<and>
   fp64_nan_payload = (Num.One::positive) \<and>
   fp128_nan_payload = (Num.One::positive)"
  by (simp add: fp32_nan_payload_def fp64_nan_payload_def fp128_nan_payload_def)

lemma nan_pl_boundary:
  "\<not> qcp_nan_pl 1 Num.One \<and> qcp_nan_pl 2 Num.One \<and>
   \<not> qcp_nan_pl 2 (Num.Bit1 Num.One) \<and> qcp_nan_pl 3 (Num.Bit1 Num.One)"
  by (simp add: qcp_nan_pl_def)

lemma addr_destruct_order:
  fixes x y :: addr
  shows "x = y \<or> x \<noteq> y"
  apply (addr_destruct x y)
  apply (rule disjI1, assumption)
  apply (rule disjI2, assumption)
  done

lemma addr_destruct_does_not_close_branches:
  fixes x :: addr
  shows "x = x"
  apply (addr_destruct x x)
  apply (rule refl)
  apply (rule refl)
  done

lemma memory_update_list_left_overwrites:
  "mem_update_list empty_mem [p,p] [Some 1,Some 2] p = value 1"
  by (simp add: mem_byte_update_def)

lemma memory_update_list_short_input:
  "mem_update_list empty_mem [p,q] [Some 1] q = (if q=p then value 1 else Noperm)"
  by (simp add: mem_byte_update_def empty_mem_def)

lemma negative_exponent:
  "unsigned_last_nbits (-3) (-1) = -3"
  by (simp add: unsigned_last_nbits_def pow2_def zpow_def)

lemma signed_byte_boundary:
  "unsigned_last_nbits (-1) 8 = 255 \<and> signed_last_nbits 255 8 = -1"
  by (simp add: unsigned_last_nbits_def signed_last_nbits_def pow2_def zpow_def)

interpretation source32: CNotationSig_Internal
  "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0"
  "\<lambda>_. 1" 4 4 "Int.max_unsigned" "\<lambda>_ _. True" "\<lambda>_ _. True"
  by unfold_locales (auto simp: Proper_def respectful_def Int.max_unsigned_def Int.modulus_def
      intro!: exI[where x="2::nat"])

lemma alignment8_support:
  fixes p :: int
  assumes "p mod 8 = 0"
  shows "p mod 4 = 0"
  using Arch64.ptr_aligned_aligned_4[of p] assms
  by (simp add: Arch64.aligned_def Arch64.ptr_align_def)

interpretation source64: CNotationSig_Internal
  "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0"
  "\<lambda>_. 1" 8 8 "Int64.max_unsigned" "\<lambda>_ _. True" "\<lambda>_ _. True"
  by unfold_locales (auto simp: Proper_def respectful_def Int.max_unsigned_def Int.modulus_def
      Int64.max_unsigned_def Int64.modulus_def intro: alignment8_support
      intro!: exI[where x="3::nat"])

lemma architecture_instances_separate:
  "source32.sizeof_front_end_type FET_ptr = 4 \<and>
   source64.sizeof_front_end_type FET_ptr = 8"
  by (simp add: c_layout_operations_Internal.sizeof_front_end_type_def
      c_size_parameters_Internal.sizeof_front_end_type_of_ptr_size.simps)

ML \<open>
  val _ = List.app (fn th => if Thm.nprems_of th = 0 then ()
    else error "Architecture computation requires unrelated laws")
    [@{thm CArch_Operations.ptr_size_Z_def}, @{thm CArch_Operations.ptr_width_Z_def},
     @{thm CArch_Operations.aligned_def}, @{thm CArch_Operations.valid_addr_range_def}];
\<close>

end
