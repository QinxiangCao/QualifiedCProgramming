theory Integers_Test
  imports CompCert_Lib.Integers
begin

lemma comparison_constructors_are_distinct:
  "Ceq \<noteq> Cne \<and> Clt \<noteq> Cle \<and> Cgt \<noteq> Cge"
  by simp

lemma repr_and_signed_boundaries:
  "Int.unsigned (Int.repr (-1)) = 4294967295 \<and>
   Int.signed (Int.repr 2147483648) = -2147483648 \<and>
   Byte.unsigned (Byte.repr 256) = 0 \<and>
   Int64.unsigned (Int64.repr (-1)) = 18446744073709551615"
  by (simp add: Int.unsigned_repr_eq Int.signed_repr_eq
      Byte.unsigned_repr_eq Int64.unsigned_repr_eq
      Int.modulus_def Int.half_modulus_def Byte.modulus_def Int64.modulus_def)

lemma make_int_record_adapter:
  fixes x :: "32 Make.int"
  shows "Make.intval x = Int.unsigned x \<and>
    0 \<le> Make.intval x \<and> Make.intval x < Int.modulus"
  using Int.intrange[of x]
  by (simp add: Int.unsigned_def)

lemma make_int_guarded_constructor:
  assumes "0 \<le> z" "z < Int.modulus"
  shows "Make.intval (Int.mkint z) = z"
  by (rule Int.mkint_valid) (use assms in linarith)+

lemma invalid_record_value_enters_through_repr:
  "Int.repr (-1) = Int.mkint ((-1) mod Int.modulus) \<and>
   Make.intval (Int.repr (-1)) = Int.modulus - 1"
  by (simp add: Int.repr_def Int.Z_mod_modulus_def Int.unsigned_repr_eq
      Int.modulus_def Int.intval_def Int.mkint_def uint_word_of_int)

lemma signed_division_keeps_compcert_direction:
  "Int.signed (Int.divs (Int.repr (-7)) (Int.repr 3)) = -2 \<and>
   Int.signed (Int.mods (Int.repr (-7)) (Int.repr 3)) = -1"
  by (simp add: Int.divs_def Int.mods_def Int.signed_repr_eq
      Int.modulus_def Int.half_modulus_def zquot_def signed_divide_int_def zrem_as_difference)

lemma zero_divisor_and_oversized_shift:
  "Int.unsigned (Int.divs (Int.repr 7) Int.zero) = 0 \<and>
   Int.signed (Int.mods (Int.repr (-7)) Int.zero) = -7 \<and>
   Int.unsigned (Int.shl Int.one (Int.repr 32)) = 0 \<and>
   Int.unsigned (Int.shru (Int.repr 7) (Int.repr 32)) = 0"
  by (simp add: Int.divs_def Int.mods_def Int.shl_def Int.shru_def
      Int.unsigned_repr_eq Int.signed_repr_eq Int.modulus_def
      Int.half_modulus_def zquot_def signed_divide_int_def zrem_as_difference Int.zero_def Int.one_def)

lemma shift_rotate_and_high_multiply:
  "Int.unsigned (Int.shl (Int.repr 1) (Int.repr 31)) = 2147483648 \<and>
   Int.unsigned (Int.shru (Int.repr 2147483648) (Int.repr 31)) = 1 \<and>
   Int.unsigned (Int.rol (Int.repr 1) (Int.repr 1)) = 2 \<and>
   Int.unsigned (Int.mulhu (Int.repr 65536) (Int.repr 65536)) = 1"
  by (simp add: Int.shl_def Int.shru_def Int.rol_def Int.mulhu_def
      Int.one_bits_def Int.unsigned_repr_eq Int.modulus_def Int.zwordsize_def)

lemma sign_and_zero_extension_examples:
  "Int.unsigned (Int.zero_ext 8 (Int.repr 511)) = 255 \<and>
   Int.signed (Int.sign_ext 8 (Int.repr 255)) = -1"
  by (simp add: Int.zero_ext_def Int.sign_ext_def
      Int.unsigned_repr_eq Int.signed_repr_eq Int.modulus_def
      Int.half_modulus_def Zbits.Zzero_ext_mod Zbits.Zsign_ext_def two_p_def)

lemma signed_high_multiply_example:
  "Int.unsigned (Int.mulhs (Int.repr (-1)) (Int.repr (-1))) = 0"
  by (simp add: Int.mulhs_def Int.signed_repr_eq Int.unsigned_repr_eq
      Int.modulus_def Int.half_modulus_def)

lemma int64_high_low_word_roundtrip:
  "Int64.loword (Int64.ofwords (Int.repr 1) (Int.repr 2)) = Int.repr 2 \<and>
   Int64.hiword (Int64.ofwords (Int.repr 1) (Int.repr 2)) = Int.repr 1"
  by (simp add: Int64.lo_ofwords Int64.hi_ofwords)

lemma one_bits_reconstructs_value:
  "Int.int_of_one_bits (Int.one_bits (Int.repr 5)) = Int.repr 5"
  using Int.one_bits_decomp[of "Int.repr 5"] by simp

interpretation Width16: Make 16 "TYPE(16)"
  by unfold_locales simp_all

lemma additional_width_roundtrip:
  "Width16.unsigned (Width16.repr 65537) = 1"
  by (simp add: Width16.unsigned_repr_eq Width16.modulus_def)

text \<open>The source record name is a transparent representation, not a new
  carrier or a strengthened range assumption.\<close>

lemma source_int_type_is_word:
  "(x :: 32 Make.int) = (x :: 32 word)"
  by (rule refl)

context Make
begin
lemma source_int_guarded_constructor:
  assumes "-1 < z" "z < modulus"
  shows "intval (mkint z :: 'w Make.int) = z"
  by (rule mkint_valid[OF assms])
end

lemma zero_modulus_not_excluded:
  "eqmod 0 a b \<longleftrightarrow> a = b"
  by (simp add: eqmod_def)

lemma independent_modulus_instances:
  "eqmod 2 2 0 \<and> \<not> eqmod 3 2 0"
  unfolding eqmod_def by presburger

end
