theory CTypes_Test
  imports SimpleC_Common.CTypes
begin

lemma Signedness_decisions:
  "Signedness_eqdec x y \<longleftrightarrow> x = y"
  "Signedness.eqb x y \<longleftrightarrow> x = y"
  apply (rule Signedness_eqdec_eq)
  apply (rule Signedness.eqb_eq)
  done

lemma IntSize_decisions:
  "IntSize_eqdec x y \<longleftrightarrow> x = y"
  "IntSize.eqb x y \<longleftrightarrow> x = y"
  apply (rule IntSize_eqdec_eq)
  apply (rule IntSize.eqb_eq)
  done

lemma CBasicType_decisions:
  "CBasicType_eqdec x y \<longleftrightarrow> x = y"
  "CBasicType.eqb x y \<longleftrightarrow> x = y"
  apply (rule CBasicType_eqdec_eq)
  apply (rule CBasicType.eqb_eq)
  done

lemma widths:
  "map int_width [I8, I16, I32, I64] = [8, 16, 32, 64]"
  "map int_width_Z [I8, I16, I32, I64] = [8, 16, 32, 64]"
  "map int_size_bytes [I8, I16, I32, I64] = [1, 2, 4, 8]"
  by (simp_all only: list.map int_width.simps int_width_Z_def
      int_size_bytes.simps of_nat_numeral)

lemma signed_bounds:
  "map (max_int Signed) [I8, I16, I32, I64] =
    [2^7-1, 2^15-1, 2^31-1, 2^63-1]"
  "map (min_int Signed) [I8, I16, I32, I64] =
    [- (2^7), - (2^15), - (2^31), - (2^63)]"
  by (simp_all only: list.map max_int.simps min_int.simps)

lemma unsigned_bounds:
  "map (max_int Unsigned) [I8, I16, I32, I64] =
    [2^8-1, 2^16-1, 2^32-1, 2^64-1]"
  "map (min_int Unsigned) [I8, I16, I32, I64] = [0, 0, 0, 0]"
  by (simp_all only: list.map max_int.simps min_int.simps)

end
