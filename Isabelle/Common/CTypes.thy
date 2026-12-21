theory CTypes
  imports Main
begin

text \<open>
  Rocq: Rocq/Common/CTypes.v
  Rocq SHA-256: 1e8f159790457d11cb54e4b732eb7ce688731678aebf8141d628308aca215c43

  Equality decisions return a Boolean in HOL.  This preserves the branch
  selected by Rocq's proof-carrying EqDec values; equality proofs themselves
  are not observable in this library.
\<close>

datatype (plugins del: "quickcheck") Signedness = Signed | Unsigned

datatype (plugins del: "quickcheck") IntSize = I8 | I16 | I32 | I64 | I128

datatype (plugins del: "quickcheck") CBasicType =
    CT_void
  | CT_bool
  | CT_int Signedness IntSize
  | CT_float
  | CT_double
  | CT_long_double

fun Signedness_eqdec :: "Signedness \<Rightarrow> Signedness \<Rightarrow> bool" where
  "Signedness_eqdec Signed Signed = True"
| "Signedness_eqdec Unsigned Unsigned = True"
| "Signedness_eqdec _ _ = False"

lemma Signedness_eqdec_eq [simp]:
  "Signedness_eqdec x y \<longleftrightarrow> x = y"
  by (cases x; cases y; simp)

fun IntSize_eqdec :: "IntSize \<Rightarrow> IntSize \<Rightarrow> bool" where
  "IntSize_eqdec I8 I8 = True"
| "IntSize_eqdec I16 I16 = True"
| "IntSize_eqdec I32 I32 = True"
| "IntSize_eqdec I64 I64 = True"
| "IntSize_eqdec I128 I128 = True"
| "IntSize_eqdec _ _ = False"

lemma IntSize_eqdec_eq [simp]:
  "IntSize_eqdec x y \<longleftrightarrow> x = y"
  by (cases x; cases y; simp)

fun CBasicType_eqdec :: "CBasicType \<Rightarrow> CBasicType \<Rightarrow> bool" where
  "CBasicType_eqdec CT_void CT_void = True"
| "CBasicType_eqdec CT_bool CT_bool = True"
| "CBasicType_eqdec CT_float CT_float = True"
| "CBasicType_eqdec CT_double CT_double = True"
| "CBasicType_eqdec CT_long_double CT_long_double = True"
| "CBasicType_eqdec (CT_int s1 i1) (CT_int s2 i2) =
    (Signedness_eqdec s1 s2 \<and> IntSize_eqdec i1 i2)"
| "CBasicType_eqdec _ _ = False"

lemma CBasicType_eqdec_eq [simp]:
  "CBasicType_eqdec x y \<longleftrightarrow> x = y"
  by (cases x; cases y; simp)

locale Signedness
begin

fun eqb :: "Signedness \<Rightarrow> Signedness \<Rightarrow> bool" where
  "eqb Signed Signed = True"
| "eqb Unsigned Unsigned = True"
| "eqb _ _ = False"

lemma eqb_eq [simp]: "eqb x y \<longleftrightarrow> x = y"
  by (cases x; cases y; simp)

end

locale IntSize
begin

fun eqb :: "IntSize \<Rightarrow> IntSize \<Rightarrow> bool" where
  "eqb I8 I8 = True"
| "eqb I16 I16 = True"
| "eqb I32 I32 = True"
| "eqb I64 I64 = True"
| "eqb I128 I128 = True"
| "eqb _ _ = False"

lemma eqb_eq [simp]: "eqb x y \<longleftrightarrow> x = y"
  by (cases x; cases y; simp)

end

locale CBasicType
begin

fun eqb :: "CBasicType \<Rightarrow> CBasicType \<Rightarrow> bool" where
  "eqb CT_void CT_void = True"
| "eqb CT_bool CT_bool = True"
| "eqb CT_float CT_float = True"
| "eqb CT_double CT_double = True"
| "eqb CT_long_double CT_long_double = True"
| "eqb (CT_int s1 i1) (CT_int s2 i2) =
    (Signedness.eqb s1 s2 \<and> IntSize.eqb i1 i2)"
| "eqb _ _ = False"

lemma eqb_eq [simp]: "eqb x y \<longleftrightarrow> x = y"
  by (cases x; cases y; simp add: Signedness.eqb_eq IntSize.eqb_eq)

end

fun int_width :: "IntSize \<Rightarrow> nat" where
  "int_width I8 = 8"
| "int_width I16 = 16"
| "int_width I32 = 32"
| "int_width I64 = 64"
| "int_width I128 = 128"

definition int_width_Z :: "IntSize \<Rightarrow> int" where
  "int_width_Z i = int (int_width i)"

fun int_size_bytes :: "IntSize \<Rightarrow> nat" where
  "int_size_bytes I8 = 1"
| "int_size_bytes I16 = 2"
| "int_size_bytes I32 = 4"
| "int_size_bytes I64 = 8"
| "int_size_bytes I128 = 16"

fun max_int :: "Signedness \<Rightarrow> IntSize \<Rightarrow> int" where
  "max_int Signed I8 = 2 ^ 7 - 1"
| "max_int Unsigned I8 = 2 ^ 8 - 1"
| "max_int Signed I16 = 2 ^ 15 - 1"
| "max_int Unsigned I16 = 2 ^ 16 - 1"
| "max_int Signed I32 = 2 ^ 31 - 1"
| "max_int Unsigned I32 = 2 ^ 32 - 1"
| "max_int Signed I64 = 2 ^ 63 - 1"
| "max_int Unsigned I64 = 2 ^ 64 - 1"
| "max_int Signed I128 = 2 ^ 127 - 1"
| "max_int Unsigned I128 = 2 ^ 128 - 1"

fun min_int :: "Signedness \<Rightarrow> IntSize \<Rightarrow> int" where
  "min_int Signed I8 = - (2 ^ 7)"
| "min_int Signed I16 = - (2 ^ 15)"
| "min_int Signed I32 = - (2 ^ 31)"
| "min_int Signed I64 = - (2 ^ 63)"
| "min_int Signed I128 = - (2 ^ 127)"
| "min_int Unsigned _ = 0"

end
