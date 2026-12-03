namespace SimpleC.Common.CTypes

inductive Signedness where
  | Signed | Unsigned
  deriving DecidableEq, Repr

inductive IntSize where
  | I8 | I16 | I32 | I64 | I128
  deriving DecidableEq, Repr

inductive CBasicType where
  | CT_void
  | CT_bool
  | CT_int (signedness : Signedness) (size : IntSize)
  | CT_float | CT_double | CT_long_double
  deriving DecidableEq, Repr

export Signedness (Signed Unsigned)
export IntSize (I8 I16 I32 I64 I128)
export CBasicType (CT_void CT_bool CT_int CT_float CT_double CT_long_double)

def int_width : IntSize → Nat
  | I8 => 8
  | I16 => 16
  | I32 => 32
  | I64 => 64
  | I128 => 128

def int_size_bytes : IntSize → Nat
  | I8 => 1
  | I16 => 2
  | I32 => 4
  | I64 => 8
  | I128 => 16

def int_width_Z (i : IntSize) : Int := Int.ofNat (int_width i)

def max_int (s : Signedness) (i : IntSize) : Int :=
  match s with
  | Signed => 2 ^ (int_width_Z i - 1).toNat - 1
  | Unsigned => 2 ^ (int_width i) - 1

def min_int (s : Signedness) (i : IntSize) : Int :=
  match s with
  | Signed => -(2 ^ (int_width_Z i - 1).toNat)
  | Unsigned => 0

end SimpleC.Common.CTypes
