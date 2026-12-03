import SimpleC.Common.CTypes

namespace SimpleC.CoreLang.CTypes

open SimpleC.Common.CTypes

inductive FieldName where
  | CFN_named (name : String)
  | CFN_unnamed (id : Int)
  deriving DecidableEq, Repr

inductive TypeName where
  | CTN_named (name : String)
  | CTN_unnamed (id : Int)
  deriving DecidableEq, Repr

inductive SimpleCtype where
  | CT_basic (type : CBasicType)
  | CT_pointer (type : SimpleCtype)
  | CT_array (type : SimpleCtype) (length : Option Int)
  | CT_function (result : SimpleCtype) (parameters : List SimpleCtype)
  | CT_struct (name : TypeName) (level : Nat)
  | CT_union (name : TypeName) (level : Nat)
  | CT_enum (name : TypeName) (level : Nat)
  | CT_alias (name : String) (level : Nat)
  deriving Repr

export FieldName (CFN_named CFN_unnamed)
export TypeName (CTN_named CTN_unnamed)
export SimpleCtype (CT_basic CT_pointer CT_array CT_function CT_struct CT_union CT_enum CT_alias)

/-! Lean counterparts of Rocq's `SimpleCtypeNotations`. Constructors use ordinary
application: `ptr (fn [i32] i32)` corresponds to Rocq's `( *fn (i32) i32)%ctype`. -/
namespace SimpleCtypeNotations

abbrev i8 := CT_basic (CT_int Signed I8)
abbrev i16 := CT_basic (CT_int Signed I16)
abbrev i32 := CT_basic (CT_int Signed I32)
abbrev i64 := CT_basic (CT_int Signed I64)
abbrev u8 := CT_basic (CT_int Unsigned I8)
abbrev u16 := CT_basic (CT_int Unsigned I16)
abbrev u32 := CT_basic (CT_int Unsigned I32)
abbrev u64 := CT_basic (CT_int Unsigned I64)
abbrev void := CT_basic CT_void
abbrev cbool := CT_basic CT_bool
abbrev ptr := CT_pointer
abbrev array := CT_array
abbrev fn (parameters : List SimpleCtype) (result : SimpleCtype) :=
  CT_function result parameters
abbrev structType (name : String) := CT_struct (CTN_named name) 0
abbrev unionType (name : String) := CT_union (CTN_named name) 0
abbrev enumType (name : String) := CT_enum (CTN_named name) 0

end SimpleCtypeNotations

def is_integral_type : SimpleCtype → Bool
  | CT_basic CT_bool | CT_basic (CT_int _ _) => true
  | _ => false

def is_pointer_type : SimpleCtype → Bool
  | CT_pointer _ => true
  | _ => false

def is_arith_type : SimpleCtype → Bool
  | CT_basic t => match t with
    | CT_bool | CT_int _ _ | CT_float | CT_double | CT_long_double => true
    | CT_void => false
  | _ => false

end SimpleC.CoreLang.CTypes
