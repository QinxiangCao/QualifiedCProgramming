import SimpleC.ASRT.AsrtDef
import SimpleC.CSE.CStateDef
import SimpleC.CoreLang.CTypes
import SimpleC.SL.SeparationLogic

namespace SimpleC.CSE.AsrtDenote

open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.Mem SimpleC.SL.SeparationLogic

/-- All source `Ctype_to_expr_type` cases reduce to the integer expression type. -/
def poly_store (ty : SimpleCtype) : addr → SimpleC.ASRT.ExprDef.teval (SimpleC.ASRT.AsrtDef.Ctype_to_expr_type ty) → mem → Prop :=
  match ty with
  | CT_basic CT_bool => CRules.store_bool
  | CT_basic (CT_int Signed I8) => CRules.store_char
  | CT_basic (CT_int Signed I16) => CRules.store_short
  | CT_basic (CT_int Signed I32) => CRules.store_int
  | CT_basic (CT_int Signed I64) => CRules.store_int64
  | CT_basic (CT_int Signed I128) => CRules.store_int128
  | CT_basic (CT_int Unsigned I8) => CRules.store_uchar
  | CT_basic (CT_int Unsigned I16) => CRules.store_ushort
  | CT_basic (CT_int Unsigned I32) => CRules.store_uint
  | CT_basic (CT_int Unsigned I64) => CRules.store_uint64
  | CT_basic (CT_int Unsigned I128) => CRules.store_uint128
  | CT_pointer _ => CRules.store_ptr
  | _ => CRules.Invalid_store

def poly_undef_store : SimpleCtype → addr → mem → Prop
  | CT_basic CT_bool => CRules.undef_store_bool
  | CT_basic (CT_int Signed I8) => CRules.undef_store_char
  | CT_basic (CT_int Signed I16) => CRules.undef_store_short
  | CT_basic (CT_int Signed I32) => CRules.undef_store_int
  | CT_basic (CT_int Signed I64) => CRules.undef_store_int64
  | CT_basic (CT_int Signed I128) => CRules.undef_store_int128
  | CT_basic (CT_int Unsigned I8) => CRules.undef_store_uchar
  | CT_basic (CT_int Unsigned I16) => CRules.undef_store_ushort
  | CT_basic (CT_int Unsigned I32) => CRules.undef_store_uint
  | CT_basic (CT_int Unsigned I64) => CRules.undef_store_uint64
  | CT_basic (CT_int Unsigned I128) => CRules.undef_store_uint128
  | CT_pointer _ => CRules.undef_store_ptr
  | _ => CRules.Invalid_undef_store

open SimpleC.ASRT.ExprDef SimpleC.ASRT.AsrtDef SimpleC.CSE.CStateDef

def local_denote (J : asgn) : «local» → VarsAddrType → Prop
  | Avar i v, vars =>
    match eeval J v with
    | some a => vars i = some a
    | none => False

def local_list_denote (J : asgn) (l : List «local») (vars : VarsAddrType) : Prop :=
  ∀ v ∈ l, local_denote J v vars

def sep_denote (J : asgn) : Separation → mem → Prop
  | DataAt addr t v, m =>
    match eeval J addr, eeval J v with
    | some a, some b => poly_store t a b m
    | _, _ => False
  | UndefDataAt addr t, m =>
    match eeval J addr with
    | some a => poly_undef_store t a m
    | none => False
  | SepPred e, m =>
    match eeval J e with
    | some p => p m
    | none => False

def sep_list_denote (J : asgn) : List Separation → mem → Prop
  | [], m => mem_empty m
  | s :: l, m => ∃ m₁ m₂, mem_join m₁ m₂ m ∧ sep_denote J s m₁ ∧ sep_list_denote J l m₂

end SimpleC.CSE.AsrtDenote
