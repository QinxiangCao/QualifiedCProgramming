import DefaultsPriorityFixture
import SimpleC.SL.LeanPrinterPrelude
import Lean.Util.CollectAxioms

import SimpleC.SL.Variadic

open AUXLib SimpleC.SL.SeparationLogic
open scoped CoqZ

-- Default values are Lean's standard class, never a second printer-local class.
example : (default : Unit) = () := rfl
example : (default : Bool) = false := rfl
example : (default : Nat) = 0 := rfl
example : (default : Int) = 0 := rfl
example : (default : String) = "" := rfl
example : (default : AUXLib.positive) = AUXLib.positive.xH := rfl
example : (default : Coq.Numbers.BinNums.positive) = Coq.Numbers.BinNums.positive.xH := rfl
example : (default : SimpleC.SL.StringLib.CoqAscii) = (0 : UInt8) := rfl
example : (default : SimpleC.SL.StringLib.CoqString) = [] := rfl
example {A : Type u} : (default : List A) = [] := rfl
example {A : Type u} : (default : Option A) = none := rfl
example {A : Type u} {B : Type v} [Inhabited A] [Inhabited B] :
    (default : A × B) = (default, default) := rfl
example {A : Type u} {B : Type v} [Inhabited A] :
    (default : Sum A B) = Sum.inl default := rfl
example : (default : Sum DefaultsPriorityFixture.Payload Bool) = Sum.inr true := rfl
example {A : Sort u} {B : Sort v} [Inhabited B] (a : A) :
    (default : A → B) a = default := rfl
example (prec emax : Int) :
    (default : Flocq.IEEE754.Binary.binary_float prec emax) =
      Flocq.IEEE754.Binary.B754_zero false := rfl
example : Inhabited SimpleC.SL.FloatLib.fp32 := inferInstance
example : Inhabited SimpleC.SL.FloatLib.fp64 := inferInstance
example : Inhabited SimpleC.SL.FloatLib.fp128 := inferInstance
example : (default : SimpleC.SL.FloatLib.fp32) = Flocq.IEEE754.Binary.B754_zero false := rfl
example : (default : SimpleC.SL.FloatLib.fp64) = Flocq.IEEE754.Binary.B754_zero false := rfl
example : (default : SimpleC.SL.FloatLib.fp128) = Flocq.IEEE754.Binary.B754_zero false := rfl
example (A : Type u) : True := by
  fail_if_success have : Inhabited A := inferInstance
  trivial

-- Function-valued annotation operations use Lean's native declarations.
example : Forall2 Eq ([1, 2] : List Int) [1, 2] :=
  .cons rfl (.cons rfl .nil)
example : Forall (LE.le (α := Int) 0) [0, 1] := .cons (by decide) (.cons (by decide) .nil)
example : Forall (GE.ge (α := Int) 2) [0, 1] := .cons (by decide) (.cons (by decide) .nil)
example : List.map (fun x : Int => x + 1) [1, 2] = [2, 3] := rfl
example : List.map (Int.add 48) [0, 1] = [48, 49] := rfl
example : hd (0 : Int) [] = 0 := rfl
example : hd (0 : Int) [1, 2] = 1 := rfl
example : repeat_Z (1 : Int) (-1) = [] := rfl
example : repeat_Z (1 : Int) 3 = [1, 1, 1] := rfl
example : ListLib.sum [1, 2] = 3 := rfl
example : (2 : Int) ^ (-1 : Int) = 0 := rfl
example : (2 : Int) ^ (0 : Int) = 1 := rfl
example : (2 : Int) ^ (3 : Int) = 8 := rfl
example : (2 : Int) ^ (3 : Nat) = 8 := rfl

private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules.IntArray2
private noncomputable abbrev int64PtrArray2 := naive_C_Rules.Int64PtrArray2

-- Bare and negative literals must elaborate through the facade's element type.
noncomputable example (p : Int) : naive_C_Rules.expr :=
  intArray.seg p 0 1 (replace_Znth 0 1 [-1])
noncomputable example (p : Int) : naive_C_Rules.expr :=
  intArray2.full p 1 2 [[1, -1]]
noncomputable example (p : Int) : naive_C_Rules.expr :=
  int64PtrArray2.full p 1 [[1, -1]]
noncomputable example (p : Int) : naive_C_Rules.expr :=
  naive_C_Rules.CharArray2.mixed_full p 1 2 [[some 1, none]]
noncomputable example (p : Int) : naive_C_Rules64.expr :=
  naive_C_Rules64.IntArray2.full p 1 2 [[1, -1]]
noncomputable example (p : Int) : Snaive_C_Rules64.expr :=
  Snaive_C_Rules64.Int64PtrArray2.full p 1 [[1, -1]]

open Lean Elab Command in
run_cmd do
  for name in #[``SimpleC.SL.FloatLib.binary_float_inhabited,
      ``AUXLib.positive_inhabited, ``Coq.Numbers.BinNums.positive_inhabited,
      ``AUXLib.inhabited_sum] do
    let axioms ← collectAxioms name
    unless axioms.isEmpty do
      throwError "the constructor-based default {name} must not use axioms: {axioms}"

namespace VariadicPrinterTests
open SimpleC.SL.Variadic SimpleC.SL.FunAssertion
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes

example : va_at [IntArg 7, IntArg 9] 1 (IntArg 9) := by
  rw [va_at_tail _ _ _ _ (by decide)]
  exact (va_at_head ..).mpr rfl

example (args : List va_arg) (ap k : Int) (st : state) (h : va_spent ap args k st) :
    ¬ va_cursor ap args k st :=
  va_spent_not_cursor ap args k args k st.st_mem h

private def t : SimpleCtype := CT_basic (CT_int Signed I32)
example : va_sig ([t], t) = ([CT_alias "$qcp.va_args" 0, t], t) := rfl
example (args : List va_arg) (x y : Int) :
    va_params [t, t] args (x, y) = ((va_encode_args args).toInt, x, y) := rfl
noncomputable example : Spec (va_sig ([t], t)) :=
  HoareVaFun ([t], t) (fun args ap => va_cursor ap args 0)
    (fun args ap _ => va_cursor ap args 1)
end VariadicPrinterTests
