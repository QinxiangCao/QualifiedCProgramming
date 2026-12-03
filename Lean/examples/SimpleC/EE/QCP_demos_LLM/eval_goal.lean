import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.QCP_demos_LLM.eval_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.eval_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2
private noncomputable abbrev charArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray3
private noncomputable abbrev charPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev ucharArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray
private noncomputable abbrev ucharArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray2
private noncomputable abbrev ucharArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray3
private noncomputable abbrev ucharPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharPtrArray2
private noncomputable abbrev shortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray
private noncomputable abbrev shortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray2
private noncomputable abbrev shortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray3
private noncomputable abbrev shortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortPtrArray2
private noncomputable abbrev ushortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray
private noncomputable abbrev ushortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray2
private noncomputable abbrev ushortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray3
private noncomputable abbrev ushortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortPtrArray2
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev intArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray2
private noncomputable abbrev intArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray3
private noncomputable abbrev intPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2
private noncomputable abbrev uintArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray
private noncomputable abbrev uintArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray2
private noncomputable abbrev uintArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray3
private noncomputable abbrev uintPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntPtrArray2
private noncomputable abbrev int64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
private noncomputable abbrev int64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array2
private noncomputable abbrev int64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array3
private noncomputable abbrev int64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64PtrArray2
private noncomputable abbrev uint64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array
private noncomputable abbrev uint64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array2
private noncomputable abbrev uint64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array3
private noncomputable abbrev uint64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64PtrArray2
private noncomputable abbrev boolArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray
private noncomputable abbrev boolArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray2
private noncomputable abbrev boolArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray3
private noncomputable abbrev int128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array
private noncomputable abbrev int128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array2
private noncomputable abbrev int128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array3
private noncomputable abbrev uint128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array
private noncomputable abbrev uint128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array2
private noncomputable abbrev uint128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array3
private noncomputable abbrev floatArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray
private noncomputable abbrev floatArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray2
private noncomputable abbrev floatArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray3
private noncomputable abbrev doubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray
private noncomputable abbrev doubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray2
private noncomputable abbrev doubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray3
private noncomputable abbrev longDoubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray
private noncomputable abbrev longDoubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray3
private noncomputable abbrev ptrArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray
private noncomputable abbrev ptrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray2
private noncomputable abbrev ptrArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray3
private noncomputable abbrev ptrPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrPtrArray2
private noncomputable abbrev store_string := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_string

private noncomputable abbrev store_stringLit := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_stringLit

noncomputable def eval_safety_wit_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def eval_safety_wit_2 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_3 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 ≠ e_t)) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def eval_safety_wit_4 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : (e_t = 2)) (PreH3 : (e0 = (EBinop (op) (e1) (e2)))) (PreH4 : (v = (BinOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (11 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 11) ”

noncomputable def eval_safety_wit_5 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_6 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def eval_safety_wit_7 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (retval = (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def eval_safety_wit_8 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v ≠ 11)) (PreH2 : (safe_eval e0 l)) (PreH3 : (e_t = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (12 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 12) ”

noncomputable def eval_safety_wit_9 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_10 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (retval = (0 : Int))) (PreH10 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_11 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (retval = (0 : Int))) (PreH10 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def eval_safety_wit_12 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def eval_safety_wit_13 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + retval_2)) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval + retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + retval_2)) ”
)

noncomputable def eval_safety_wit_13_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval + retval_2) <= INT_MAX) ”

noncomputable def eval_safety_wit_13_split_goal_2 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((INT_MIN) <= (retval + retval_2)) ”

noncomputable def eval_safety_wit_14 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_15 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval - retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval - retval_2)) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval - retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval - retval_2)) ”
)

noncomputable def eval_safety_wit_15_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval - retval_2) <= INT_MAX) ”

noncomputable def eval_safety_wit_15_split_goal_2 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((INT_MIN) <= (retval - retval_2)) ”

noncomputable def eval_safety_wit_16 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def eval_safety_wit_17 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval * retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval * retval_2)) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval * retval_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval * retval_2)) ”
)

noncomputable def eval_safety_wit_17_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval * retval_2) <= INT_MAX) ”

noncomputable def eval_safety_wit_17_split_goal_2 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((INT_MIN) <= (retval * retval_2)) ”

noncomputable def eval_safety_wit_18 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def eval_safety_wit_19 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ” &&
  “ (retval_2 ≠ (0 : Int)) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ” &&
  “ (retval_2 ≠ (0 : Int)) ”
)

noncomputable def eval_safety_wit_19_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ”

noncomputable def eval_safety_wit_19_split_goal_2 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (retval_2 ≠ (0 : Int)) ”

noncomputable def eval_safety_wit_20 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def eval_safety_wit_21 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ” &&
  “ (retval_2 ≠ (0 : Int)) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ” &&
  “ (retval_2 ≠ (0 : Int)) ”
)

noncomputable def eval_safety_wit_21_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval ≠ (INT_MIN)) ∨ (retval_2 ≠ (-1))) ”

noncomputable def eval_safety_wit_21_split_goal_2 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (retval_2 ≠ (0 : Int)) ”

noncomputable def eval_safety_wit_22 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (5 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 5) ”

noncomputable def eval_safety_wit_23 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (6 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 6) ”

noncomputable def eval_safety_wit_24 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (7 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 7) ”

noncomputable def eval_safety_wit_25 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (8 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 8) ”

noncomputable def eval_safety_wit_26 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (9 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 9) ”

noncomputable def eval_safety_wit_27 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)) (PreH18 : (9 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def eval_safety_wit_28 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)) (PreH18 : (9 ≠ v)) (PreH19 : (10 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ False ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)) (PreH18 : (9 ≠ v)) (PreH19 : (10 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ False ”
)

noncomputable def eval_safety_wit_28_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 ≠ v)) (PreH14 : (5 ≠ v)) (PreH15 : (6 ≠ v)) (PreH16 : (7 ≠ v)) (PreH17 : (8 ≠ v)) (PreH18 : (9 ≠ v)) (PreH19 : (10 ≠ v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** ((( &( "right_val" ) )) # Int |-> (retval_2))
  ** (store_expr v_2 e1)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ False ”

noncomputable def eval_safety_wit_29 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def eval_safety_wit_30 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : (e_t = 3)) (PreH3 : (e0 = (EUnop (op) (e1)))) (PreH4 : (v = (UnOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def eval_safety_wit_31 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 1)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 3)) (PreH5 : (e0 = (EUnop (op) (e1)))) (PreH6 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ (retval ≠ (INT_MIN)) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 1)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 3)) (PreH5 : (e0 = (EUnop (op) (e1)))) (PreH6 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ (retval ≠ (INT_MIN)) ”
)

noncomputable def eval_safety_wit_31_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 1)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 3)) (PreH5 : (e0 = (EUnop (op) (e1)))) (PreH6 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ (retval ≠ (INT_MIN)) ”

noncomputable def eval_safety_wit_32 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)) (PreH5 : (3 ≠ e_t)) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  “ False ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)) (PreH5 : (3 ≠ e_t)) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  “ False ”
)

noncomputable def eval_safety_wit_32_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)) (PreH5 : (3 ≠ e_t)) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  “ False ”

noncomputable def eval_entail_wit_1 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) ,
forall (PreH1 : (safe_eval e0 l)) ,
  (store_expr e e0)
  ** (intArray.full var_value 100 l)
|--
  EX e_t : Int,
  “ (safe_eval e0 l) ”
  &&  (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) ,
forall (PreH1 : (safe_eval e0 l)) ,
  (store_expr e e0)
|--
  EX e_t : Int,
  “ (safe_eval e0 l) ”
  &&  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
)

noncomputable def eval_entail_wit_2 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) = e_t)) ,
  (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  EX n : Int, EX e_t_2 : Int,
  “ (safe_eval e0 l) ” &&
  “ (e_t_2 = (0 : Int)) ” &&
  “ (e0 = (EConst (n))) ”
  &&  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "CONST") .ₛ "value")) # Int |-> (n))
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) = e_t)) ,
  (store_expr_aux e e_t e0)
|--
  EX n : Int,
  “ (e_t = (0 : Int)) ” &&
  “ (e_t = (0 : Int)) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e0 = (EConst (n))) ”
  &&  ((&((((e # "expr")  ->ₛ "d") .ₛ "CONST") .ₛ "value")) # Int |-> (n))
)

noncomputable def eval_entail_wit_3 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 = e_t)) ,
  (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  EX n : Int, EX e_t_2 : Int,
  “ (safe_eval e0 l) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (e_t_2 = 1) ” &&
  “ (e0 = (EVar (n))) ”
  &&  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "VAR") .ₛ "name")) # Int |-> (n))
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 = e_t)) ,
  (store_expr_aux e e_t e0)
|--
  EX n : Int,
  “ (e_t = 1) ” &&
  “ (e_t = 1) ” &&
  “ (safe_eval e0 l) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (e0 = (EVar (n))) ”
  &&  ((&((((e # "expr")  ->ₛ "d") .ₛ "VAR") .ₛ "name")) # Int |-> (n))
)

noncomputable def eval_entail_wit_4 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 = e_t)) ,
  (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  EX e1 : expr, EX e2 : expr, EX op : binop, EX e_t_2 : Int, EX v : Int, EX v_2 : Int, EX v_3 : Int,
  “ (safe_eval e0 l) ” &&
  “ (e_t_2 = 2) ” &&
  “ (e0 = (EBinop (op) (e1) (e2))) ” &&
  “ (v = (BinOpID (op))) ”
  &&  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 = e_t)) ,
  (store_expr_aux e e_t e0)
|--
  EX e1 : expr, EX e2 : expr, EX op : binop, EX v : Int, EX v_2 : Int,
  “ (e_t = 2) ” &&
  “ (e_t = 2) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e0 = (EBinop (op) (e1) (e2))) ”
  &&  ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> ((BinOpID (op))))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v))
  ** (store_expr v e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_2))
  ** (store_expr v_2 e2)
)

noncomputable def eval_entail_wit_5 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)) (PreH5 : (3 = e_t)) ,
  (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** (store_expr_aux e e_t e0)
|--
  EX op : unop, EX e1 : expr, EX e_t_2 : Int, EX v : Int, EX v_2 : Int,
  “ (safe_eval e0 l) ” &&
  “ (e_t_2 = 3) ” &&
  “ (e0 = (EUnop (op) (e1))) ” &&
  “ (v = (UnOpID (op))) ”
  &&  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) ≠ e_t)) (PreH3 : (1 ≠ e_t)) (PreH4 : (2 ≠ e_t)) (PreH5 : (3 = e_t)) ,
  (store_expr_aux e e_t e0)
|--
  EX op : unop, EX e1 : expr, EX v : Int,
  “ (e_t = 3) ” &&
  “ (e_t = 3) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e0 = (EUnop (op) (e1))) ”
  &&  ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> ((UnOpID (op))))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v))
  ** (store_expr v e1)
)

noncomputable def eval_return_wit_1 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 1)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 3)) (PreH5 : (e0 = (EUnop (op) (e1)))) (PreH6 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ ((-retval) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v ≠ 1)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 3)) (PreH9 : (e0 = (EUnop (op) (e1)))) (PreH10 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ ((-retval) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_1_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v ≠ 1)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 3)) (PreH9 : (e0 = (EUnop (op) (e1)))) (PreH10 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ ((-retval) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_1_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v ≠ 1)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 3)) (PreH9 : (e0 = (EUnop (op) (e1)))) (PreH10 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_2 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 1)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 3)) (PreH6 : (e0 = (EUnop (op) (e1)))) (PreH7 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_2_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_2_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ (0 : Int))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_3 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 1)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 3)) (PreH6 : (e0 = (EUnop (op) (e1)))) (PreH7 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (0 : Int))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_3_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (0 : Int))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_3_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (0 : Int))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 1)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 3)) (PreH10 : (e0 = (EUnop (op) (e1)))) (PreH11 : (v = (UnOpID (op)))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_4 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 ≠ v)) (PreH19 : (9 ≠ v)) (PreH20 : (10 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_4_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_4_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_5 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval ≠ retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 ≠ v)) (PreH19 : (9 ≠ v)) (PreH20 : (10 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_5_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_5_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 ≠ v)) (PreH24 : (10 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_6 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval ≠ retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 ≠ v)) (PreH19 : (9 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_6_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_6_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval ≠ retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_7 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval = retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 ≠ v)) (PreH19 : (9 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_7_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_7_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 ≠ v)) (PreH23 : (9 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_8 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_8_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_8_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_9 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 ≠ v)) (PreH18 : (8 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_9_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_9_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 ≠ v)) (PreH22 : (8 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_10 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_10_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_10_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_11 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 ≠ v)) (PreH17 : (7 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_11_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_11_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 ≠ v)) (PreH21 : (7 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_12 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval <= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_12_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_12_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval <= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_13 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval > retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 ≠ v)) (PreH16 : (6 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_13_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_13_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval > retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 ≠ v)) (PreH20 : (6 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_14 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_14_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_14_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval >= retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_15 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = (expr_eval (e2) (l)))) (PreH3 : (retval = (expr_eval (e1) (l)))) (PreH4 : (v ≠ 12)) (PreH5 : (v ≠ 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) (PreH10 : ((0 : Int) ≠ v)) (PreH11 : (1 ≠ v)) (PreH12 : (2 ≠ v)) (PreH13 : (3 ≠ v)) (PreH14 : (4 ≠ v)) (PreH15 : (5 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_15_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_15_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval < retval_2)) (PreH6 : (retval_2 = (expr_eval (e2) (l)))) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) (PreH14 : ((0 : Int) ≠ v)) (PreH15 : (1 ≠ v)) (PreH16 : (2 ≠ v)) (PreH17 : (3 ≠ v)) (PreH18 : (4 ≠ v)) (PreH19 : (5 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_16 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 ≠ v)) (PreH13 : (4 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((Z.rem retval retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 ≠ v)) (PreH17 : (4 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((Z.rem retval retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_16_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 ≠ v)) (PreH17 : (4 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((Z.rem retval retval_2) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_16_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 ≠ v)) (PreH17 : (4 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_17 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 ≠ v)) (PreH12 : (3 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((Z.quot retval retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((Z.quot retval retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_17_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((Z.quot retval retval_2) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_17_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 ≠ v)) (PreH16 : (3 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_18 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 ≠ v)) (PreH11 : (2 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval * retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval * retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_18_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval * retval_2) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_18_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 ≠ v)) (PreH15 : (2 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_19 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) ≠ v)) (PreH10 : (1 = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval - retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval - retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_19_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval - retval_2) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_19_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) ≠ v)) (PreH14 : (1 = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_20 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v ≠ 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : ((0 : Int) = v)) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval + retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval + retval_2) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_20_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((retval + retval_2) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_20_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v ≠ 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : ((0 : Int) = v)) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_21 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (retval = (0 : Int))) (PreH10 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = (0 : Int))) (PreH14 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_21_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = (0 : Int))) (PreH14 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_21_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = (0 : Int))) (PreH14 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_22 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 12)) (PreH4 : (v ≠ 11)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = 2)) (PreH7 : (e0 = (EBinop (op) (e1) (e2)))) (PreH8 : (v = (BinOpID (op)))) (PreH9 : (retval = (0 : Int))) (PreH10 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = (0 : Int))) (PreH14 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_22_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = (0 : Int))) (PreH14 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_22_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 12)) (PreH8 : (v ≠ 11)) (PreH9 : (safe_eval e0 l)) (PreH10 : (e_t = 2)) (PreH11 : (e0 = (EBinop (op) (e1) (e2)))) (PreH12 : (v = (BinOpID (op)))) (PreH13 : (retval = (0 : Int))) (PreH14 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_23 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ (0 : Int))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_23_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ (0 : Int))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_23_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ (0 : Int))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  (store_expr e e0)

noncomputable def eval_return_wit_24 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (retval = (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval = (0 : Int))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_24_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval = (0 : Int))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_24_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval = (0 : Int))) ,
  (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  (store_expr e e0)

noncomputable def eval_return_wit_25 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_25_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ ((0 : Int) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_25_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (retval_2 = (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_26 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (expr_eval (e2) (l)))) (PreH2 : (retval = (expr_eval (e1) (l)))) (PreH3 : (v = 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_26_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  “ (1 = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_26_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval_2 = (expr_eval (e2) (l)))) (PreH6 : (retval = (expr_eval (e1) (l)))) (PreH7 : (v = 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (retval_2 ≠ (0 : Int))) ,
  (store_expr v_3 e2)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_27 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (n : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : (e_t = 1)) (PreH5 : (e0 = (EVar (n)))) ,
  (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "VAR") .ₛ "name")) # Int |-> (n))
|--
  “ ((Znth n l (0 : Int)) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (n : Int) (e_t : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < 100)) (PreH8 : (e_t = 1)) (PreH9 : (e0 = (EVar (n)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "VAR") .ₛ "name")) # Int |-> (n))
|--
  “ ((Znth n l (0 : Int)) = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_27_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (n : Int) (e_t : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < 100)) (PreH8 : (e_t = 1)) (PreH9 : (e0 = (EVar (n)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "VAR") .ₛ "name")) # Int |-> (n))
|--
  “ ((Znth n l (0 : Int)) = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_27_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (n : Int) (e_t : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n < 100)) (PreH8 : (e_t = 1)) (PreH9 : (e0 = (EVar (n)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "VAR") .ₛ "name")) # Int |-> (n))
|--
  (store_expr e e0)

noncomputable def eval_return_wit_28 : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (n : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : (e_t = (0 : Int))) (PreH3 : (e0 = (EConst (n)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "CONST") .ₛ "value")) # Int |-> (n))
  ** (intArray.full var_value 100 l)
|--
  “ (n = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
  ** (intArray.full var_value 100 l)
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (n : Int) (e_t : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = (0 : Int))) (PreH7 : (e0 = (EConst (n)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "CONST") .ₛ "value")) # Int |-> (n))
|--
  “ (n = (expr_eval (e0) (l))) ”
  &&  (store_expr e e0)
)

noncomputable def eval_return_wit_28_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (n : Int) (e_t : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = (0 : Int))) (PreH7 : (e0 = (EConst (n)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "CONST") .ₛ "value")) # Int |-> (n))
|--
  “ (n = (expr_eval (e0) (l))) ”

noncomputable def eval_return_wit_28_split_goal_spatial : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (n : Int) (e_t : Int) ,
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (safe_eval e0 l)) (PreH6 : (e_t = (0 : Int))) (PreH7 : (e0 = (EConst (n)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "CONST") .ₛ "value")) # Int |-> (n))
|--
  (store_expr e e0)

noncomputable def eval_partial_solve_wit_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (n : Int) (e_t : Int) ,
forall (PreH1 : (safe_eval e0 l)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n < 100)) (PreH4 : (e_t = 1)) (PreH5 : (e0 = (EVar (n)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "VAR") .ₛ "name")) # Int |-> (n))
  ** (intArray.full var_value 100 l)
|--
  “ (safe_eval e0 l) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n < 100) ” &&
  “ (e_t = 1) ” &&
  “ (e0 = (EVar (n))) ”
  &&  (((var_value + (n * sizeof(INT)))) # Int |-> ((Znth n l (0 : Int))))
  ** (intArray.missing_i var_value n (0 : Int) 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "VAR") .ₛ "name")) # Int |-> (n))

noncomputable def eval_partial_solve_wit_2_pure : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v = 11)) (PreH2 : (safe_eval e0 l)) (PreH3 : (e_t = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ”
)

noncomputable def eval_partial_solve_wit_2_pure_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 11)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 2)) (PreH8 : (e0 = (EBinop (op) (e1) (e2)))) (PreH9 : (v = (BinOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ”

noncomputable def eval_partial_solve_wit_2_aux : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v = 11)) (PreH2 : (safe_eval e0 l)) (PreH3 : (e_t = 2)) (PreH4 : (e0 = (EBinop (op) (e1) (e2)))) (PreH5 : (v = (BinOpID (op)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ” &&
  “ (v = 11) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e_t = 2) ” &&
  “ (e0 = (EBinop (op) (e1) (e2))) ” &&
  “ (v = (BinOpID (op))) ”
  &&  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)

noncomputable def eval_partial_solve_wit_2 : Prop := eval_partial_solve_wit_2_pure -> eval_partial_solve_wit_2_aux

noncomputable def eval_partial_solve_wit_3_pure : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (retval ≠ (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval ≠ (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ”
)

noncomputable def eval_partial_solve_wit_3_pure_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 11)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) (PreH11 : (retval ≠ (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ”

noncomputable def eval_partial_solve_wit_3_aux : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 11)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) (PreH7 : (retval ≠ (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ” &&
  “ (retval = (expr_eval (e1) (l))) ” &&
  “ (v = 11) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e_t = 2) ” &&
  “ (e0 = (EBinop (op) (e1) (e2))) ” &&
  “ (v = (BinOpID (op))) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))

noncomputable def eval_partial_solve_wit_3 : Prop := eval_partial_solve_wit_3_pure -> eval_partial_solve_wit_3_aux

noncomputable def eval_partial_solve_wit_4_pure : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v = 12)) (PreH2 : (v ≠ 11)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 12)) (PreH6 : (v ≠ 11)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ”
)

noncomputable def eval_partial_solve_wit_4_pure_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 12)) (PreH6 : (v ≠ 11)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ”

noncomputable def eval_partial_solve_wit_4_aux : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v = 12)) (PreH2 : (v ≠ 11)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ” &&
  “ (v = 12) ” &&
  “ (v ≠ 11) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e_t = 2) ” &&
  “ (e0 = (EBinop (op) (e1) (e2))) ” &&
  “ (v = (BinOpID (op))) ”
  &&  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)

noncomputable def eval_partial_solve_wit_4 : Prop := eval_partial_solve_wit_4_pure -> eval_partial_solve_wit_4_aux

noncomputable def eval_partial_solve_wit_5_pure : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval = (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval = (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ”
)

noncomputable def eval_partial_solve_wit_5_pure_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (retval = (expr_eval (e1) (l)))) (PreH6 : (v = 12)) (PreH7 : (v ≠ 11)) (PreH8 : (safe_eval e0 l)) (PreH9 : (e_t = 2)) (PreH10 : (e0 = (EBinop (op) (e1) (e2)))) (PreH11 : (v = (BinOpID (op)))) (PreH12 : (retval = (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ”

noncomputable def eval_partial_solve_wit_5_aux : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v = 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) (PreH8 : (retval = (0 : Int))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ” &&
  “ (retval = (expr_eval (e1) (l))) ” &&
  “ (v = 12) ” &&
  “ (v ≠ 11) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e_t = 2) ” &&
  “ (e0 = (EBinop (op) (e1) (e2))) ” &&
  “ (v = (BinOpID (op))) ” &&
  “ (retval = (0 : Int)) ”
  &&  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))

noncomputable def eval_partial_solve_wit_5 : Prop := eval_partial_solve_wit_5_pure -> eval_partial_solve_wit_5_aux

noncomputable def eval_partial_solve_wit_6_pure : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v ≠ 12)) (PreH2 : (v ≠ 11)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) ,
  ((( &( "left_val" ) )) # Int |->_)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v ≠ 12)) (PreH6 : (v ≠ 11)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) ,
  ((( &( "left_val" ) )) # Int |->_)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ”
)

noncomputable def eval_partial_solve_wit_6_pure_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v ≠ 12)) (PreH6 : (v ≠ 11)) (PreH7 : (safe_eval e0 l)) (PreH8 : (e_t = 2)) (PreH9 : (e0 = (EBinop (op) (e1) (e2)))) (PreH10 : (v = (BinOpID (op)))) ,
  ((( &( "left_val" ) )) # Int |->_)
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ”

noncomputable def eval_partial_solve_wit_6_aux : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) ,
forall (PreH1 : (v ≠ 12)) (PreH2 : (v ≠ 11)) (PreH3 : (safe_eval e0 l)) (PreH4 : (e_t = 2)) (PreH5 : (e0 = (EBinop (op) (e1) (e2)))) (PreH6 : (v = (BinOpID (op)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e1 l) ” &&
  “ (v ≠ 12) ” &&
  “ (v ≠ 11) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e_t = 2) ” &&
  “ (e0 = (EBinop (op) (e1) (e2))) ” &&
  “ (v = (BinOpID (op))) ”
  &&  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)

noncomputable def eval_partial_solve_wit_6 : Prop := eval_partial_solve_wit_6_pure -> eval_partial_solve_wit_6_aux

noncomputable def eval_partial_solve_wit_7_pure : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) ,
  ((( &( "right_val" ) )) # Int |->_)
  ** (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (v >= INT_MIN)) (PreH5 : (e_t >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) ,
  ((( &( "right_val" ) )) # Int |->_)
  ** (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ”
)

noncomputable def eval_partial_solve_wit_7_pure_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (v >= INT_MIN)) (PreH5 : (e_t >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (retval = (expr_eval (e1) (l)))) (PreH8 : (v ≠ 12)) (PreH9 : (v ≠ 11)) (PreH10 : (safe_eval e0 l)) (PreH11 : (e_t = 2)) (PreH12 : (e0 = (EBinop (op) (e1) (e2)))) (PreH13 : (v = (BinOpID (op)))) ,
  ((( &( "right_val" ) )) # Int |->_)
  ** (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((( &( "left_val" ) )) # Int |-> (retval))
  ** ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ”

noncomputable def eval_partial_solve_wit_7_aux : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (e1 : expr) (e2 : expr) (op : binop) (e_t : Int) (v : Int) (v_2 : Int) (v_3 : Int) (retval : Int) ,
forall (PreH1 : (retval = (expr_eval (e1) (l)))) (PreH2 : (v ≠ 12)) (PreH3 : (v ≠ 11)) (PreH4 : (safe_eval e0 l)) (PreH5 : (e_t = 2)) (PreH6 : (e0 = (EBinop (op) (e1) (e2)))) (PreH7 : (v = (BinOpID (op)))) ,
  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))
  ** (store_expr v_3 e2)
|--
  “ (safe_eval e2 l) ” &&
  “ (retval = (expr_eval (e1) (l))) ” &&
  “ (v ≠ 12) ” &&
  “ (v ≠ 11) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e_t = 2) ” &&
  “ (e0 = (EBinop (op) (e1) (e2))) ” &&
  “ (v = (BinOpID (op))) ”
  &&  (store_expr v_3 e2)
  ** (intArray.full var_value 100 l)
  ** (store_expr v_2 e1)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "left")) # Ptr |-> (v_2))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "BINOP") .ₛ "right")) # Ptr |-> (v_3))

noncomputable def eval_partial_solve_wit_7 : Prop := eval_partial_solve_wit_7_pure -> eval_partial_solve_wit_7_aux

noncomputable def eval_partial_solve_wit_8_pure : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) ,
forall (PreH1 : (v = 1)) (PreH2 : (safe_eval e0 l)) (PreH3 : (e_t = 3)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
|--
  “ (safe_eval e1 l) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 1)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 3)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
|--
  “ (safe_eval e1 l) ”
)

noncomputable def eval_partial_solve_wit_8_pure_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v = 1)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 3)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
|--
  “ (safe_eval e1 l) ”

noncomputable def eval_partial_solve_wit_8_aux : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) ,
forall (PreH1 : (v = 1)) (PreH2 : (safe_eval e0 l)) (PreH3 : (e_t = 3)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
|--
  “ (safe_eval e1 l) ” &&
  “ (v = 1) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e_t = 3) ” &&
  “ (e0 = (EUnop (op) (e1))) ” &&
  “ (v = (UnOpID (op))) ”
  &&  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))

noncomputable def eval_partial_solve_wit_8 : Prop := eval_partial_solve_wit_8_pure -> eval_partial_solve_wit_8_aux

noncomputable def eval_partial_solve_wit_9_pure : Prop :=
  (
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) ,
forall (PreH1 : (v ≠ 1)) (PreH2 : (safe_eval e0 l)) (PreH3 : (e_t = 3)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
|--
  “ (safe_eval e1 l) ”
) ∨
(
forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v ≠ 1)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 3)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
|--
  “ (safe_eval e1 l) ”
)

noncomputable def eval_partial_solve_wit_9_pure_split_goal_1 : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) ,
forall (PreH1 : (v <= INT_MAX)) (PreH2 : (e_t <= INT_MAX)) (PreH3 : (v >= INT_MIN)) (PreH4 : (e_t >= INT_MIN)) (PreH5 : (v ≠ 1)) (PreH6 : (safe_eval e0 l)) (PreH7 : (e_t = 3)) (PreH8 : (e0 = (EUnop (op) (e1)))) (PreH9 : (v = (UnOpID (op)))) ,
  ((( &( "e" ) )) # Ptr |-> (e))
  ** ((( &( "var_value" ) )) # Ptr |-> (var_value))
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
|--
  “ (safe_eval e1 l) ”

noncomputable def eval_partial_solve_wit_9_aux : Prop :=
  forall (e0 : expr) (l : (List Int)) (e : Int) (var_value : Int) (op : unop) (e1 : expr) (e_t : Int) (v : Int) (v_2 : Int) ,
forall (PreH1 : (v ≠ 1)) (PreH2 : (safe_eval e0 l)) (PreH3 : (e_t = 3)) (PreH4 : (e0 = (EUnop (op) (e1)))) (PreH5 : (v = (UnOpID (op)))) ,
  ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** (intArray.full var_value 100 l)
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))
  ** (store_expr v_2 e1)
|--
  “ (safe_eval e1 l) ” &&
  “ (v ≠ 1) ” &&
  “ (safe_eval e0 l) ” &&
  “ (e_t = 3) ” &&
  “ (e0 = (EUnop (op) (e1))) ” &&
  “ (v = (UnOpID (op))) ”
  &&  (store_expr v_2 e1)
  ** (intArray.full var_value 100 l)
  ** ((&((e # "expr")  ->ₛ "t")) # Int |-> (e_t))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "op")) # Int |-> (v))
  ** ((&((((e # "expr")  ->ₛ "d") .ₛ "UNOP") .ₛ "arg")) # Ptr |-> (v_2))

noncomputable def eval_partial_solve_wit_9 : Prop := eval_partial_solve_wit_9_pure -> eval_partial_solve_wit_9_aux


structure VC_Correct : Type where
  proof_of_eval_safety_wit_1 : eval_safety_wit_1
  proof_of_eval_safety_wit_2 : eval_safety_wit_2
  proof_of_eval_safety_wit_3 : eval_safety_wit_3
  proof_of_eval_safety_wit_4 : eval_safety_wit_4
  proof_of_eval_safety_wit_5 : eval_safety_wit_5
  proof_of_eval_safety_wit_6 : eval_safety_wit_6
  proof_of_eval_safety_wit_7 : eval_safety_wit_7
  proof_of_eval_safety_wit_8 : eval_safety_wit_8
  proof_of_eval_safety_wit_9 : eval_safety_wit_9
  proof_of_eval_safety_wit_10 : eval_safety_wit_10
  proof_of_eval_safety_wit_11 : eval_safety_wit_11
  proof_of_eval_safety_wit_12 : eval_safety_wit_12
  proof_of_eval_safety_wit_14 : eval_safety_wit_14
  proof_of_eval_safety_wit_16 : eval_safety_wit_16
  proof_of_eval_safety_wit_18 : eval_safety_wit_18
  proof_of_eval_safety_wit_20 : eval_safety_wit_20
  proof_of_eval_safety_wit_22 : eval_safety_wit_22
  proof_of_eval_safety_wit_23 : eval_safety_wit_23
  proof_of_eval_safety_wit_24 : eval_safety_wit_24
  proof_of_eval_safety_wit_25 : eval_safety_wit_25
  proof_of_eval_safety_wit_26 : eval_safety_wit_26
  proof_of_eval_safety_wit_27 : eval_safety_wit_27
  proof_of_eval_safety_wit_29 : eval_safety_wit_29
  proof_of_eval_safety_wit_30 : eval_safety_wit_30
  proof_of_eval_partial_solve_wit_1 : eval_partial_solve_wit_1
  proof_of_eval_partial_solve_wit_2 : eval_partial_solve_wit_2
  proof_of_eval_partial_solve_wit_3 : eval_partial_solve_wit_3
  proof_of_eval_partial_solve_wit_4 : eval_partial_solve_wit_4
  proof_of_eval_partial_solve_wit_5 : eval_partial_solve_wit_5
  proof_of_eval_partial_solve_wit_6 : eval_partial_solve_wit_6
  proof_of_eval_partial_solve_wit_7 : eval_partial_solve_wit_7
  proof_of_eval_partial_solve_wit_8 : eval_partial_solve_wit_8
  proof_of_eval_partial_solve_wit_9 : eval_partial_solve_wit_9
  proof_of_eval_safety_wit_13 : eval_safety_wit_13
  proof_of_eval_safety_wit_15 : eval_safety_wit_15
  proof_of_eval_safety_wit_17 : eval_safety_wit_17
  proof_of_eval_safety_wit_19 : eval_safety_wit_19
  proof_of_eval_safety_wit_21 : eval_safety_wit_21
  proof_of_eval_safety_wit_28 : eval_safety_wit_28
  proof_of_eval_safety_wit_31 : eval_safety_wit_31
  proof_of_eval_safety_wit_32 : eval_safety_wit_32
  proof_of_eval_entail_wit_1 : eval_entail_wit_1
  proof_of_eval_entail_wit_2 : eval_entail_wit_2
  proof_of_eval_entail_wit_3 : eval_entail_wit_3
  proof_of_eval_entail_wit_4 : eval_entail_wit_4
  proof_of_eval_entail_wit_5 : eval_entail_wit_5
  proof_of_eval_return_wit_1 : eval_return_wit_1
  proof_of_eval_return_wit_2 : eval_return_wit_2
  proof_of_eval_return_wit_3 : eval_return_wit_3
  proof_of_eval_return_wit_4 : eval_return_wit_4
  proof_of_eval_return_wit_5 : eval_return_wit_5
  proof_of_eval_return_wit_6 : eval_return_wit_6
  proof_of_eval_return_wit_7 : eval_return_wit_7
  proof_of_eval_return_wit_8 : eval_return_wit_8
  proof_of_eval_return_wit_9 : eval_return_wit_9
  proof_of_eval_return_wit_10 : eval_return_wit_10
  proof_of_eval_return_wit_11 : eval_return_wit_11
  proof_of_eval_return_wit_12 : eval_return_wit_12
  proof_of_eval_return_wit_13 : eval_return_wit_13
  proof_of_eval_return_wit_14 : eval_return_wit_14
  proof_of_eval_return_wit_15 : eval_return_wit_15
  proof_of_eval_return_wit_16 : eval_return_wit_16
  proof_of_eval_return_wit_17 : eval_return_wit_17
  proof_of_eval_return_wit_18 : eval_return_wit_18
  proof_of_eval_return_wit_19 : eval_return_wit_19
  proof_of_eval_return_wit_20 : eval_return_wit_20
  proof_of_eval_return_wit_21 : eval_return_wit_21
  proof_of_eval_return_wit_22 : eval_return_wit_22
  proof_of_eval_return_wit_23 : eval_return_wit_23
  proof_of_eval_return_wit_24 : eval_return_wit_24
  proof_of_eval_return_wit_25 : eval_return_wit_25
  proof_of_eval_return_wit_26 : eval_return_wit_26
  proof_of_eval_return_wit_27 : eval_return_wit_27
  proof_of_eval_return_wit_28 : eval_return_wit_28
  proof_of_eval_partial_solve_wit_2_pure : eval_partial_solve_wit_2_pure
  proof_of_eval_partial_solve_wit_3_pure : eval_partial_solve_wit_3_pure
  proof_of_eval_partial_solve_wit_4_pure : eval_partial_solve_wit_4_pure
  proof_of_eval_partial_solve_wit_5_pure : eval_partial_solve_wit_5_pure
  proof_of_eval_partial_solve_wit_6_pure : eval_partial_solve_wit_6_pure
  proof_of_eval_partial_solve_wit_7_pure : eval_partial_solve_wit_7_pure
  proof_of_eval_partial_solve_wit_8_pure : eval_partial_solve_wit_8_pure
  proof_of_eval_partial_solve_wit_9_pure : eval_partial_solve_wit_9_pure

end SimpleC.EE.QCP_demos_LLM.eval_goal
