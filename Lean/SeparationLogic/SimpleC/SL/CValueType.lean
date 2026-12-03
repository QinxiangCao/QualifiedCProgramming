import SimpleC.CoreLang.CTypes
import SimpleC.SL.FloatLib

/-! Carriers for values in shallow C function signatures. Pointers and integral
values use mathematical integers; floating values retain their IEEE format.
Aggregate-by-value signatures are not modeled here. -/
namespace SimpleC.SL.CValueType
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib

def ValueType : SimpleCtype → Type
  | CT_basic CT_void => Unit
  | CT_basic CT_float => fp32
  | CT_basic CT_double => fp64
  | CT_basic CT_long_double => fp128
  | _ => Int

def ParamTuple : List SimpleCtype → Type
  | [] => Unit
  | [t] => ValueType t
  | t :: u :: ts => ValueType t × ParamTuple (u :: ts)

end SimpleC.SL.CValueType
