import SimpleC.ASRT.ExprDef
import SimpleC.CoreLang.CTypes

namespace SimpleC.ASRT.AsrtDefAux

open SimpleC.ASRT.PolyExpr_eq_rect SimpleC.ASRT.ExprDef
open SimpleC.CoreLang.CTypes

def Ctype_to_expr_type (_ : SimpleCtype) : type := Z_type

theorem Ctype_to_expr_type_ZType (t : SimpleCtype) : Ctype_to_expr_type t = Z_type := rfl

end SimpleC.ASRT.AsrtDefAux
