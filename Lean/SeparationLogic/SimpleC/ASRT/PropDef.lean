import SimpleC.ASRT.ExprDef

namespace SimpleC.ASRT.PropDef

open SimpleC.ASRT.PolyExpr_eq_rect SimpleC.ASRT.ExprDef

inductive Unary_prop_op where | Pnot
inductive Binary_prop_op where | Por | Pand | Pimply | Piff
inductive Unary_expr_op where | Pisptr | Pis_pointer_or_null
inductive Binary_expr_op where | Pvle | Pvge | Pvlt | Pvgt | Pveq | Pvneq
inductive Quantifier where | PForall | PExists
inductive PropAtom where
  | PTrue | PFalse
  | PUopE (op : Unary_expr_op) (e : expr_Z)
  | PBopE (op : Binary_expr_op) (e₁ e₂ : expr_Z)
  | PFunc (e : expr Prop_type)
inductive Proposition where
  | PAtom (a : PropAtom)
  | PUop (op : Unary_prop_op) (p : Proposition)
  | PBop (op : Binary_prop_op) (p q : Proposition)
  | PQf (q : Quantifier) (id : var_name) (ty : type) (p : Proposition)

export Unary_prop_op (Pnot)
export Binary_prop_op (Por Pand Pimply Piff)
export Unary_expr_op (Pisptr Pis_pointer_or_null)
export Binary_expr_op (Pvle Pvge Pvlt Pvgt Pveq Pvneq)
export Quantifier (PForall PExists)
export PropAtom (PTrue PFalse PUopE PBopE PFunc)
export Proposition (PAtom PUop PBop PQf)

end SimpleC.ASRT.PropDef
