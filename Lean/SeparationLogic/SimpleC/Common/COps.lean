namespace SimpleC.Common.COps

inductive CUop where
  | CO_UMINUS
  | CO_UPLUS
  | CO_NOTBOOL
  | CO_NOTINT

export CUop (CO_UMINUS CO_UPLUS CO_NOTBOOL CO_NOTINT)

inductive CBinop where
  | CO_PLUS
  | CO_MINUS
  | CO_MUL
  | CO_DIV
  | CO_MOD
  | CO_LT
  | CO_GT
  | CO_LE
  | CO_GE
  | CO_EQ
  | CO_NE
  | CO_AND
  | CO_OR
  | CO_XOR
  | CO_SHL
  | CO_SHR
  | CO_BAND
  | CO_BOR

export CBinop (CO_PLUS CO_MINUS CO_MUL CO_DIV CO_MOD CO_LT CO_GT CO_LE CO_GE CO_EQ CO_NE CO_AND CO_OR CO_XOR CO_SHL CO_SHR CO_BAND CO_BOR)

inductive CAssignType where
  | CO_ASSIGN
  | CO_PLUS_ASSIGN
  | CO_MINUS_ASSIGN
  | CO_MUL_ASSIGN
  | CO_DIV_ASSIGN
  | CO_MOD_ASSIGN
  | CO_AND_ASSIGN
  | CO_OR_ASSIGN
  | CO_XOR_ASSIGN
  | CO_SHL_ASSIGN
  | CO_SHR_ASSIGN

export CAssignType (CO_ASSIGN CO_PLUS_ASSIGN CO_MINUS_ASSIGN CO_MUL_ASSIGN CO_DIV_ASSIGN CO_MOD_ASSIGN CO_AND_ASSIGN CO_OR_ASSIGN CO_XOR_ASSIGN CO_SHL_ASSIGN CO_SHR_ASSIGN)

def assign_binop : CAssignType → Option CBinop
  | .CO_ASSIGN => none
  | .CO_PLUS_ASSIGN => some .CO_PLUS
  | .CO_MINUS_ASSIGN => some .CO_MINUS
  | .CO_MUL_ASSIGN => some .CO_MUL
  | .CO_DIV_ASSIGN => some .CO_DIV
  | .CO_MOD_ASSIGN => some .CO_MOD
  | .CO_AND_ASSIGN => some .CO_AND
  | .CO_OR_ASSIGN => some .CO_OR
  | .CO_XOR_ASSIGN => some .CO_XOR
  | .CO_SHL_ASSIGN => some .CO_SHL
  | .CO_SHR_ASSIGN => some .CO_SHR

inductive CIncDecType where
  | CO_INCPRE
  | CO_INCPOST
  | CO_DECPRE
  | CO_DECPOST

export CIncDecType (CO_INCPRE CO_INCPOST CO_DECPRE CO_DECPOST)

end SimpleC.Common.COps
