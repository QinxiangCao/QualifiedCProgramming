theory COps
  imports Main
begin

text \<open>
  Rocq: Rocq/Common/COps.v
  Rocq SHA-256: 9c67e24799f2b98c2fa3d8def7483f261d551a08fa3058f2fd05ad5129aae67b
\<close>

datatype (plugins del: "quickcheck") CUop =
    CO_UMINUS
  | CO_UPLUS
  | CO_NOTBOOL
  | CO_NOTINT

datatype (plugins del: "quickcheck") CBinop =
    CO_PLUS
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

datatype (plugins del: "quickcheck") CAssignType =
    CO_ASSIGN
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

datatype (plugins del: "quickcheck") CIncDecType =
    CO_INCPRE
  | CO_INCPOST
  | CO_DECPRE
  | CO_DECPOST

end
