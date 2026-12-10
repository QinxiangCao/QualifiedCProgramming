theory COps_Test
  imports SimpleC_Common.COps
begin

lemma CUop_exhaustive:
  "x = CO_UMINUS \<or> x = CO_UPLUS \<or> x = CO_NOTBOOL \<or> x = CO_NOTINT"
  by (cases x; simp)

lemma CBinop_exhaustive:
  "x = CO_PLUS \<or> x = CO_MINUS \<or> x = CO_MUL \<or> x = CO_DIV \<or>
   x = CO_MOD \<or> x = CO_LT \<or> x = CO_GT \<or> x = CO_LE \<or>
   x = CO_GE \<or> x = CO_EQ \<or> x = CO_NE \<or> x = CO_AND \<or>
   x = CO_OR \<or> x = CO_XOR \<or> x = CO_SHL \<or> x = CO_SHR \<or>
   x = CO_BAND \<or> x = CO_BOR"
  by (cases x; simp)

lemma CAssignType_exhaustive:
  "x = CO_ASSIGN \<or> x = CO_PLUS_ASSIGN \<or> x = CO_MINUS_ASSIGN \<or>
   x = CO_MUL_ASSIGN \<or> x = CO_DIV_ASSIGN \<or> x = CO_MOD_ASSIGN \<or>
   x = CO_AND_ASSIGN \<or> x = CO_OR_ASSIGN \<or> x = CO_XOR_ASSIGN \<or>
   x = CO_SHL_ASSIGN \<or> x = CO_SHR_ASSIGN"
  by (cases x; simp)

lemma CIncDecType_exhaustive:
  "x = CO_INCPRE \<or> x = CO_INCPOST \<or> x = CO_DECPRE \<or> x = CO_DECPOST"
  by (cases x; simp)

end
