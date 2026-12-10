theory Assertion_Test
  imports SimpleC_SL.Assertion
begin

lemma assertion_store_weakening:
  "assertion_model.GammaD1 (assertion_sl.store_byte p v) (assertion_sl.store_byte_noninit p)"
  by (rule assertion_sl.store_byte_weaken)

lemma assertion_sepcon_conflict:
  "assertion_model.GammaD1
    (assertion_model.sepconL (assertion_sl.store_byte_noninit p) (assertion_sl.store_byte_noninit p))
    (assertion_model.coq_prop_L False)"
  by (rule assertion_sl.dup_store_byte_noninit)

end
