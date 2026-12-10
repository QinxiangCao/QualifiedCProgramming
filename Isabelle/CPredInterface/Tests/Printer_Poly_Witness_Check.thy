theory Printer_Poly_Witness_Check imports Printer_Poly_Witness_Proof begin
locale Poly_Verified = Poly_Operations +
 fixes TA :: "'a itself" and TB :: "'b itself" and TC :: "'c::linorder itself"
begin
sublocale verified: Poly_Correct TA TB TC
  by unfold_locales (rule poly_proofs)+
end
end
