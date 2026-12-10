theory SetoidRewrite
  imports AUXLib.Morphisms "HOL-Eisbach.Eisbach"
begin

named_theorems aux_setoid_rewrite

method setoid_rewrite = (simp only: aux_setoid_rewrite)

end
