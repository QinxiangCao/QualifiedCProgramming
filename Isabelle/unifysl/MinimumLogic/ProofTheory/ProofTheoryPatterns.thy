theory ProofTheoryPatterns
  imports
    "../../GeneralLogic/ProofTheory/ProofTheoryPatternsD1"
    "./ProofTheoryPatternsP"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/ProofTheory/ProofTheoryPatterns.v
  Rocq SHA-256: E57C7AFF0E185C8B78FD0DC242A8E22A8378EBCE880EFBE4E8DF381763B46F4D
  Lean: Lean/unifysl/Unifysl/MinimumLogic/ProofTheory/ProofTheoryPatterns.lean
  Lean SHA-256: 1EB4E682C53371A7A626FCCD3A49422C09A6D0BA395FD9C590165C599D73AFE0

  This source module is itself an aggregation/alias module.  Isabelle theory
  imports provide the same D1/P aggregation boundary without duplicating facts.
\<close>

lemmas D1_derivable1_refl = BasicDeduction.derivable1_refl
lemmas P_provable_impp_refl = MinimumAxiomatization.provable_impp_refl

end
