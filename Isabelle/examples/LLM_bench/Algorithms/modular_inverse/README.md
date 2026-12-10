# Modular Inverse

`modular_inverse_lib.thy` preserves the source definition: existence of integer
coefficients satisfying Bézout's equation. Positivity, coprimality, and normalized
result bounds are not added to this definition.

The exgcd call uses the function contract declared in the C input; its
implementation is not re-proved by this case.
`Tests/Modular_Inverse_Library_Test.thy` checks negative results, nonexistent
inverses, and zero modulus.

Manual contains proofs for primary obligations and splits; auto obligations
retain external trust. Check the current package using
[Validation](../../../../docs/VALIDATION.md).
