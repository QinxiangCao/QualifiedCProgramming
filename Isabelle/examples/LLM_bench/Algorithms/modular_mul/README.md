# Modular Multiplication

`modular_mul_lib.thy` corresponds to two source definitions and four theorems.
Odd-step `Z.div` uses HOL `div`; even-step `Z.quot` and `Z.rem` use truncating
arithmetic. General library theorems retain negative inputs.

`Tests/Modular_Mul_Library_Test.thy` covers negative values, remainder
representatives, zero modulus, and division semantics.
Manual contains proofs for primary obligations and splits; auto obligations
retain external trust. See
[Validation](../../../../docs/VALIDATION.md) for current-package checks.
