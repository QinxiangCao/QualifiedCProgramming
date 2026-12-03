# Mini-GMP Gaussian-elimination tests

- `test_row_roundtrip_mod_gmp.c` applies three elementary row operations and
  their inverses, then compares the restored matrix with the original. Its
  contract states matrix equality and a `true` return value.
- `test_gauss_solution_mod_gmp.c` solves a copy of the augmented matrix and
  substitutes the computed solution into the original equations. A `true`
  result guarantees `gauss_success`; `false` does not assert unsolvability.

The six helper functions in this directory have separate proofs. Existing
row-operation, solver, and Mini-GMP dependencies remain in
`QCP_examples/Applications_human/gmp/` and the corresponding Rocq directory.
The test proofs are in `Rocq/examples/test_code_verify/`.

From the repository root, compile both tests and all helper proof checks:

```bash
dune build \
  Rocq/examples/test_code_verify/test_row_roundtrip_mod_gmp_goal_check.vo \
  Rocq/examples/test_code_verify/test_gauss_solution_mod_gmp_goal_check.vo \
  Rocq/examples/test_code_verify/copy_matrix_gmp_goal_check.vo \
  Rocq/examples/test_code_verify/create_matrix_gmp_goal_check.vo \
  Rocq/examples/test_code_verify/free_matrix_gmp_goal_check.vo \
  Rocq/examples/test_code_verify/matrix_equal_gmp_goal_check.vo \
  Rocq/examples/test_code_verify/create_inverse_coefficients_gmp_goal_check.vo \
  Rocq/examples/test_code_verify/check_solution_mod_gmp_goal_check.vo
```

For QCP VC generation, retain the existing GMP strategy search paths and add
`-IQCP_examples/Applications_human/` to the include paths: the shared GMP
strategy files include headers relative to that directory. The logical
namespace for these eight cases is `SimpleC.EE.test_code_verify`.
