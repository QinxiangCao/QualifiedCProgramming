# Mini-GMP verification tests

- `test_row_roundtrip_mod_gmp.c` applies three elementary row operations and
  their inverses, then compares the restored matrix with the original. Its
  contract states matrix equality and a `true` return value.
- `test_gauss_solution_mod_gmp.c` solves a copy of the augmented matrix and
  substitutes the computed solution into the original equations. A `true`
  result guarantees `gauss_success`; `false` does not assert unsolvability.
- `test_mpz_div_identity.c` contains two property-checking functions:
  `check_mpz_div_identity(a,b,q,r)` computes `b*q+r` and returns `1` exactly
  when it equals `a`, without assuming the candidates `q,r` are correct.
  `test_mpz_div_identity(a,b)` obtains a quotient with `mpz_div_qr`, obtains
  a remainder independently on a copy with `mpz_tdiv_r`, and calls that
  checker. Its contract requires `b != 0` and guarantees a return value of
  `1` and `a = b*(a/b) + a%b`, using truncation toward zero for signed
  integers (`Z.quot`/`Z.rem`). Both operands may have multiple limbs.
  Inputs are supplied by the caller; the test contains no random generator.
  An external fuzz driver can repeatedly supply valid inputs. The functions
  preserve their separate input objects and clear and free all temporaries.
  As in the other clients, verification uses the existing Mini-GMP helper
  contracts and assumes successful allocation. This checks the reconstruction
  identity; it does not independently test the remainder bound or sign.
  The corresponding Rocq case is `di_*` in `Rocq/examples/test_code_verify/`.
- `mpz_gcd_divides_check.c` checks that `gcd(a,b)` divides both inputs by
  computing their remainders. When the gcd is zero, it checks that both
  inputs are zero instead of dividing by zero. The contract covers all
  integer values, including `(0,0)`, and guarantees a return value of `1`.
- `mpz_gcd_greatest_check.c` computes the gcd and compares an arbitrary
  common divisor `d` with it. Assuming `d` divides both inputs and the
  inputs are not both zero, its contract guarantees `d <= gcd(a,b)` and
  a return value of `1`. Signed inputs and signed divisors are allowed.

- `mpz_common_divisor_gcd_check.c` checks the other divisibility direction:
  if `d` divides both `a` and `b`, then `d` divides `gcd(a,b)`. It computes
  the gcd and checks its remainder modulo `d`; for `d = 0`, it checks the
  gcd is zero without dividing. Unlike the greatest-divisor bound, this
  property also covers `(a,b) = (0,0)` and needs no nonzero-pair premise.

All three gcd checks preserve their input objects and clear and free temporary
objects. As in the existing clients, supplied input objects occupy separate
storage and allocation is assumed to succeed. Strict `<` would be false
when `d = gcd(a,b)`. The nonzero-input-pair premise in the greatest-divisor
check is necessary because every integer divides zero, while `gcd(0,0)=0`.

The six helper functions in this directory have separate proofs. Existing
row-operation, solver, and Mini-GMP dependencies remain in
`QCP_examples/Applications_human/gmp/` and the corresponding Rocq directory.
The test proofs are in `Rocq/examples/test_code_verify/`.

From the repository root, compile all tests and helper proof checks:

```bash
dune build \
  Rocq/examples/test_code_verify/di_goal_check.vo \
  Rocq/examples/test_code_verify/mpz_common_divisor_gcd_check_goal_check.vo \
  Rocq/examples/test_code_verify/mpz_gcd_divides_check_goal_check.vo \
  Rocq/examples/test_code_verify/mpz_gcd_greatest_check_goal_check.vo \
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
namespace for these cases is `SimpleC.EE.test_code_verify`.
On Windows, use `.\dune.cmd build` with the same targets.
