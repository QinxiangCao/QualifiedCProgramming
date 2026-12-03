#ifndef GE_TESTS_H
#define GE_TESTS_H

#include <stdbool.h>
#include "../Applications_human/gmp/minigmp/gmp_def.h"

/* Allocate an initialized, all-zero row-major matrix; empty matrices return NULL.
 * Dimensions and byte counts must fit; nonempty allocation is assumed to succeed.
 * Release the result with free_matrix_gmp using the same dimensions.
 */
mpz_ptr create_matrix_gmp(int rows, int cols);

/* Return a newly allocated, initialized row-major copy of source.
 * An empty matrix returns NULL. The caller clears each copied element and
 * frees the returned array. Dimensions and byte counts must fit; allocation
 * is assumed to succeed for a nonempty matrix.
 */
mpz_ptr copy_matrix_gmp(int rows, int cols, mpz_srcptr source);

/* Compare corresponding integer values in two initialized row-major arrays.
 * Returns true exactly when all entries agree, otherwise false. Inputs are unchanged.
 */
bool matrix_equal_gmp(int rows, int cols, mpz_srcptr left, mpz_srcptr right);

/* Check an arbitrary candidate against a normalized augmented matrix modulo p > 0.
 * Returns true exactly when every equation holds. Inputs are unchanged.
 */
bool check_solution_mod_gmp(int n, mpz_srcptr p, mpz_srcptr aug, mpz_srcptr x);

/* Allocate and initialize the two inverse row-operation coefficients.
 * The caller clears and frees both returned objects. Inputs are unchanged.
 */
void create_inverse_coefficients_gmp(
    mpz_srcptr scale, mpz_srcptr factor, mpz_srcptr p,
    mpz_ptr *inverse_scale, mpz_ptr *inverse_factor);

/* Clear every initialized entry, then free the row-major matrix array.
 * An empty matrix requires no cleanup.
 */
void free_matrix_gmp(int rows, int cols, mpz_ptr matrix);

/* aug is a row-major n-by-(n+1) augmented matrix with entries in [0,p).
 * p is prime; dimensions satisfy the existing GE routines' contracts.
 * All supplied mpz objects are initialized; allocations succeed.
 * Both tests leave aug and the scalar inputs unchanged.
 */

/* Test swap, nonzero scaling, and row elimination, then undo them in reverse.
 * row1 and row2 are distinct valid rows; 0 < scale < p, 0 <= factor < p.
 * Returns true iff every restored entry equals the original entry.
 */
bool test_row_roundtrip_mod_gmp(int n, mpz_srcptr p, mpz_srcptr aug,
                             int row1, int row2,
                             mpz_srcptr scale, mpz_srcptr factor);

/* Solve a copy of aug and substitute the result into the ORIGINAL equations.
 * Returns true when solving and substitution succeed (also for n == 0).
 * Returns false otherwise; false does not prove that no solution exists.
 */
bool test_gauss_solution_mod_gmp(int n, mpz_srcptr p, mpz_srcptr aug);

#endif
