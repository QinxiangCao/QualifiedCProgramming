#ifndef QCP_STDLIB_H
#define QCP_STDLIB_H

#include "stddef.h"

/* Reuses the contract verified by QCP_demos_human/simple_arith/abs.c.
 * INT_MIN is excluded because its absolute value is not representable.
 * See README.md for the proof interface and verification trust boundary.
 */
/*@ Extern (Zabs : Z -> Z) */

int abs(int x)
/*@ Require INT_MIN < x && x <= INT_MAX && emp
    Ensure __return == Zabs(x) && emp
*/;

#endif /* QCP_STDLIB_H */
