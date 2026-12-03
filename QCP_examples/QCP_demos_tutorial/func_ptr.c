/* Function-pointer tutorial: pure results, heap updates, and framing. */

int inc(int x)
/*@ Require x < INT_MAX && emp
    Ensure __return == x + 1 && emp
*/
{
    return x + 1;
}

int apply_twice(int x, int (*step)(int))
/*@ Require x <= INT_MAX - 2 && emp &&
            (step |= int (int v)
                Require v < INT_MAX && emp
                Ensure __return == v + 1 && emp)
    Ensure __return == x + 2 && emp
*/
{
    int y = step(x);
    return step(y);
}

/* Require the concrete callback contract in the function environment. */
int add_two(int x)
/*@ Require x <= INT_MAX - 2 && emp &&
            (inc |= int (int v)
                Require v < INT_MAX && emp
                Ensure __return == v + 1 && emp)
    Ensure __return == x + 2 && emp
*/
{
    return apply_twice(x, inc);
}

/* The callback owns and updates one integer cell. */
void inc_cell(int *p)
/*@ With x
    Require x < INT_MAX && store(p, x)
    Ensure store(p, x + 1)
*/
{
    *p = *p + 1;
}

void apply_twice_cell(int *p, void (*step)(int *))
/*@ With x
    Require x <= INT_MAX - 2 && store(p, x) &&
            (step |= void (int *cell)
                With v
                Require v < INT_MAX && store(cell, v)
                Ensure store(cell, v + 1))
    Ensure store(p, x + 2)
*/
{
    step(p);
    step(p);
}

/* The disjoint cell at q is framed across both indirect calls. */
/* The concrete function contract describes the function environment;
 * store(p, x) * store(q, y) describes the owned data memory.
 * The current generator requires this registration contract explicitly.
 */
void add_two_cell_framed(int *p, int *q)
/*@ With x y
    Require x <= INT_MAX - 2 && store(p, x) * store(q, y) &&
            (inc_cell |= void (int *cell)
                With v
                Require v < INT_MAX && store(cell, v)
                Ensure store(cell, v + 1))
    Ensure store(p, x + 2) * store(q, y)
*/
{
    apply_twice_cell(p, inc_cell);
}
