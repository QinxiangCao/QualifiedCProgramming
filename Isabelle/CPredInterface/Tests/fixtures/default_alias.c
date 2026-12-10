/*@ Extern Coq Bools := list bool */
void default_alias(void)
/*@ With (xs : Bools) (b : bool)
    Require xs[0] == b && emp
    Ensure emp */
{}
