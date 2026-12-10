/*@ Extern Coq (rev : {A} -> list A -> list A) */
void program_poly(void)
/*@ With {A} (xs : list A)
    Require rev(xs) == xs && emp
    Ensure emp */
{}
