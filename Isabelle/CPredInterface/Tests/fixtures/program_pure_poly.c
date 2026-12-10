/*@ Extern Coq (rev : {A} -> list A -> list A) */
void program_pure_poly(void)
/*@ With {A} {B} (xs : list A) (ys : list B)
    Require emp
    Ensure rev(xs) == xs && rev(ys) == ys && emp */
{}
