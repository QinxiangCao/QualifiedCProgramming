/*@ Extern Coq (rev : {A} -> list A -> list A) */
void type_annotations(void)
/*@ With {A} {B} (x : Z) (xs : list A) (ys : list B)
Require x + 1 >= 0 && rev(xs) == xs && rev(ys) == ys && emp
Ensure emp */
{}
