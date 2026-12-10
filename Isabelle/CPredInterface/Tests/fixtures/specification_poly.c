/*@ Extern Coq (rev : {A} -> list A -> list A) */
void specification_poly(void)
/*@ low Require emp Ensure emp */
/*@ high <= low With {A} (xs : list A)
    Require rev(xs) == xs && emp Ensure emp */
;
