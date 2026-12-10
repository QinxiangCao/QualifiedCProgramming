struct Inner { int x; };
struct Outer { struct Inner inner; };
void program_fields(struct Outer *p)
/*@ With (q : Z)
    Require &(p->inner.x) == q && emp
    Ensure emp */
{}
