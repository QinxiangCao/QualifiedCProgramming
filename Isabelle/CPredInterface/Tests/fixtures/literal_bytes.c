/*@ Extern Coq (StringLength : String -> Z) */
void literal_bytes(void)
/*@ Require StringLength("a\n\"\\") == 4 && emp
    Ensure emp */
{}
