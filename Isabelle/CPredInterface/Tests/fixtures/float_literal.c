float float_literal(float *p)
/*@ Require data_at(p, float, fp32(1.5))
    Ensure __return == fp32(1.5) && emp */
{ return *p; }
