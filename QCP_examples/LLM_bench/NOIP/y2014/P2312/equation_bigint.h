#ifndef NOIP2014_EQUATION_BIGINT_H
#define NOIP2014_EQUATION_BIGINT_H

/* One independently owned signed decimal integer, least significant digit first.
   Zero has sign=0, length=1, digits[0]=0. Nonzero values have sign=-1 or 1
   and a nonzero highest active digit. Digits beyond length are scratch space. */
struct EquationBigInt {
    int sign;
    int length;
    int digits[10610];
};

#endif
