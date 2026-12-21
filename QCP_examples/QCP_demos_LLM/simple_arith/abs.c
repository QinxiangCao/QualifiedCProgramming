

#include "stdlib.h"

int abs(int x)
/*@ default */
{
  if (x < 0) {
    return -x;
  }
  else {
    return x;
  }
}
