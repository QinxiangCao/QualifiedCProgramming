#include "SymExec/IsabellePrint/IsabelleSacPrinter.h"
#include "SymExec/AsrtDef/FpValDef.h"
#include <math.h>
#include <string.h>
struct environment env;

/* Exercise the backend at its AST boundary, including bytes unavailable in char*. */
int main(int argc,char **argv) {
  if(argc!=2)return 2;
  if(!strcmp(argv[1],"bytes")){
    unsigned char bytes[256];for(unsigned i=0;i<256;i++)bytes[i]=(unsigned char)i;
    IsabellePrintBytes(bytes,sizeof(bytes),stdout);
  } else if(!strncmp(argv[1],"real:",5))IsabellePrintRealText(argv[1]+5,stdout);
  else {
    struct FpVal values[]={FpVal_FP32(-0.0f),FpVal_FP64(-0.0),FpVal_FP128(-0.0L),
      FpVal_FP32(1.5f),FpVal_FP64(0x1p-1074),FpVal_FP128(1.5L),
      FpVal_FP32(INFINITY),FpVal_FP64(-INFINITY),FpVal_FP128(NAN)};
    for(unsigned i=0;i<sizeof(values)/sizeof(*values);i++){
      PrintFpValSacFile(&values[i],stdout);fputc('\t',stdout);
      IsabellePrintFpValue(&values[i],stdout);fputc('\n',stdout);
    }
  }
  fputc('\n',stdout);return 0;
}
