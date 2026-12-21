/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2017.P3951.p3951_lib */
/*@ Extern
 (ValidCoins : Z -> Z -> Prop)
 (LargestUnpayable : Z -> Z -> Z -> Prop)
*/
long long largest_unpayable(long long first, long long second)
/*@ Require 1<=first && first<=1000000000 && 1<=second && second<=1000000000 && ValidCoins(first,second)
    Ensure LargestUnpayable(first,second,__return) &&
           __return==first*second-first-second
*/
{
 return first*second-first-second;
}
