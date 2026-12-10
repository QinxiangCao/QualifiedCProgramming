struct int_pair {
    int a;
    int b;
};

/*@ Extern Coq (store_int_pair : Z -> Z -> Z -> Assertion) */
/*@ include strategies "swap_simple4.strategies" */
/*@ Import Coq Require Import SimpleC.EE.QCP_demos_tutorial.swap_simple1_lib */
/*@ Import Isabelle imports "Strategy_swap_simple4.swap_simple4_lib" */
/*@ Import Lean import SimpleC.EE.QCP_demos_tutorial.swap_simple1_lib */
