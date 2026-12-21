/*@ Import Coq Require Import SimpleC.EE.Applications_human.fme.fme_lib */


/*@ Extern (Constraint :: *) */
/*@ Extern (BP :: *) */
/*@ Extern (Zgcd : Z -> Z -> Z) */
/*@ Extern (coef_Znth : Z -> Constraint -> Z -> Z) */
/*@ Extern (coef_Zlength : Constraint -> Z) */
/*@ Extern (coef_replace_Znth: Z -> Z -> Constraint -> Constraint) */
/*@ Extern (coef_pre_eq: Z -> Constraint -> Constraint -> Prop) */
/*@ Extern (coef_array : Z -> Z -> Constraint -> Assertion) */
/*@ Extern (coef_array_missing_i_rec: Z -> Z -> Z -> Z -> Constraint -> Assertion) */
/*@ Extern (InequList : Z -> Z -> list Constraint -> Assertion) */
/*@ Extern (InequList_seg : Z -> Z -> Z -> list Constraint -> Assertion) */
/*@ Extern (InequList_nth_pos : Z -> list Constraint -> Prop) */
/*@ Extern (InequList_nth_neg : Z -> list Constraint -> Prop) */
/*@ Extern (BoundPair : Z -> Z -> BP -> Assertion) */
/*@ Extern (eliminate_xn : Z -> list Constraint -> BP -> Prop) */
/*@ Extern (generate_new_constraint : Z -> Constraint -> Constraint -> Constraint -> Prop) */
/*@ Extern (generate_new_constraint_partial : Z -> Z -> Z -> Z -> Constraint -> Constraint -> Constraint -> Prop) */
/*@ Extern (generate_new_constraints : Z -> list Constraint -> list Constraint -> list Constraint -> Prop) */
/*@ Extern (generate_new_constraints_partial : Z -> list Constraint -> Constraint -> list Constraint -> list Constraint -> list Constraint -> Prop) */
/*@ Extern (form_BP : list Constraint -> list Constraint -> list Constraint -> BP -> Prop) */
/*@ Extern (LP_implies : list Constraint -> list Constraint -> Prop) */
/*@ Extern (in_int_range : Z -> Z -> Constraint -> Prop) */
/*@ Extern (abs_in_int_range : Z -> Constraint -> Prop) */
/*@ Extern (LP_abs_in_int_range : Z -> list Constraint -> Prop)
               (UNSAT : list Constraint -> Prop)
               (NonPos : list Constraint -> Prop) 
               (InequList_Zeros : list Constraint -> Z -> Z -> Prop)
              */

/*@ include strategies "fme.strategies" */
