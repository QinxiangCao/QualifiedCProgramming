/*@ Import Isabelle imports Source_Annotation_Test_Lib */
//@ Import Isabelle unbundle annotation_pair
/*@ Printing Isabelle Name carrier := Source_Annotation_Test_Lib.carrier */
/*@ Printing Isabelle Name box := Source_Annotation_Test_Lib.box */
/*@ Printing Isabelle Name record_data := Source_Annotation_Test_Lib.record_data */
/*@ Printing Isabelle Name left_field := test_left */
/*@ Extern Coq (carrier :: *) (box :: * => *) */
/*@ Extern Coq Record record_data {
    left_field : Z;
    right_field : Z;
} */
/*@ Extern Coq (carrier_value : carrier -> Z)
               (box_contents : {A} -> box A -> list A) */

int source_annotation_types(void)
/*@ With (c : carrier) (b : box Z) (r : record_data)
    Require emp
    Ensure __return == carrier_value(c) + r.left_field + Zlength(box_contents(b)) && emp
*/
{
    return 0;
}
