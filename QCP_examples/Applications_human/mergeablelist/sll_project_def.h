struct sll {
    unsigned int data;
    struct sll * next;
};

struct sllb {
    struct sll * head;
    struct sll ** ptail;
};

/*@ Import Coq Require Import SimpleC.EE.Applications_human.mergeablelist.sll_project_lib */

/*@ Extern (nil : {A} -> list A)
               (cons : {A} -> A -> list A -> list A)
               (app : {A} -> list A -> list A -> list A)
               (rev : {A} -> list A -> list A)
               (Zlength: {A} -> list A -> Z)
               (sll : Z -> list Z -> Assertion)
               (sllseg : Z -> Z -> list Z -> Assertion)
               (sllbseg : Z -> Z -> list Z -> Assertion)
               (sllb : Z -> list Z -> Assertion)
               (sllb_sll : Z -> list Z -> Assertion)
               (sll_pt : Z -> Z -> list Z -> Assertion)
               (map_mult : Z -> list Z -> list Z)
*/

/*@ Extern (UIntArray::full : Z -> Z -> list Z -> Assertion)
               (UIntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (UIntArray::undef_full : Z -> Z -> Assertion)
               (UIntArray::undef_seg : Z -> Z -> Z -> Assertion)
               (UIntArray::undef_missing_i : Z -> Z -> Z -> Z -> Assertion)
               (UIntArray::seg_shape : Z -> Z -> Z -> Assertion)
               (UIntArray::full_shape : Z -> Z -> Assertion)
               (Znth : {A} -> Z -> list A -> A -> A)
               (replace_Znth : {A} -> Z -> A -> list A -> list A)
*/

/*@ include strategies "sll_project.strategies" */
