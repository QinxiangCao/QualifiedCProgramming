struct list {
   int data;
   struct list *next;
};

/*@ Extern Coq (listrep : Z -> Assertion)
               (lseg: Z -> Z -> Assertion)
               (listboxseg: Z -> Z -> Assertion)
               (sll_tag : Z -> Prop)
 */

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_human.sll_shape_lib */
/*@ Import Lean import SimpleC.EE.QCP_demos_LLM.sll_shape_lib */
/*@ Import Lean open SimpleC.EE.QCP_demos_LLM */

/*@ include strategies "sll_shape.strategies" */

/*@ Printing Lean Name listrep := SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listrep */
/*@ Printing Lean Name lseg := SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.lseg */
/*@ Printing Lean Name listboxseg := SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.listboxseg */
/*@ Printing Lean Name sll_tag := SimpleC.EE.QCP_demos_LLM.generated.sll_auto_goal.sll_tag */
