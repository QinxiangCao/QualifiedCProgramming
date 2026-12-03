struct queue {
  struct list * head;
  struct list * tail;
};

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_human.sll_queue_lib */
/*@ Import Lean import SimpleC.EE.QCP_demos_LLM.sll_queue_lib */
/*@ Import Lean open SimpleC.EE.QCP_demos_LLM */

/*@ Extern Coq (store_queue : Z -> list Z -> Assertion)
 */

/*@ include strategies "sll_queue.strategies" */
