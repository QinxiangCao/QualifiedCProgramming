struct queue {
  struct list * l1;
  struct list * l2;
};

/*@ Import Coq Require Import SimpleC.EE.QCP_demos_human.functional_queue_lib */
/*@ Import Lean import SimpleC.EE.QCP_demos_LLM.functional_queue_lib */
/*@ Import Lean open SimpleC.EE.QCP_demos_LLM */

/*@ Extern Coq (store_queue : Z -> list Z -> Assertion)
 */

/*@ include strategies "functional_queue.strategies" */