From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sll_split_while_c_program.
From SimpleC.EE.QCP_demos_LLM Require Import sll_split_while_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.QCP_demos_LLM Require Import sll_split_while_c_program_spec.
Import sll_split_while_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.sll_merge_rel_lib.
Local Open Scope sac_scope.

Lemma proof_of_split_while_safety_wit_1 : split_while_safety_wit_1.
Proof. Admitted.

Lemma proof_of_split_while_safety_wit_2 : split_while_safety_wit_2.
Proof. Admitted.

Lemma proof_of_split_while_entail_wit_1 : split_while_entail_wit_1.
Proof. Admitted.

Lemma proof_of_split_while_entail_wit_2 : split_while_entail_wit_2.
Proof. Admitted.

Lemma proof_of_split_while_entail_wit_4 : split_while_entail_wit_4.
Proof. Admitted.

Lemma proof_of_split_while_entail_wit_6_1 : split_while_entail_wit_6_1.
Proof. Admitted.

