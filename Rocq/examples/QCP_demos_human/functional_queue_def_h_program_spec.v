From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export functional_queue_def_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.functional_queue_lib.
Module Export ProgramPredicates := functional_queue_def_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
