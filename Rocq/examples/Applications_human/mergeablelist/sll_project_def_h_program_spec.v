From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.mergeablelist Require Export sll_project_def_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.mergeablelist.sll_project_lib.
Module Export ProgramPredicates := sll_project_def_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
