From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_tutorial Require Export pos_int_pair_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_lib.
Module Export ProgramPredicates := pos_int_pair_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
