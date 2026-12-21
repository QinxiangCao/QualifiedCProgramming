From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.typeinfer Require Export tool_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.typeinfer.typeinfer_lib.
Module Export ProgramPredicates := tool_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
