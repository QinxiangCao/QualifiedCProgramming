From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import memmove_bytes_c_program.
From SimpleC.EE.stdlib.glibc Require Import memmove_bytes_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.stdlib.glibc Require Import memmove_bytes_c_program_spec.
Import memmove_bytes_c_program_spec.ProgramPredicates.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.memmove_lib.
Local Open Scope sac_scope.

