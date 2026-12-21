From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.energy_necklace Require Export energy_necklace_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.energy_necklace.energy_necklace_lib.
Module Export ProgramPredicates := energy_necklace_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module energyNecklace.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (beads_l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as beads), (_ as n)) =>
  (“ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ (((@Zlength Z) (beads_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) beads_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) beads_l ) ”
  &&  “ forall (ev : (@list Z)), forall (start : Z), forall (energy : Z), (((((EnergyValsDuplicated beads_l ev n ) /\ (0 <= start)) /\ (start < n)) /\ (EnergyIntervalPlan ev start ((start + n ) - 1 ) energy )) -> (energy <= 2100000000)) ”
  &&  (IntArray.full beads n beads_l )))
  (fun '((_ as beads), (_ as n)) retval =>
  (“ (EnergyNecklaceAnswer beads_l n retval ) ”
  &&  (IntArray.full beads n beads_l )))
  F.
End WithCEnv.
End energyNecklace.
End Specs.

Module FnPtrSpec.
Module energyNecklace.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "energyNecklace" ) ) Specs.energyNecklace.default.
End WithCEnv.
End energyNecklace.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
