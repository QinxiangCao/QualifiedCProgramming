(* Common library imports for generated VC goals and proofs. *)
Require Export Coq.ZArith.ZArith.
Require Export Coq.Bool.Bool.
Require Export Coq.Strings.String.
Require Export Coq.Strings.Ascii.
Require Export Coq.Lists.List.
Require Export Coq.Classes.RelationClasses.
Require Export Coq.Classes.Morphisms.
Require Export Coq.micromega.Psatz.
Require Export Coq.Sorting.Permutation.
From AUXLib Require Export int_auto Axioms Feq Inhabited ListLib VMap.
Require Export SetsClass.SetsClass.
From SimpleC.SL Require Export Mem SeparationLogic.
Require Export Logic.LogicGenerator.demo932.Interface.

Export SetsNotation.
Export ListNotations.
Open Scope Z_scope.
Open Scope sets.
Open Scope string_scope.
Open Scope list.
