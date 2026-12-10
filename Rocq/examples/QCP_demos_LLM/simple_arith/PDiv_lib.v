From Stdlib Require Import String.
From Stdlib Require Import ZArith Bool List.
From Corelib Require Import RelationClasses Morphisms.
From Stdlib Require Import Psatz Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.

Export naive_C_Rules.
Local Open Scope sac.

Definition Pos_Div (a b default : Z) :=
  if (Z.eq_dec b 0) then default 
  else let c := a ÷ b in 
    if (Z_lt_ge_dec c 0) then default
    else c.
