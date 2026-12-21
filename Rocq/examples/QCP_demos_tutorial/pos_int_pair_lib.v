From Stdlib Require Import ZArith Bool String List.
From Corelib Require Import RelationClasses Morphisms.
From Stdlib Require Import Psatz Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Section WithCEnv.
Context {cenv_inst : CNotation.CEnv}.
Import CNotation.

Definition store_pos_int_pair (p: addr) (x y: Z): Assertion :=
  “ x >= 0 ”
  && “ y >= 0 ”
  && &(p # struct "int_pair" ->ₛ "a") # Int |-> x
  ** &(p # struct "int_pair" ->ₛ "b") # Int |-> y.

Definition store_pos_int_pair_x_only (p: addr) (x y: Z): Assertion :=
  “ x >= 0 ”
  && “ y >= 0 ”
  && &(p # struct "int_pair" ->ₛ "a") # Int |-> x.

Definition store_pos_int_pair_y_only (p: addr) (x y: Z): Assertion :=
  “ x >= 0 ”
  && “ y >= 0 ”
  && &(p # struct "int_pair" ->ₛ "b") # Int |-> y.

End WithCEnv.
