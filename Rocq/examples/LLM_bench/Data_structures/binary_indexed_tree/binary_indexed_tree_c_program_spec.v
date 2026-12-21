From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree Require Export binary_indexed_tree_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_lib.
Module Export ProgramPredicates := binary_indexed_tree_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (bit_l: (@list Z)),
ALL (n: Z),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as bit), (_ as pos)) =>
  (“ (1 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX))) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )))
  (fun '((_ as bit), (_ as pos)) retval =>
  (“ (retval = (FenwickPrefixSum (a) (pos))) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )))
  F.
End WithCEnv.
End query.
Module add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (bit_l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], void)%ctype
  (fun '((_ as bit), ((_ as n), ((_ as pos), (_ as delta)))) =>
  (“ (1 <= n) ”
  &&  “ ((2 * n ) <= INT_MAX) ”
  &&  “ (1 <= pos) ”
  &&  “ (pos <= n) ”
  &&  “ (FenwickRep a bit_l n ) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) (a)))) <= INT_MAX))) ”
  &&  “ forall (lo : Z), forall (hi : Z), ((((1 <= lo) /\ (lo <= hi)) /\ (hi <= n)) -> ((INT_MIN <= (ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta))))))) /\ ((ListLib.sum (((@sublist Z) (lo) ((hi + 1 )) ((FenwickAddArray (a) (pos) (delta)))))) <= INT_MAX))) ”
  &&  (IntArray.full bit (n + 1 ) bit_l )))
  (fun '((_ as bit), ((_ as n), ((_ as pos), (_ as delta)))) (_ : unit) =>
  (EX (bit_l1: (@list Z)) ,
  “ (FenwickRep (FenwickAddArray (a) (pos) (delta)) bit_l1 n ) ”
  &&  (IntArray.full bit (n + 1 ) bit_l1 )))
  F.
End WithCEnv.
End add.
Module lowbit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (1 <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (FenwickLowbit (x))) ”
  &&  emp))
  F.
End WithCEnv.
End lowbit.
End Specs.

Module FnPtrSpec.
Module query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "query" ) ) Specs.query.default.
End WithCEnv.
End query.
Module add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add" ) ) Specs.add.default.
End WithCEnv.
End add.
Module lowbit.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "lowbit" ) ) Specs.lowbit.default.
End WithCEnv.
End lowbit.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
