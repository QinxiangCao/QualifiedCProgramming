From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1064 Require Export P1064_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1064.P1064_lib.
Module Export ProgramPredicates := P1064_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module maximize_shopping_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * (CT_array (i32) (Some 3));  * (CT_array (i32) (Some 3201))], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (data: (@list (@list Z))),
ALL (table: (@list (@list Z))),
HoareFun ([i32; i32;  * (CT_array (i32) (Some 3));  * (CT_array (i32) (Some 3201))], i32)%ctype
  (fun '((_ as budget), ((_ as item_count), ((_ as items), (_ as dp)))) =>
  (“ (1 <= budget) ”
  &&  “ (budget <= 32000) ”
  &&  “ (1 <= item_count) ”
  &&  “ (item_count <= 60) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < item_count)) -> ((((((((0 <= (Znth 0 (Znth j data inhabitant) 0)) /\ ((Znth 0 (Znth j data inhabitant) 0) <= 10000)) /\ (((Znth 0 (Znth j data inhabitant) 0) % ( 10 ) ) = 0)) /\ (1 <= (Znth 1 (Znth j data inhabitant) 0))) /\ ((Znth 1 (Znth j data inhabitant) 0) <= 5)) /\ (0 <= (Znth 2 (Znth j data inhabitant) 0))) /\ ((Znth 2 (Znth j data inhabitant) 0) <= item_count)) /\ (((Znth 2 (Znth j data inhabitant) 0) = 0) \/ ((Znth 2 (Znth ((Znth 2 (Znth j data inhabitant) 0) - 1 ) data inhabitant) 0) = 0)))) ”
  &&  “ forall (a : Z), forall (b : Z), forall (c : Z), (((((((0 <= a) /\ (a < b)) /\ (b < c)) /\ (c < item_count)) /\ ((Znth 2 (Znth a data inhabitant) 0) = (Znth 2 (Znth b data inhabitant) 0))) /\ ((Znth 2 (Znth b data inhabitant) 0) = (Znth 2 (Znth c data inhabitant) 0))) -> ((Znth 2 (Znth a data inhabitant) 0) = 0)) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table )))
  (fun '((_ as budget), ((_ as item_count), ((_ as items), (_ as dp)))) retval =>
  (EX (table_out: (@list (@list Z))) ,
  “ (ShoppingMaximum data item_count item_count budget retval ) ”
  &&  (IntArray2.full items 60 3 data )
  **  (IntArray2.full dp 61 3201 table_out )))
  F.
End WithCEnv.
End maximize_shopping_value.
End Specs.

Module FnPtrSpec.
Module maximize_shopping_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "maximize_shopping_value" ) ) Specs.maximize_shopping_value.default.
End WithCEnv.
End maximize_shopping_value.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
