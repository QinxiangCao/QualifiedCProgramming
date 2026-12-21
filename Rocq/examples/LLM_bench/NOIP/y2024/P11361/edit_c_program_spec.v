From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2024.P11361 Require Export edit_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2024.P11361.edit_lib.
Module Export ProgramPredicates := edit_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module maximum_matches.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i8;  * i8;  * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (u: (@list Z)),
ALL (v: (@list Z)),
ALL (p: (@list Z)),
ALL (q: (@list Z)),
HoareFun ([i32;  * i8;  * i8;  * i8;  * i8], i32)%ctype
  (fun '((_ as n), ((_ as s1), ((_ as s2), ((_ as t1), (_ as t2))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (u)) = n) ”
  &&  “ (((@Zlength Z) (v)) = n) ”
  &&  “ (((@Zlength Z) (p)) = n) ”
  &&  “ (((@Zlength Z) (q)) = n) ”
  &&  “ (edit_binary_pair u p n ) ”
  &&  “ (edit_binary_pair v q n ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )))
  (fun '((_ as n), ((_ as s1), ((_ as s2), ((_ as t1), (_ as t2))))) retval =>
  (“ (edit_spec u v p q retval ) ”
  &&  (CharArray.full s1 n u )
  **  (CharArray.full s2 n v )
  **  (CharArray.full t1 n p )
  **  (CharArray.full t2 n q )))
  F.
End WithCEnv.
End maximum_matches.
Module read_block.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (s0: (@list Z)),
ALL (t0: (@list Z)),
ALL (oldc: (@list Z)),
ALL (olde: Z),
HoareFun ([ * i8;  * i8; i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as s), ((_ as movable), ((_ as n), ((_ as start), ((_ as block_end), (_ as remaining)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= start) ”
  &&  “ (start < n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (oldc)) = 2) ”
  &&  “ (edit_binary_pair s0 t0 n ) ”
  &&  “ (edit_boundary t0 start ) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 oldc )
  **  ((block_end) # Int  |-> olde)))
  (fun '((_ as s), ((_ as movable), ((_ as n), ((_ as start), ((_ as block_end), (_ as remaining)))))) (_ : unit) =>
  (EX (e: Z)  (c: (@list Z)) ,
  “ (start < e) ”
  &&  “ (e <= n) ”
  &&  “ (((@Zlength Z) (s0)) = n) ”
  &&  “ (((@Zlength Z) (t0)) = n) ”
  &&  “ (((@Zlength Z) (c)) = 2) ”
  &&  “ (edit_block t0 start e ) ”
  &&  “ (((@Znth Z) (0) (c) (0)) = (edit_count (((@sublist Z) (start) (e) (s0))) (48))) ”
  &&  “ (((@Znth Z) (1) (c) (0)) = (edit_count (((@sublist Z) (start) (e) (s0))) (49))) ”
  &&  “ (0 <= ((@Znth Z) (0) (c) (0))) ”
  &&  “ (0 <= ((@Znth Z) (1) (c) (0))) ”
  &&  “ ((((@Znth Z) (0) (c) (0)) + ((@Znth Z) (1) (c) (0)) ) = (e - start )) ”
  &&  “ (edit_boundary t0 e ) ”
  &&  (CharArray.full s n s0 )
  **  (CharArray.full movable n t0 )
  **  (IntArray.full remaining 2 c )
  **  ((block_end) # Int  |-> e)))
  F.
End WithCEnv.
End read_block.
End Specs.

Module FnPtrSpec.
Module maximum_matches.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "maximum_matches" ) ) Specs.maximum_matches.default.
End WithCEnv.
End maximum_matches.
Module read_block.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "read_block" ) ) Specs.read_block.default.
End WithCEnv.
End read_block.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
