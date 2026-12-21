From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2022.P8866 Require Export meow_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2022.P8866.meow_lib.
Module Export ProgramPredicates := meow_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module eliminate_cards.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (deck: (@list Z)),
ALL (no0: (@list Z)),
ALL (nc0: (@list Z)),
ALL (tb0: (@list (@list Z))),
ALL (pv0: (@list Z)),
ALL (nx0: (@list Z)),
ALL (log0: (@list (@list Z))),
HoareFun ([i32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as k), (_ as cards)))) =>
  (“ (((@Zlength Z) (deck)) = m) ”
  &&  “ (((@Zlength Z) (no0)) = 2000000) ”
  &&  “ (((@Zlength Z) (nc0)) = 602) ”
  &&  “ (((@Zlength Z) (pv0)) = 301) ”
  &&  “ (((@Zlength Z) (nx0)) = 301) ”
  &&  “ (MeowRows tb0 301 3 ) ”
  &&  “ (MeowRows log0 3000000 3 ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 2000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((2 * n ) - 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < m)) -> ((1 <= ((@Znth Z) (q) (deck) (0))) /\ (((@Znth Z) (q) (deck) (0)) <= k))) ”
  &&  “ (MeowEvenCards deck ) ”
  &&  (IntArray.full cards m deck )
  **  (IntArray.full ( &( "next_occurrence" ) ) 2000000 no0 )
  **  (IntArray.full ( &( "next_color" ) ) 602 nc0 )
  **  (IntArray.undef_full ( &( "size" ) ) 301 )
  **  (IntArray.undef_full ( &( "location" ) ) 602 )
  **  (IntArray.undef_full ( &( "available" ) ) 301 )
  **  (IntArray2.full ( &( "stacks" ) ) 301 3 tb0 )
  **  (IntArray.full ( &( "previous" ) ) 301 pv0 )
  **  (IntArray.full ( &( "following" ) ) 301 nx0 )
  **  (IntArray2.full ( &( "operations" ) ) 3000000 3 log0 )
  **  ((( &( "spare" ) )) # Int  |->_)
  **  ((( &( "first" ) )) # Int  |->_)
  **  ((( &( "operation_count" ) )) # Int  |->_)))
  (fun '((_ as n), ((_ as m), ((_ as k), (_ as cards)))) retval =>
  (EX (no: (@list Z))  (nc: (@list Z))  (sz: (@list Z))  (lc: (@list Z))  (tb: (@list (@list Z)))  (pv: (@list Z))  (nx: (@list Z))  (av: (@list Z))  (log: (@list (@list Z)))  (sp: Z)  (h: Z) ,
  “ (((@Zlength Z) (deck)) = m) ”
  &&  “ (((@Zlength Z) (no)) = 2000000) ”
  &&  “ (((@Zlength Z) (nc)) = 602) ”
  &&  “ (((@Zlength Z) (sz)) = 301) ”
  &&  “ (((@Zlength Z) (lc)) = 602) ”
  &&  “ (((@Zlength Z) (av)) = 301) ”
  &&  “ (((@Zlength Z) (pv)) = 301) ”
  &&  “ (((@Zlength Z) (nx)) = 301) ”
  &&  “ (MeowRows tb 301 3 ) ”
  &&  “ (MeowRows log 3000000 3 ) ”
  &&  “ (MeowSpec deck n retval log ) ”
  &&  (IntArray.full cards m deck )
  **  (IntArray.full ( &( "next_occurrence" ) ) 2000000 no )
  **  (IntArray.full ( &( "next_color" ) ) 602 nc )
  **  (IntArray.full ( &( "size" ) ) 301 sz )
  **  (IntArray.full ( &( "location" ) ) 602 lc )
  **  (IntArray.full ( &( "available" ) ) 301 av )
  **  (IntArray2.full ( &( "stacks" ) ) 301 3 tb )
  **  (IntArray.full ( &( "previous" ) ) 301 pv )
  **  (IntArray.full ( &( "following" ) ) 301 nx )
  **  (IntArray2.full ( &( "operations" ) ) 3000000 3 log )
  **  ((( &( "spare" ) )) # Int  |-> sp)
  **  ((( &( "first" ) )) # Int  |-> h)
  **  ((( &( "operation_count" ) )) # Int  |-> retval)))
  F.
End WithCEnv.
End eliminate_cards.
Module remove_bottom.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], void)%ctype :=
  fun F =>
ALL (sp: Z),
ALL (h: Z),
ALL (cnt: Z),
ALL (sz: (@list Z)),
ALL (tb: (@list (@list Z))),
ALL (lc: (@list Z)),
ALL (pv: (@list Z)),
ALL (nx: (@list Z)),
ALL (av: (@list Z)),
ALL (log: (@list (@list Z))),
HoareFun ([i32; i32], void)%ctype
  (fun '((_ as stack), (_ as color)) =>
  (“ (((@Zlength Z) (sz)) = 301) ”
  &&  “ (((@Zlength Z) (lc)) = 602) ”
  &&  “ (((@Zlength Z) (pv)) = 301) ”
  &&  “ (((@Zlength Z) (nx)) = 301) ”
  &&  “ (((@Zlength Z) (av)) = 301) ”
  &&  “ (MeowRows tb 301 3 ) ”
  &&  “ (MeowRows log 3000000 3 ) ”
  &&  “ (1 <= stack) ”
  &&  “ (stack <= 300) ”
  &&  “ (1 <= color) ”
  &&  “ (color <= 601) ”
  &&  “ (1 <= sp) ”
  &&  “ (sp <= 300) ”
  &&  “ (stack <> sp) ”
  &&  “ (0 <= cnt) ”
  &&  “ ((cnt + 2 ) <= 3000000) ”
  &&  “ (2 <= ((@Znth Z) (stack) (sz) (0))) ”
  &&  “ (((@Znth Z) (stack) (sz) (0)) <= 3) ”
  &&  “ (((@Znth Z) (sp) (sz) (0)) = 0) ”
  &&  “ (((@Znth Z) (0) (((@Znth (@list Z)) (stack) (tb) ((@nil Z)))) (0)) = color) ”
  &&  “ (MeowAvailable 300 pv nx av h ) ”
  &&  ((( &( "spare" ) )) # Int  |-> sp)
  **  ((( &( "first" ) )) # Int  |-> h)
  **  ((( &( "operation_count" ) )) # Int  |-> cnt)
  **  (IntArray.full ( &( "size" ) ) 301 sz )
  **  (IntArray2.full ( &( "stacks" ) ) 301 3 tb )
  **  (IntArray.full ( &( "location" ) ) 602 lc )
  **  (IntArray.full ( &( "previous" ) ) 301 pv )
  **  (IntArray.full ( &( "following" ) ) 301 nx )
  **  (IntArray.full ( &( "available" ) ) 301 av )
  **  (IntArray2.full ( &( "operations" ) ) 3000000 3 log )))
  (fun '((_ as stack), (_ as color)) (_ : unit) =>
  (EX (sz1: (@list Z))  (tb1: (@list (@list Z)))  (lc1: (@list Z))  (pv1: (@list Z))  (nx1: (@list Z))  (h1: Z) ,
  “ (((@Zlength Z) (sz)) = 301) ”
  &&  “ (((@Zlength Z) (lc)) = 602) ”
  &&  “ (((@Zlength Z) (pv)) = 301) ”
  &&  “ (((@Zlength Z) (nx)) = 301) ”
  &&  “ (((@Zlength Z) (av)) = 301) ”
  &&  “ (MeowRows tb 301 3 ) ”
  &&  “ (MeowRows log 3000000 3 ) ”
  &&  “ (((@Zlength Z) (sz1)) = 301) ”
  &&  “ (((@Zlength Z) (lc1)) = 602) ”
  &&  “ (((@Zlength Z) (pv1)) = 301) ”
  &&  “ (((@Zlength Z) (nx1)) = 301) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (sp) (0) (((@replace_Znth Z) (stack) ((MeowWanted (stack) (sp) (sz1))) (av)))))) = 301) ”
  &&  “ (MeowRows tb1 301 3 ) ”
  &&  “ (MeowRows ((@replace_Znth (@list Z)) ((cnt + 1 )) (((@cons Z) (2) (((@cons Z) (stack) (((@cons Z) (sp) ((@nil Z)))))))) (((@replace_Znth (@list Z)) (cnt) (((@cons Z) (1) (((@cons Z) (sp) (((@cons Z) (0) ((@nil Z)))))))) (log)))) 3000000 3 ) ”
  &&  “ (MeowBottomUpdate stack sp color sz tb lc sz1 tb1 lc1 ) ”
  &&  “ (MeowAvailable 300 pv1 nx1 ((@replace_Znth Z) (sp) (0) (((@replace_Znth Z) (stack) ((MeowWanted (stack) (sp) (sz1))) (av)))) h1 ) ”
  &&  ((( &( "spare" ) )) # Int  |-> sp)
  **  ((( &( "first" ) )) # Int  |-> h1)
  **  ((( &( "operation_count" ) )) # Int  |-> (cnt + 2 ))
  **  (IntArray.full ( &( "size" ) ) 301 sz1 )
  **  (IntArray2.full ( &( "stacks" ) ) 301 3 tb1 )
  **  (IntArray.full ( &( "location" ) ) 602 lc1 )
  **  (IntArray.full ( &( "previous" ) ) 301 pv1 )
  **  (IntArray.full ( &( "following" ) ) 301 nx1 )
  **  (IntArray.full ( &( "available" ) ) 301 ((@replace_Znth Z) (sp) (0) (((@replace_Znth Z) (stack) ((MeowWanted (stack) (sp) (sz1))) (av)))) )
  **  (IntArray2.full ( &( "operations" ) ) 3000000 3 ((@replace_Znth (@list Z)) ((cnt + 1 )) (((@cons Z) (2) (((@cons Z) (stack) (((@cons Z) (sp) ((@nil Z)))))))) (((@replace_Znth (@list Z)) (cnt) (((@cons Z) (1) (((@cons Z) (sp) (((@cons Z) (0) ((@nil Z)))))))) (log)))) )))
  F.
End WithCEnv.
End remove_bottom.
Module record_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (sp: Z),
ALL (h: Z),
ALL (cnt: Z),
ALL (sz: (@list Z)),
ALL (tb: (@list (@list Z))),
ALL (lc: (@list Z)),
ALL (pv: (@list Z)),
ALL (nx: (@list Z)),
ALL (av: (@list Z)),
ALL (log: (@list (@list Z))),
HoareFun ([i32; i32], void)%ctype
  (fun '((_ as stack), (_ as color)) =>
  (“ (((@Zlength Z) (sz)) = 301) ”
  &&  “ (((@Zlength Z) (lc)) = 602) ”
  &&  “ (((@Zlength Z) (pv)) = 301) ”
  &&  “ (((@Zlength Z) (nx)) = 301) ”
  &&  “ (((@Zlength Z) (av)) = 301) ”
  &&  “ (MeowRows tb 301 3 ) ”
  &&  “ (MeowRows log 3000000 3 ) ”
  &&  “ (1 <= stack) ”
  &&  “ (stack <= 300) ”
  &&  “ (1 <= color) ”
  &&  “ (color <= 601) ”
  &&  “ (1 <= sp) ”
  &&  “ (sp <= 300) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt < 3000000) ”
  &&  “ (0 <= (Znth stack sz 0)) ”
  &&  “ ((Znth stack sz 0) <= 3) ”
  &&  “ (((Znth stack sz 0) = 3) -> ((Znth 2 (Znth stack tb inhabitant) 0) = color)) ”
  &&  “ (MeowAvailable 300 pv nx av h ) ”
  &&  ((( &( "spare" ) )) # Int  |-> sp)
  **  ((( &( "first" ) )) # Int  |-> h)
  **  ((( &( "operation_count" ) )) # Int  |-> cnt)
  **  (IntArray.full ( &( "size" ) ) 301 sz )
  **  (IntArray2.full ( &( "stacks" ) ) 301 3 tb )
  **  (IntArray.full ( &( "location" ) ) 602 lc )
  **  (IntArray.full ( &( "previous" ) ) 301 pv )
  **  (IntArray.full ( &( "following" ) ) 301 nx )
  **  (IntArray.full ( &( "available" ) ) 301 av )
  **  (IntArray2.full ( &( "operations" ) ) 3000000 3 log )))
  (fun '((_ as stack), (_ as color)) (_ : unit) =>
  (EX (sz1: (@list Z))  (tb1: (@list (@list Z)))  (lc1: (@list Z))  (pv1: (@list Z))  (nx1: (@list Z))  (h1: Z) ,
  “ (((@Zlength Z) (sz)) = 301) ”
  &&  “ (((@Zlength Z) (lc)) = 602) ”
  &&  “ (((@Zlength Z) (pv)) = 301) ”
  &&  “ (((@Zlength Z) (nx)) = 301) ”
  &&  “ (((@Zlength Z) (av)) = 301) ”
  &&  “ (MeowRows tb 301 3 ) ”
  &&  “ (MeowRows log 3000000 3 ) ”
  &&  “ (((@Zlength Z) (sz1)) = 301) ”
  &&  “ (((@Zlength Z) (lc1)) = 602) ”
  &&  “ (((@Zlength Z) (pv1)) = 301) ”
  &&  “ (((@Zlength Z) (nx1)) = 301) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (stack) ((MeowWanted (stack) (sp) (sz1))) (av)))) = 301) ”
  &&  “ (MeowRows tb1 301 3 ) ”
  &&  “ (MeowRows ((@replace_Znth (@list Z)) (cnt) (((@cons Z) (1) (((@cons Z) (stack) (((@cons Z) (0) ((@nil Z)))))))) (log)) 3000000 3 ) ”
  &&  “ (MeowPushUpdate stack color sz tb lc sz1 tb1 lc1 ) ”
  &&  “ (MeowAvailable 300 pv1 nx1 ((@replace_Znth Z) (stack) ((MeowWanted (stack) (sp) (sz1))) (av)) h1 ) ”
  &&  ((( &( "spare" ) )) # Int  |-> sp)
  **  ((( &( "first" ) )) # Int  |-> h1)
  **  ((( &( "operation_count" ) )) # Int  |-> (cnt + 1 ))
  **  (IntArray.full ( &( "size" ) ) 301 sz1 )
  **  (IntArray2.full ( &( "stacks" ) ) 301 3 tb1 )
  **  (IntArray.full ( &( "location" ) ) 602 lc1 )
  **  (IntArray.full ( &( "previous" ) ) 301 pv1 )
  **  (IntArray.full ( &( "following" ) ) 301 nx1 )
  **  (IntArray.full ( &( "available" ) ) 301 ((@replace_Znth Z) (stack) ((MeowWanted (stack) (sp) (sz1))) (av)) )
  **  (IntArray2.full ( &( "operations" ) ) 3000000 3 ((@replace_Znth (@list Z)) (cnt) (((@cons Z) (1) (((@cons Z) (stack) (((@cons Z) (0) ((@nil Z)))))))) (log)) )))
  F.
End WithCEnv.
End record_push.
Module refresh.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], void)%ctype :=
  fun F =>
ALL (sp: Z),
ALL (h: Z),
ALL (sz: (@list Z)),
ALL (pv: (@list Z)),
ALL (nx: (@list Z)),
ALL (av: (@list Z)),
HoareFun ([i32], void)%ctype
  (fun stack =>
  (“ (((@Zlength Z) (sz)) = 301) ”
  &&  “ (((@Zlength Z) (pv)) = 301) ”
  &&  “ (((@Zlength Z) (nx)) = 301) ”
  &&  “ (((@Zlength Z) (av)) = 301) ”
  &&  “ (1 <= stack) ”
  &&  “ (stack <= 300) ”
  &&  “ (1 <= sp) ”
  &&  “ (sp <= 300) ”
  &&  “ (0 <= ((@Znth Z) (stack) (sz) (0))) ”
  &&  “ (((@Znth Z) (stack) (sz) (0)) <= 3) ”
  &&  “ (MeowAvailable 300 pv nx av h ) ”
  &&  ((( &( "spare" ) )) # Int  |-> sp)
  **  ((( &( "first" ) )) # Int  |-> h)
  **  (IntArray.full ( &( "size" ) ) 301 sz )
  **  (IntArray.full ( &( "previous" ) ) 301 pv )
  **  (IntArray.full ( &( "following" ) ) 301 nx )
  **  (IntArray.full ( &( "available" ) ) 301 av )))
  (fun stack (_ : unit) =>
  (EX (pv1: (@list Z))  (nx1: (@list Z))  (h1: Z) ,
  “ (((@Zlength Z) (sz)) = 301) ”
  &&  “ (((@Zlength Z) (pv)) = 301) ”
  &&  “ (((@Zlength Z) (nx)) = 301) ”
  &&  “ (((@Zlength Z) (av)) = 301) ”
  &&  “ (((@Zlength Z) (pv1)) = 301) ”
  &&  “ (((@Zlength Z) (nx1)) = 301) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (stack) ((MeowWanted (stack) (sp) (sz))) (av)))) = 301) ”
  &&  “ (MeowAvailable 300 pv1 nx1 ((@replace_Znth Z) (stack) ((MeowWanted (stack) (sp) (sz))) (av)) h1 ) ”
  &&  ((( &( "spare" ) )) # Int  |-> sp)
  **  ((( &( "first" ) )) # Int  |-> h1)
  **  (IntArray.full ( &( "size" ) ) 301 sz )
  **  (IntArray.full ( &( "previous" ) ) 301 pv1 )
  **  (IntArray.full ( &( "following" ) ) 301 nx1 )
  **  (IntArray.full ( &( "available" ) ) 301 ((@replace_Znth Z) (stack) ((MeowWanted (stack) (sp) (sz))) (av)) )))
  F.
End WithCEnv.
End refresh.
End Specs.

Module FnPtrSpec.
Module eliminate_cards.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "eliminate_cards" ) ) Specs.eliminate_cards.default.
End WithCEnv.
End eliminate_cards.
Module remove_bottom.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "remove_bottom" ) ) Specs.remove_bottom.default.
End WithCEnv.
End remove_bottom.
Module record_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "record_push" ) ) Specs.record_push.default.
End WithCEnv.
End record_push.
Module refresh.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "refresh" ) ) Specs.refresh.default.
End WithCEnv.
End refresh.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
