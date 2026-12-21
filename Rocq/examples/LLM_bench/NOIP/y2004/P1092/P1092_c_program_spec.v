From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1092 Require Export P1092_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1092.P1092_lib.
Module Export ProgramPredicates := P1092_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solve_alphametic.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * (CT_array (i32) (Some 26));  * i32], i32)%ctype :=
  fun F =>
ALL (board: (@list (@list Z))),
HoareFun ([i32;  * (CT_array (i32) (Some 26));  * i32], i32)%ctype
  (fun '((_ as n), ((_ as letters), (_ as digits))) =>
  (EX (unique: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ (AlphameticSolution n board unique ) ”
  &&  “ forall (other : (@list Z)), ((AlphameticSolution n board other ) -> (other = unique)) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.undef_full digits n )))
  (fun '((_ as n), ((_ as letters), (_ as digits))) retval =>
  (EX (final: (@list Z)) ,
  “ (AlphameticAnswer n board retval final ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )))
  F.
End WithCEnv.
End solve_alphametic.
Module assign_addend.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * (CT_array (i32) (Some 26)); i32; i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (board: (@list (@list Z))),
ALL (partial: (@list Z)),
ALL (flags: (@list Z)),
HoareFun ([i32;  * (CT_array (i32) (Some 26)); i32; i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as row), ((_ as digits), (_ as used))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ (0 <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= 2) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column row carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )))
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as row), ((_ as digits), (_ as used))))))) retval =>
(orp
  (EX (final: (@list Z))  (final_flags: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board partial final ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags ))
  (“ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags ))))
  F.
End WithCEnv.
End assign_addend.
Module solve_column.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition implementation : naive_C_Rules.Spec ([i32;  * (CT_array (i32) (Some 26)); i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (board: (@list (@list Z))),
ALL (partial: (@list Z)),
ALL (flags: (@list Z)),
HoareFun ([i32;  * (CT_array (i32) (Some 26)); i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as digits), (_ as used)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column 0 carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )))
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as digits), (_ as used)))))) retval =>
(orp
  (EX (final: (@list Z))  (final_flags: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board partial final ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags ))
  (“ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags ))))
  F.
Definition column_contract : naive_C_Rules.Spec ([i32;  * (CT_array (i32) (Some 26)); i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (board: (@list (@list Z))),
ALL (partial: (@list Z)),
ALL (flags: (@list Z)),
HoareFun ([i32;  * (CT_array (i32) (Some 26)); i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as digits), (_ as used)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column 0 carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )))
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as digits), (_ as used)))))) retval =>
(orp
  (EX (final: (@list Z))  (final_flags: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board partial final ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags ))
  (“ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags ))))
  F.
End WithCEnv.
End solve_column.
End Specs.

Module FnPtrSpec.
Module solve_alphametic.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve_alphametic" ) ) Specs.solve_alphametic.default.
End WithCEnv.
End solve_alphametic.
Module assign_addend.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "assign_addend" ) ) Specs.assign_addend.default.
End WithCEnv.
End assign_addend.
Module solve_column.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition implementation : Assertion :=
  func_ptr_spec ( &( "solve_column" ) ) Specs.solve_column.implementation.
Definition column_contract : Assertion :=
  func_ptr_spec ( &( "solve_column" ) ) Specs.solve_column.column_contract.
End WithCEnv.
End solve_column.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition solve_column_sig : FuncSig := ([i32;  * (CT_array (i32) (Some 26)); i32; i32;  * i32;  * i32], i32)%ctype.

Definition solve_column_implementation : naive_C_Rules.Spec solve_column_sig :=
  fun F =>
ALL (board: (@list (@list Z))),
ALL (partial: (@list Z)),
ALL (flags: (@list Z)),
HoareFun ([i32;  * (CT_array (i32) (Some 26)); i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as digits), (_ as used)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column 0 carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )))
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as digits), (_ as used)))))) retval =>
(orp
  (EX (final: (@list Z))  (final_flags: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board partial final ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags ))
  (“ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags ))))
  F.

Definition solve_column_column_contract : naive_C_Rules.Spec solve_column_sig :=
  fun F =>
ALL (board: (@list (@list Z))),
ALL (partial: (@list Z)),
ALL (flags: (@list Z)),
HoareFun ([i32;  * (CT_array (i32) (Some 26)); i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as digits), (_ as used)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 26) ”
  &&  “ ((-1) <= column) ”
  &&  “ (column < n) ”
  &&  “ (0 <= carry) ”
  &&  “ (carry <= 1) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (board) ((@nil Z)))) (0)) < n))) ”
  &&  “ (AlphameticAllLetters n board ) ”
  &&  “ ((@Forall Z) (Z.le ((-1))) partial ) ”
  &&  “ ((@Forall Z) (Z.ge ((n - 1 ))) partial ) ”
  &&  “ (AlphameticUsed n partial flags ) ”
  &&  “ (AlphameticProgress n board column 0 carry partial ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags )))
  (fun '((_ as n), ((_ as letters), ((_ as column), ((_ as carry), ((_ as digits), (_ as used)))))) retval =>
(orp
  (EX (final: (@list Z))  (final_flags: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (AlphameticCandidate n board partial final ) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n final )
  **  (IntArray.full used n final_flags ))
  (“ (retval = 0) ”
  &&  “ forall (candidate : (@list Z)), ~((AlphameticCandidate n board partial candidate )) ”
  &&  (IntArray2.full letters 3 26 board )
  **  (IntArray.full digits n partial )
  **  (IntArray.full used n flags ))))
  F.

End NamedFunctionSpecs.
