From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2022.P8865 Require Export plant_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2022.P8865.plant_lib.
Module Export ProgramPredicates := plant_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module plant_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32;  * i8;  * i32;  * i32;  * i64;  * i64], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (bytes: (@list Z)),
ALL (r0: (@list (@list Z))),
ALL (d0: (@list (@list Z))),
ALL (oldc: Z),
ALL (oldf: Z),
HoareFun ([i32; i32; i32; i32;  * i8;  * i32;  * i32;  * i64;  * i64], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as c_scale), ((_ as f_scale), ((_ as garden), ((_ as rightward), ((_ as downward), ((_ as count_c), (_ as count_f))))))))) =>
  (“ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (((@Zlength (@list Z)) (r0)) = n) ”
  &&  “ (((@Zlength (@list Z)) (d0)) = n) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= c_scale) ”
  &&  “ (c_scale <= 1) ”
  &&  “ (0 <= f_scale) ”
  &&  “ (f_scale <= 1) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r0 )
  **  (IntArray2.full downward n m d0 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)))
  (fun '((_ as n), ((_ as m), ((_ as c_scale), ((_ as f_scale), ((_ as garden), ((_ as rightward), ((_ as downward), ((_ as count_c), (_ as count_f))))))))) (_ : unit) =>
  (EX (r: (@list (@list Z)))  (d: (@list (@list Z)))  (cc: Z)  (ff: Z) ,
  “ (0 <= cc) ”
  &&  “ (cc < 998244353) ”
  &&  “ (0 <= ff) ”
  &&  “ (ff < 998244353) ”
  &&  “ (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m c_scale f_scale cc ff ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> cc)
  **  ((count_f) # Int64  |-> ff)))
  F.
End WithCEnv.
End plant_solve.
Module count_patterns.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i8;  * i32;  * i32;  * i64;  * i64], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (bytes: (@list Z)),
ALL (r0: (@list (@list Z))),
ALL (d0: (@list (@list Z))),
ALL (oldc: Z),
ALL (oldf: Z),
HoareFun ([i32; i32;  * i8;  * i32;  * i32;  * i64;  * i64], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as garden), ((_ as rightward), ((_ as downward), ((_ as count_c), (_ as count_f))))))) =>
  (“ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (((@Zlength (@list Z)) (r0)) = n) ”
  &&  “ (((@Zlength (@list Z)) (d0)) = n) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r0 )
  **  (IntArray2.full downward n m d0 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)))
  (fun '((_ as n), ((_ as m), ((_ as garden), ((_ as rightward), ((_ as downward), ((_ as count_c), (_ as count_f))))))) (_ : unit) =>
  (EX (r: (@list (@list Z)))  (d: (@list (@list Z)))  (cc: Z)  (ff: Z) ,
  “ (0 <= cc) ”
  &&  “ (cc < 998244353) ”
  &&  “ (0 <= ff) ”
  &&  “ (ff < 998244353) ”
  &&  “ (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m 1 1 cc ff ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> cc)
  **  ((count_f) # Int64  |-> ff)))
  F.
End WithCEnv.
End count_patterns.
Module plant_write.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([i32; i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as table), ((_ as row), ((_ as col), (_ as value)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < m) ”
  &&  (IntArray2.full table n m rows )))
  (fun '((_ as n), ((_ as m), ((_ as table), ((_ as row), ((_ as col), (_ as value)))))) (_ : unit) =>
  ((IntArray2.full table n m ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (value) ((Znth row rows inhabitant)))) (rows)) )))
  F.
End WithCEnv.
End plant_write.
Module plant_read.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([i32; i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as table), ((_ as row), (_ as col))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < m) ”
  &&  (IntArray2.full table n m rows )))
  (fun '((_ as n), ((_ as m), ((_ as table), ((_ as row), (_ as col))))) retval =>
  (“ (retval = (Znth col (Znth row rows inhabitant) 0)) ”
  &&  (IntArray2.full table n m rows )))
  F.
End WithCEnv.
End plant_read.
End Specs.

Module FnPtrSpec.
Module plant_solve.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "plant_solve" ) ) Specs.plant_solve.default.
End WithCEnv.
End plant_solve.
Module count_patterns.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_patterns" ) ) Specs.count_patterns.default.
End WithCEnv.
End count_patterns.
Module plant_write.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "plant_write" ) ) Specs.plant_write.default.
End WithCEnv.
End plant_write.
Module plant_read.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "plant_read" ) ) Specs.plant_read.default.
End WithCEnv.
End plant_read.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
