From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P059_1468J_road_reform_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.
Module Export ProgramPredicates := P059_1468J_road_reform_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32; i64;  * struct "anonymous P059_1468J_road_reform struct 1"], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited ((Z * Z) * Z)),
ALL (roads: (@list ((Z * Z) * Z))),
HoareFun ([i32; i32; i64;  * struct "anonymous P059_1468J_road_reform struct 1"], i64)%ctype
  (fun '((_ as n), ((_ as m), ((_ as k), (_ as input)))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (EdgeAllocationFits m ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  (EdgeArray.full input m roads )))
  (fun '((_ as n), ((_ as m), ((_ as k), (_ as input)))) retval =>
  (“ (Spec n k roads retval ) ”
  &&  (EdgeArray.full input m roads )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (len: Z),
ALL (cap: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z)) ,
  “ (0 <= len) ”
  &&  “ (len <= cap) ”
  &&  “ (((@Zlength Z) (values)) = len) ”
  &&  (IntArray.full ptr len values )
  **  (IntArray.undef_seg ptr len cap )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
Definition free_edge : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (cap: Z),
ALL (roads: (@list ((Z * Z) * Z))),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (0 <= cap) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (roads)) = cap) ”
  &&  (EdgeArray.full ptr cap roads )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "anonymous P059_1468J_road_reform struct 1"; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (roads: (@list ((Z * Z) * Z))),
HoareFun ([ * struct "anonymous P059_1468J_road_reform struct 1"; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (EdgeAllocationSize size 1 ) ”
  &&  (EdgeArray.full base nmemb roads )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list ((Z * Z) * Z)))  (sorted_raw: (@list Z))  (order: (@list Z)) ,
  “ (RoadSortResult roads sorted sorted_raw order ) ”
  &&  (EdgeArray.full base nmemb sorted )))
  F.
End WithCEnv.
End qsort.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
Definition malloc_edge : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (EdgeAllocationSize size cap ) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (EdgeArray.undef_full retval cap )))
  F.
End WithCEnv.
End malloc.
Module find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (roads: (@list ((Z * Z) * Z))),
ALL (chosen: (@list Z)),
ALL (parents: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as p), (_ as x)) =>
  (“ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (((@Zlength Z) (parents)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i parents 0)) /\ ((Znth i parents 0) < n))) ”
  &&  “ (DSUState n roads chosen parents ) ”
  &&  (IntArray.full p n parents )))
  (fun '((_ as p), (_ as x)) retval =>
  (EX (parents_after: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (((@Zlength Z) (parents_after)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i parents_after 0)) /\ ((Znth i parents_after 0) < n))) ”
  &&  “ (DSURootsPreserved parents parents_after ) ”
  &&  “ (DSUFindResult n roads chosen parents parents_after x retval ) ”
  &&  (IntArray.full p n parents_after )))
  F.
End WithCEnv.
End find.
Module cmp_edge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (left: ((Z * Z) * Z)),
ALL (right: ((Z * Z) * Z)),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  ((EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (RoadCompareResult left right retval ) ”
  &&  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )))
  F.
End WithCEnv.
End cmp_edge.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
Definition free_edge : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_edge.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End WithCEnv.
End qsort.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
Definition malloc_edge : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_edge.
End WithCEnv.
End malloc.
Module find.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "find" ) ) Specs.find.default.
End WithCEnv.
End find.
Module cmp_edge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_edge" ) ) Specs.cmp_edge.default.
End WithCEnv.
End cmp_edge.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutAnonymous_P059_1468J_road_reform_S1 : @RecordLayoutAnonymous_P059_1468J_road_reform_S1 CEnv P059_1468J_road_reform_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
