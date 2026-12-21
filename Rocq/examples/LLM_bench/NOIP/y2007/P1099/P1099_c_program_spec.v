From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1099 Require Export P1099_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1099.P1099_lib.
Module Export ProgramPredicates := P1099_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module minimum_tree_core_eccentricity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * (CT_array (i32) (Some 300))], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (edges: (@list (@list Z))),
ALL (metric: (Z -> (Z -> Z))),
ALL (interior: (Z -> (Z -> (Z -> Prop)))),
HoareFun ([i32; i32;  * (CT_array (i32) (Some 300))], i32)%ctype
  (fun '((_ as node_count), ((_ as length_limit), (_ as distances))) =>
  (“ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeEdgeTable node_count edges metric interior ) ”
  &&  “ (TreeMetric node_count metric ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 edges )))
  (fun '((_ as node_count), ((_ as length_limit), (_ as distances))) retval =>
  (EX (finished: (@list (@list Z))) ,
  “ (MinimumTreeCoreEccentricity edges node_count length_limit retval ) ”
  &&  (IntArray2.full distances 300 300 finished )))
  F.
End WithCEnv.
End minimum_tree_core_eccentricity.
Module find_tree_core.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * (CT_array (i32) (Some 300))], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (finished: (@list (@list Z))),
HoareFun ([i32; i32;  * (CT_array (i32) (Some 300))], i32)%ctype
  (fun '((_ as node_count), ((_ as length_limit), (_ as distances))) =>
  (“ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 finished )))
  (fun '((_ as node_count), ((_ as length_limit), (_ as distances))) retval =>
  (“ (TreeCoreResult (TreeCell (finished)) node_count length_limit retval ) ”
  &&  (IntArray2.full distances 300 300 finished )))
  F.
End WithCEnv.
End find_tree_core.
Module compute_tree_distances.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * (CT_array (i32) (Some 300))], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (edges: (@list (@list Z))),
HoareFun ([i32;  * (CT_array (i32) (Some 300))], void)%ctype
  (fun '((_ as node_count), (_ as distances)) =>
  (EX (metric: (Z -> (Z -> Z)))  (interior: (Z -> (Z -> (Z -> Prop)))) ,
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (TreeEdgeTable node_count edges metric interior ) ”
  &&  “ (TreeMetric node_count metric ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 edges )))
  (fun '((_ as node_count), (_ as distances)) (_ : unit) =>
  (EX (finished: (@list (@list Z)))  (routes: (Z -> (Z -> (Z -> Prop)))) ,
  “ (TreeEdgeTable node_count edges (TreeCell (finished)) routes ) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 finished )))
  F.
End WithCEnv.
End compute_tree_distances.
End Specs.

Module FnPtrSpec.
Module minimum_tree_core_eccentricity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minimum_tree_core_eccentricity" ) ) Specs.minimum_tree_core_eccentricity.default.
End WithCEnv.
End minimum_tree_core_eccentricity.
Module find_tree_core.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "find_tree_core" ) ) Specs.find_tree_core.default.
End WithCEnv.
End find_tree_core.
Module compute_tree_distances.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "compute_tree_distances" ) ) Specs.compute_tree_distances.default.
End WithCEnv.
End compute_tree_distances.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
