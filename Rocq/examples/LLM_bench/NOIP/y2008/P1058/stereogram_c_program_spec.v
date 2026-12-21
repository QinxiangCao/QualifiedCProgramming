From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1058 Require Export stereogram_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1058.stereogram_lib.
Module Export ProgramPredicates := stereogram_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module stereo_render.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (hs: (@list (@list Z))),
HoareFun ([i32; i32;  * i32; i32;  * i32], i32)%ctype
  (fun '((_ as m), ((_ as n), ((_ as heights), ((_ as height), (_ as canvas))))) =>
  (“ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )))
  (fun '((_ as m), ((_ as n), ((_ as heights), ((_ as height), (_ as canvas))))) retval =>
  (EX (out: (@list Z)) ,
  “ (retval = height) ”
  &&  “ (StereogramSized hs out m n retval ) ”
  &&  “ (((@Zlength Z) (out)) = ((((4 * n ) + (2 * m ) ) + 1 ) * height )) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) out )))
  F.
End WithCEnv.
End stereo_render.
Module stereo_height.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (hs: (@list (@list Z))),
HoareFun ([i32; i32;  * i32], i32)%ctype
  (fun '((_ as m), ((_ as n), (_ as heights))) =>
  (“ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  (IntArray2.full heights m n hs )))
  (fun '((_ as m), ((_ as n), (_ as heights))) retval =>
  (“ (6 <= retval) ”
  &&  “ (retval <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) retval ) ”
  &&  (IntArray2.full heights m n hs )))
  F.
End WithCEnv.
End stereo_height.
Module stereo_cube.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (old: (@list Z)),
HoareFun ([i32; i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as width), ((_ as height), ((_ as x), ((_ as y), (_ as canvas))))) =>
  (“ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= x) ”
  &&  “ ((x + 6 ) < width) ”
  &&  “ (0 <= y) ”
  &&  “ ((y + 5 ) < height) ”
  &&  “ (((@Zlength Z) (old)) = (width * height )) ”
  &&  (IntArray.full canvas (width * height ) old )))
  (fun '((_ as width), ((_ as height), ((_ as x), ((_ as y), (_ as canvas))))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (((@Zlength Z) (out)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out (width * height ) width x y 42 ) ”
  &&  (IntArray.full canvas (width * height ) out )))
  F.
End WithCEnv.
End stereo_cube.
Module cube_pixel.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as y), (_ as x)) =>
  (“ (0 <= y) ”
  &&  “ (y < 6) ”
  &&  “ (0 <= x) ”
  &&  “ (x < 7) ”
  &&  emp))
  (fun '((_ as y), (_ as x)) retval =>
  (“ (retval = (CubePixel (y) (x))) ”
  &&  emp))
  F.
End WithCEnv.
End cube_pixel.
End Specs.

Module FnPtrSpec.
Module stereo_render.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "stereo_render" ) ) Specs.stereo_render.default.
End WithCEnv.
End stereo_render.
Module stereo_height.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "stereo_height" ) ) Specs.stereo_height.default.
End WithCEnv.
End stereo_height.
Module stereo_cube.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "stereo_cube" ) ) Specs.stereo_cube.default.
End WithCEnv.
End stereo_cube.
Module cube_pixel.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cube_pixel" ) ) Specs.cube_pixel.default.
End WithCEnv.
End cube_pixel.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
