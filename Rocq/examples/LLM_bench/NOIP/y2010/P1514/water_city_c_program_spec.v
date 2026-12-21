From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1514 Require Export water_city_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1514.water_city_lib.
Module Export ProgramPredicates := water_city_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module water_to_city.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (h: (@list Z)),
ALL (s0: (@list Z)),
ALL (q0: (@list Z)),
ALL (l0: (@list Z)),
ALL (r0: (@list Z)),
ALL (b0: (@list Z)),
ALL (p0: (@list Z)),
ALL (mask0: (@list Z)),
HoareFun ([ * i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as max_height), ((_ as seen), ((_ as queue), ((_ as left), ((_ as right), ((_ as bucket_head), ((_ as previous), (_ as selected))))))))))) =>
  (“ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
  **  (IntArray.full selected cols mask0 )))
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as max_height), ((_ as seen), ((_ as queue), ((_ as left), ((_ as right), ((_ as bucket_head), ((_ as previous), (_ as selected))))))))))) retval =>
(orp
  (EX (s: (@list Z))  (q: (@list Z))  (l: (@list Z))  (r: (@list Z))  (b: (@list Z))  (p: (@list Z))  (mask: (@list Z)) ,
  “ (WaterCitySpec h rows cols retval ) ”
  &&  “ ((-cols) <= retval) ”
  &&  “ (retval < 0) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full selected cols mask ))
  (EX (s_2: (@list Z))  (q_2: (@list Z))  (l_2: (@list Z))  (r_2: (@list Z))  (b_2: (@list Z))  (p_2: (@list Z))  (mask_2: (@list Z)) ,
  “ (WaterCitySpec h rows cols retval ) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
  **  (IntArray.full left (rows * cols ) l_2 )
  **  (IntArray.full right (rows * cols ) r_2 )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous (rows * cols ) p_2 )
  **  (IntArray.full selected cols mask_2 ))))
  F.
End WithCEnv.
End water_to_city.
Module city_exhaustive.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (h: (@list Z)),
ALL (mask0: (@list Z)),
ALL (s0: (@list Z)),
ALL (q0: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as selected), ((_ as seen), (_ as queue)))))) =>
  (“ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask0 )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )))
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as selected), ((_ as seen), (_ as queue)))))) retval =>
  (EX (mask: (@list Z))  (s: (@list Z))  (q: (@list Z)) ,
  “ (1 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (CityMinimum h rows cols retval ) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )))
  F.
End WithCEnv.
End city_exhaustive.
Module city_next_selection.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (old: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as selected), (_ as cols)) =>
  (“ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (old) (0)) = 0) \/ (((@Znth Z) (i) (old) (0)) = 1))) ”
  &&  (IntArray.full selected cols old )))
  (fun '((_ as selected), (_ as cols)) retval =>
(orp
  (EX (mask: (@list Z)) ,
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (retval = 1) ”
  &&  “ ((CityMaskRank (mask)) = ((CityMaskRank (old)) + 1 )) ”
  &&  (IntArray.full selected cols mask ))
  (EX (mask_2: (@list Z)) ,
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
  &&  “ (retval = 0) ”
  &&  “ ((CityMaskRank (old)) = ((CityMaskLimit (cols)) - 1 )) ”
  &&  “ ((CityMaskRank (mask_2)) = 0) ”
  &&  (IntArray.full selected cols mask_2 ))))
  F.
End WithCEnv.
End city_next_selection.
Module city_count_selected.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (mask: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as selected), (_ as cols)) =>
  (“ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  (IntArray.full selected cols mask )))
  (fun '((_ as selected), (_ as cols)) retval =>
  (“ (retval = (sum (mask))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  (IntArray.full selected cols mask )))
  F.
End WithCEnv.
End city_count_selected.
Module city_interval_cover.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (r: (@list Z)),
ALL (old: (@list Z)),
HoareFun ([ * i32;  * i32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as left), ((_ as right), ((_ as cells), ((_ as cols), (_ as selected))))) =>
  (“ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols old )))
  (fun '((_ as left), ((_ as right), ((_ as cells), ((_ as cols), (_ as selected))))) retval =>
  (EX (mask: (@list Z)) ,
  “ (1 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (CityIntervalSolution l r mask cols retval ) ”
  &&  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )))
  F.
End WithCEnv.
End city_interval_cover.
Module city_bounds.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (h: (@list Z)),
ALL (l0: (@list Z)),
ALL (r0: (@list Z)),
ALL (b0: (@list Z)),
ALL (p0: (@list Z)),
HoareFun ([ * i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as max_height), ((_ as left), ((_ as right), ((_ as bucket_head), (_ as previous)))))))) =>
  (“ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )))
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as max_height), ((_ as left), ((_ as right), ((_ as bucket_head), (_ as previous)))))))) (_ : unit) =>
  (EX (l: (@list Z))  (r: (@list Z))  (b: (@list Z))  (p: (@list Z)) ,
  “ (CityBoundsTable h l r rows cols ) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )))
  F.
End WithCEnv.
End city_bounds.
Module city_cell_bounds.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (h: (@list Z)),
ALL (l0: (@list Z)),
ALL (r0: (@list Z)),
HoareFun ([ * i32; i32; i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as vertex), ((_ as left), (_ as right)))))) =>
  (“ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < (rows * cols )) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )))
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as vertex), ((_ as left), (_ as right)))))) (_ : unit) =>
  (EX (l: (@list Z))  (r: (@list Z)) ,
  “ (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l) (0)) ((@Znth Z) (vertex) (r) (0)) ) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l) (0)) = ((@Znth Z) (i) (l0) (0))) /\ (((@Znth Z) (i) (r) (0)) = ((@Znth Z) (i) (r0) (0))))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )))
  F.
End WithCEnv.
End city_cell_bounds.
Module city_make_buckets.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (h: (@list Z)),
ALL (b0: (@list Z)),
ALL (p0: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as height), ((_ as cells), ((_ as max_height), ((_ as bucket_head), (_ as previous))))) =>
  (“ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous cells p0 )))
  (fun '((_ as height), ((_ as cells), ((_ as max_height), ((_ as bucket_head), (_ as previous))))) (_ : unit) =>
  (EX (b: (@list Z))  (p: (@list Z)) ,
  “ (CityBuckets h b p cells max_height cells ) ”
  &&  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p )))
  F.
End WithCEnv.
End city_make_buckets.
Module city_flood.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (h: (@list Z)),
ALL (mask: (@list Z)),
ALL (s0: (@list Z)),
ALL (q0: (@list Z)),
HoareFun ([ * i32; i32; i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as selected), ((_ as seen), (_ as queue)))))) =>
  (“ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )))
  (fun '((_ as height), ((_ as rows), ((_ as cols), ((_ as selected), ((_ as seen), (_ as queue)))))) retval =>
  (EX (s: (@list Z))  (q: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (CityFloodResult h mask s rows cols cols retval ) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )))
  F.
End WithCEnv.
End city_flood.
Module city_neighbor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32], i32)%ctype
  (fun '((_ as vertex), ((_ as direction), ((_ as rows), (_ as cols)))) =>
  (“ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < (rows * cols )) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction < 4) ”
  &&  emp))
  (fun '((_ as vertex), ((_ as direction), ((_ as rows), (_ as cols)))) retval =>
  (“ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  emp))
  F.
End WithCEnv.
End city_neighbor.
Module city_fill_selection.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (old: (@list Z)),
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as selected), ((_ as cols), (_ as value))) =>
  (“ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 1) ”
  &&  (IntArray.full selected cols old )))
  (fun '((_ as selected), ((_ as cols), (_ as value))) (_ : unit) =>
  (EX (mask: (@list Z)) ,
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = value)) ”
  &&  (IntArray.full selected cols mask )))
  F.
End WithCEnv.
End city_fill_selection.
End Specs.

Module FnPtrSpec.
Module water_to_city.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "water_to_city" ) ) Specs.water_to_city.default.
End WithCEnv.
End water_to_city.
Module city_exhaustive.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_exhaustive" ) ) Specs.city_exhaustive.default.
End WithCEnv.
End city_exhaustive.
Module city_next_selection.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_next_selection" ) ) Specs.city_next_selection.default.
End WithCEnv.
End city_next_selection.
Module city_count_selected.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_count_selected" ) ) Specs.city_count_selected.default.
End WithCEnv.
End city_count_selected.
Module city_interval_cover.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_interval_cover" ) ) Specs.city_interval_cover.default.
End WithCEnv.
End city_interval_cover.
Module city_bounds.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_bounds" ) ) Specs.city_bounds.default.
End WithCEnv.
End city_bounds.
Module city_cell_bounds.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_cell_bounds" ) ) Specs.city_cell_bounds.default.
End WithCEnv.
End city_cell_bounds.
Module city_make_buckets.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_make_buckets" ) ) Specs.city_make_buckets.default.
End WithCEnv.
End city_make_buckets.
Module city_flood.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_flood" ) ) Specs.city_flood.default.
End WithCEnv.
End city_flood.
Module city_neighbor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_neighbor" ) ) Specs.city_neighbor.default.
End WithCEnv.
End city_neighbor.
Module city_fill_selection.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "city_fill_selection" ) ) Specs.city_fill_selection.default.
End WithCEnv.
End city_fill_selection.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
