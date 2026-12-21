From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(* The input alphabet, expressed as ASCII code points. *)
Definition InputASCII (code : Z) : Prop :=
  code = 45 \/ 48 <= code <= 57 \/ 97 <= code <= 122.

(* A range is valid if its endpoints are increasing members of a single
   permitted ASCII class. *)
Definition RangeExpandable (left right : Z) : Prop :=
  ((left <? right) &&
    (((48 <=? left) && (right <=? 57)) ||
     ((97 <=? left) && (right <=? 122))))%bool = true.

(* Convert a strictly interior code point to its requested display style. *)
Definition RenderRangeCharacter (style code : Z) : Z :=
  if style =? 3 then 42
  else if ((style =? 2) && (97 <=? code))%bool then code - 32
  else code.

(* The increasing or decreasing enumeration of the open ASCII interval. *)
Definition RangeCode (direction left right offset : Z) : Z :=
  if direction =? 2 then right - 1 - offset else left + 1 + offset.

Definition RepeatASCII (code copies : Z) : list Z :=
  repeat code (Z.to_nat copies).

(* Concatenate one run of [repeats] copies for each of the first [count]
   interior characters, in the requested direction. *)
Definition RangeFillPrefix
    (style repeats direction left right count : Z) : list Z :=
  flat_map (fun offset =>
    RepeatASCII (RenderRangeCharacter style
      (RangeCode direction left right offset)) repeats) (Zrange 0 count).

(* Output contribution of a position, with both neighbours taken from the
   original input, including when considering a proper output prefix. *)
Definition ExpansionAt (style repeats direction : Z) (source : list Z)
    (length index : Z) : list Z :=
  let code := Znth index source 0 in
  let left := Znth (index - 1) source 0 in
  let right := Znth (index + 1) source 0 in
  if ((code =? 45) && (0 <? index) && (index + 1 <? length) &&
      (left <? right) &&
      (((48 <=? left) && (right <=? 57)) ||
       ((97 <=? left) && (right <=? 122))))%bool
  then RangeFillPrefix style repeats direction left right (right - left - 1)
  else [code].

(* Concatenate position contributions in the original input order. The
   full output uses [count = length]. *)
Definition ExpansionPrefix (style repeats direction : Z)
    (source : list Z) (length count : Z) : list Z :=
  flat_map (ExpansionAt style repeats direction source length) (Zrange 0 count).



From Stdlib Require Import Lia.
Lemma expansion_prefix_snoc__input_positions :
  forall style repeats direction source length index,
    0 <= index ->
    ExpansionPrefix style repeats direction source length (index + 1) =
    ExpansionPrefix style repeats direction source length index ++
      ExpansionAt style repeats direction source length index.
Proof.
  intros style repeats direction source length index Hindex.
  unfold ExpansionPrefix, Zrange.
  rewrite !Z.sub_0_r.
  rewrite Z2Nat.inj_add by lia.
  rewrite Zrange_aux_app, flat_map_app, Z.add_0_l, Z2Nat.id by lia.
  simpl.
  rewrite app_nil_r. reflexivity.
Qed.
Lemma range_fill_snoc__range_output :
  forall style repeats direction left right count,
    0 <= count ->
    RangeFillPrefix style repeats direction left right (count + 1) =
    RangeFillPrefix style repeats direction left right count ++
      RepeatASCII (RenderRangeCharacter style
        (RangeCode direction left right count)) repeats.
Proof.
  intros style repeats direction left right count Hcount.
  assert (Hrange : Zrange 0 (count + 1) = Zrange 0 count ++ [count]).
  {
    unfold Zrange.
    repeat rewrite Z.sub_0_r.
    rewrite Z2Nat.inj_add by lia.
    rewrite Zrange_aux_app, Z2Nat.id by lia.
    reflexivity.
  }
  unfold RangeFillPrefix.
  rewrite Hrange, flat_map_app.
  simpl. rewrite app_nil_r. reflexivity.
Qed.
