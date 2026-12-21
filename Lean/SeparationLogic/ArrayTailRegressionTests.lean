import SimpleC.SL.SeparationLogic

open SimpleC.SL.SeparationLogic

-- A one-element interval is missing its final in-bounds index, zero.
-- This contract would not typecheck with the former out-of-bounds index `hi`.
example (p : Int) : naive_C_Rules.derivable1
    (naive_C_Rules.UIntArray.undef_missing_i p 0 0 1)
    (naive_C_Rules.UIntArray.undef_seg p 0 0) := by
  simpa using naive_C_Rules.UIntArray.undef_missing_i_to_undef_seg_tail p 0 1 (by decide)

example (p lo hi : Int) (h : lo < hi) : naive_C_Rules64.derivable1
    (naive_C_Rules64.IntArray.undef_missing_i p (hi - 1) lo hi)
    (naive_C_Rules64.IntArray.undef_seg p lo (hi - 1)) :=
  naive_C_Rules64.IntArray.undef_missing_i_to_undef_seg_tail p lo hi h

example (p lo hi a : Int) (l : List Int) : naive_C_Rules.derivable1
    (naive_C_Rules.IntArray.missing_i p (hi - 1) lo hi (l ++ [a]))
    (naive_C_Rules.IntArray.seg p lo (hi - 1) l) :=
  naive_C_Rules.IntArray.missing_i_to_seg_tail p lo hi a l

example (p lo hi : Int) (a : Option Int) (l : List (Option Int)) :
    naive_C_Rules.derivable1
      (naive_C_Rules.IntArray.mixed_missing_i p (hi - 1) lo hi (l ++ [a]))
      (naive_C_Rules.IntArray.mixed_seg p lo (hi - 1) l) :=
  naive_C_Rules.IntArray.mixed_missing_i_to_mixed_seg_tail p lo hi a l

example (p lo hi : Int) (h : lo < hi) : naive_C_Rules.derivable1
    (naive_C_Rules.IntArray.missing_i_shape p (hi - 1) lo hi)
    (naive_C_Rules.IntArray.seg_shape p lo (hi - 1)) :=
  naive_C_Rules.IntArray.missing_i_shape_to_seg_shape_tail p lo hi h

-- The shape predicate already owns initialized cells, so it may reveal their
-- values. No analogous rule is valid for an uninitialized array.
example (p n : Int) : naive_C_Rules.derivable1
    (naive_C_Rules.PtrArray.full_shape p n)
    (naive_C_Rules.exp (List Int) fun l =>
      naive_C_Rules.andp (naive_C_Rules.coq_prop (AUXLib.Zlength l = n))
        (naive_C_Rules.PtrArray.full p n l)) :=
  naive_C_Rules.PtrArray.full_shape_to_full p n
