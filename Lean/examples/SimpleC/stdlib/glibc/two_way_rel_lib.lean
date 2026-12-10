import SimpleC.SL.LeanPrinterPrelude
import MonadLib.MonadErr.monadesafe_lib

universe u v
namespace SimpleC.stdlib.glibc.two_way_rel_lib
open AUXLib MonadLib
open scoped MonadLib.MonadNotation CoqZ

def maketuple {A : Type u} {B : Type v} (a : A) (b : B) : (A × B) := (a, b)

def applyf {A : Type u} {B : Type v} (f : A -> B) (a : A) := f a

noncomputable def uchar_ptr_option_repr (base ptr : Int) (stride : Int) : Option Int :=
  if ptr = 0 then none
  else some (Z.div (ptr - base) stride)

noncomputable def memcmp_eq (bytes : List Int) (off1 off2 n : Int) : Prop :=
  sublist off1 (off1 + n) bytes = sublist off2 (off2 + n) bytes

noncomputable def memcmp_result (bytes : List Int) (off1 off2 n ret : Int) : Prop :=
  ret = 0 ↔ memcmp_eq bytes off1 off2 n

noncomputable def maxsuf_state : Type := (((Int × Int) × Int) × Int)

noncomputable def maxsuf_ret : Type := (Int × Int)

noncomputable def maxsuf_cal_body (cmp_fn: Int -> Int -> Ordering) (patn: List Int) (s: maxsuf_state): program Unit (CntOrBrk maxsuf_state maxsuf_ret) :=
        let (((i, j), k), p) := s;
        choice 
        (assume!! (j + k = Zlength patn);; «break» (i, p))
        (assume!! (j + k < Zlength patn);; assume!! ((0 <= i + k ∧ i + k < Zlength patn));;
        match cmp_fn (Znth (j + k) patn 0) (Znth (i + k) patn 0) with
        | .lt =>
                let new_j := j + k;
                let new_k := 1;
                let new_p := new_j - i;
                «continue» (((i, new_j), new_k), new_p)
        | .eq =>
                choice
                (assume!! (k = p);; «continue» (((i, j + p), 1), p))
                (assume!! (k ≠ p);;«continue» (((i, j), k + 1), p))
        | .gt =>
                let new_i := j;
                let new_j := j + 1;
                let new_k := 1;
                let new_p := 1;
                «continue» (((new_i, new_j), new_k), new_p)
        )

noncomputable def maxsuf_cal (cmp_fn: Int -> Int -> Ordering) (patn: List Int) (init: maxsuf_state): program Unit maxsuf_ret :=
  repeat_break (maxsuf_cal_body cmp_fn patn) init

noncomputable def maxsuf_fwd (patn: List Int) : program Unit maxsuf_ret :=
  maxsuf_cal compare patn (((-1, 0), 1), 1)

noncomputable def maxsuf_rev (patn: List Int) : program Unit maxsuf_ret :=
  maxsuf_cal (fun a b => compare b a) patn (((-1, 0), 1), 1)

noncomputable def maxsuf_fwd_from_state (patn: List Int) (i j k p: Int) : program Unit maxsuf_ret :=
        maxsuf_cal compare patn (((i, j), k), p)

noncomputable def maxsuf_rev_from_state (patn: List Int) (i j k p: Int) : program Unit maxsuf_ret :=
        maxsuf_cal (fun a b => compare b a) patn (((i, j), k), p)

noncomputable def maxsuf_choose_with_ms (ms msr p pr: Int) : program Unit maxsuf_ret :=
        choice (assume!! (msr < ms);; MonadErr.ret (ms + 1, p))
                (assume!! (ms <= msr);; MonadErr.ret (msr + 1, pr))

noncomputable def maxsuf_rev_from (needle: List Int) (ms p: Int): program Unit maxsuf_ret :=
  (msr, pr) <- maxsuf_rev needle;;
  maxsuf_choose_with_ms ms msr p pr

noncomputable def critical_factorization_prog (needle: List Int) : program Unit maxsuf_ret :=
  (ms, p) <- maxsuf_fwd needle;;
  (msr, pr) <- maxsuf_rev needle;;
  maxsuf_choose_with_ms ms msr p pr

noncomputable def first_loop_bind (patn : List Int) (i j k p: Int): program Unit maxsuf_ret:= 
        (ms, p) <- (maxsuf_fwd_from_state patn i j k p);;
        maxsuf_rev_from patn ms p

noncomputable def second_loop_bind (patn : List Int) (i j k p ms p1: Int): program Unit maxsuf_ret:= 
        (msr, pr) <- (maxsuf_rev_from_state patn i j k p);;
        maxsuf_choose_with_ms ms msr p1 pr

noncomputable def repetitive_split (patn : List Int) (l p : Int) : Prop :=
  sublist 0 l patn = sublist p (l + p) patn

noncomputable def match_cond (text patn : List Int) (pos j : Int) : Prop :=
  Znth j patn 0 = Znth (pos + j) text 0

noncomputable def match_right_f (text patn : List Int) (pos j : Int)
  : program Unit (CntOrBrk Int Int) :=
  choice
    (assume!! (j < Zlength patn ∧ match_cond text patn pos j);;
     «continue» (j + 1))
    (assume!! (j >= Zlength patn ∨ ¬ match_cond text patn pos j);;
     «break» j)

noncomputable def match_right (text patn : List Int) (pos start : Int) : program Unit Int :=
  repeat_break (match_right_f text patn pos) start

noncomputable def match_left_f (text patn : List Int) (pos s j : Int)
  : program Unit (CntOrBrk Int Int) :=
  choice
    (assume!! (j >= s ∧ match_cond text patn pos j);;
     «continue» (j - 1))
    (assume!! (j < s ∨ ¬ match_cond text patn pos j);;
     «break» j)

noncomputable def match_left (text patn : List Int) (pos s start : Int) : program Unit Int :=
  repeat_break (match_left_f text patn pos s) start

noncomputable def match_loop_body (text patn : List Int) (l p pos : Int)
  : program Unit (CntOrBrk Int (Option Int)) :=
  choice
    (assume!! (pos + Zlength patn <= Zlength text);;
     j <- match_right text patn pos l;;
     choice
       (assume!! (j = Zlength patn);;
        j' <- match_left text patn pos 0 (l - 1);;
        choice
          (assume!! (j' < 0);; «break» (some pos))
          (assume!! (j' >= 0);; «continue» (pos + p)))
       (assume!! (j < Zlength patn);; «continue» (pos + j - l + 1)))
    (assume!! (pos + Zlength patn > Zlength text);; «break» none)

noncomputable def match_periodic_state : Type := (Int × Int)

noncomputable def match_periodic_after_left (text patn : List Int) (l p pos memory j : Int)
  : program Unit (CntOrBrk match_periodic_state (Option Int)) :=
  choice
    (assume!! (j < memory);; «break» (some pos))
    (assume!! (j >= memory);; «continue» (pos + p, Zlength patn - p))

noncomputable def match_periodic_from_left (text patn : List Int) (l p pos memory start : Int)
  : program Unit (CntOrBrk match_periodic_state (Option Int)) :=
  j <- match_left text patn pos memory start;;
  match_periodic_after_left text patn l p pos memory j

noncomputable def match_periodic_after_right (text patn : List Int) (l p pos memory j : Int)
  : program Unit (CntOrBrk match_periodic_state (Option Int)) :=
  choice
    (assume!! (j = Zlength patn);;
     match_periodic_from_left text patn l p pos memory (l - 1))
    (assume!! (j < Zlength patn);;
     «continue» (pos + j - l + 1, 0))

noncomputable def match_periodic_from_right (text patn : List Int) (l p pos memory start : Int)
  : program Unit (CntOrBrk match_periodic_state (Option Int)) :=
  j <- match_right text patn pos start;;
  match_periodic_after_right text patn l p pos memory j

noncomputable def match_periodic_loop_body (text patn : List Int) (l p : Int)
    (s : match_periodic_state)
  : program Unit (CntOrBrk match_periodic_state (Option Int)) :=
  let (pos, memory) := s;
  choice
    (assume!! (pos + Zlength patn <= Zlength text);;
     match_periodic_from_right text patn l p pos memory (max l memory))
    (assume!! (pos + Zlength patn > Zlength text);; «break» none)

noncomputable def no_match_at (text patn : List Int) (pos : Int) : Prop :=
  sublist pos (pos + Zlength patn) text ≠ patn

noncomputable def valid_skip (text patn : List Int) (pos n : Int) : Prop :=
  0 < n ∧
  pos + n <= Zlength text ∧
  forall k, (pos <= k ∧ k < pos + n) -> no_match_at text patn k

noncomputable def pattern_period (patn : List Int) (p : Int) : Prop :=
  0 < p ∧
  forall i, 0 <= i -> i + p < Zlength patn ->
    Znth i patn 0 = Znth (i + p) patn 0

noncomputable def periodic_memory_match
    (text patn : List Int) (pos p memory : Int) : Prop :=
  pattern_period patn p ∧
  (memory = 0 ∨ memory = Zlength patn - p) ∧
  sublist 0 memory patn = sublist pos (pos + memory) text

noncomputable def critical_factorization_spec
    (patn : List Int) (res : Int × Int) : Prop :=
  let (l, p) := res;
  repetitive_split patn l p ->
    pattern_period patn p ∧ (0 <= l ∧ l < p)

noncomputable def matched_range
    (text patn : List Int) (pos lo hi : Int) : Prop :=
  forall k, (lo <= k ∧ k < hi) -> match_cond text patn pos k

noncomputable def last_occ_before (patn : List Int) (upto c idx : Int) : Prop :=
  (0 <= idx ∧ idx < upto) ∧
  Znth idx patn 0 = c ∧
  forall k, idx < k ∧ k < upto -> Znth k patn 0 ≠ c

noncomputable def shift_table_build_prefix (patn : List Int) (upto : Int)
    (table : List Int) : Prop :=
  (0 <= upto ∧ upto <= Zlength patn) ∧
  Zlength table = 256 ∧
  forall c, (0 <= c ∧ c < 256) ->
    (exists idx,
        last_occ_before patn upto c idx ∧
        Znth c table 0 = Zlength patn - idx - 1) ∨
    ((forall idx, (0 <= idx ∧ idx < upto) -> Znth idx patn 0 ≠ c) ∧
        Znth c table 0 = Zlength patn)

noncomputable def shift_table_sound (text patn table : List Int) : Prop :=
  shift_table_build_prefix patn (Zlength patn) table ∧
  forall pos shift,
    0 <= pos ∧
    pos + Zlength patn <= Zlength text ->
    shift = Znth (Znth (pos + Zlength patn - 1) text 0) table 0 ->
    (shift = 0 ∧ match_cond text patn pos (Zlength patn - 1)) ∨
    valid_skip text patn pos shift

noncomputable def no_occur (text patn : List Int) (pos: Int) :=
  forall j, (0 <= j ∧ j < pos) -> 
    sublist j (j + Zlength patn) text ≠ patn

noncomputable def first_occur (text patn : List Int) (pos: Int) :=
  no_occur text patn pos ∧ sublist pos (pos + Zlength patn) text = patn

noncomputable def match_post (text patn : List Int) (res : Option Int): Prop :=
  match res with
  | some pos => first_occur text patn pos
  | none => no_occur text patn (Zlength text)
  

noncomputable def generic_match_loop_body (text patn : List Int) (l p pos : Int)
  : program Unit (CntOrBrk Int (Option Int)) :=
  choice
    (assume!! (pos + Zlength patn <= Zlength text);;
     n <- any Int;;
     assume!! (valid_skip text patn pos n);;
     «continue» (pos + n))
    (match_loop_body text patn l p pos)

noncomputable def generic_match_from (text patn : List Int) (l p pos : Int)
  : program Unit (Option Int) :=
  repeat_break (generic_match_loop_body text patn l p) pos

noncomputable def generic_match_after_left (text patn : List Int) (l p pos j : Int)
  : program Unit (Option Int) :=
  choice
    (assume!! (j < 0);; MonadErr.ret (some pos))
    (assume!! (j >= 0);; generic_match_from text patn l p (pos + p))

noncomputable def generic_match_from_left
    (text patn : List Int) (l p pos s start : Int)
  : program Unit (Option Int) :=
  j <- match_left text patn pos s start;;
  generic_match_after_left text patn l p pos j

noncomputable def generic_match_after_right (text patn : List Int) (l p pos j : Int)
  : program Unit (Option Int) :=
  choice
    (assume!! (j = Zlength patn);;
     generic_match_from_left text patn l p pos 0 (l - 1))
    (assume!! (j < Zlength patn);;
     generic_match_from text patn l p (pos + j - l + 1))

noncomputable def generic_match_from_right
    (text patn : List Int) (l p pos start : Int)
  : program Unit (Option Int) :=
  j <- match_right text patn pos start;;
  generic_match_after_right text patn l p pos j

noncomputable def generic_match_periodic_loop_body (text patn : List Int) (l p : Int)
    (s : match_periodic_state)
  : program Unit (CntOrBrk match_periodic_state (Option Int)) :=
  let (pos, memory) := s;
  choice
    (assume!! (pos + Zlength patn <= Zlength text);;
     n <- any Int;;
     assume!! (valid_skip text patn pos n);;
     «continue» (pos + n, 0))
    (match_periodic_loop_body text patn l p (pos, memory))

noncomputable def generic_match_periodic_from
    (text patn : List Int) (l p pos memory : Int)
  : program Unit (Option Int) :=
  repeat_break (generic_match_periodic_loop_body text patn l p)
    (pos, memory)

noncomputable def generic_match_periodic_from_left
    (text patn : List Int) (l p pos memory start : Int)
  : program Unit (Option Int) :=
  r <- match_periodic_from_left text patn l p pos memory start;;
  match r with
  | .by_continue (pos', memory') =>
      generic_match_periodic_from text patn l p pos' memory'
  | .by_break res => MonadErr.ret res
  

noncomputable def generic_match_periodic_from_right
    (text patn : List Int) (l p pos memory start : Int)
  : program Unit (Option Int) :=
  r <- match_periodic_from_right text patn l p pos memory start;;
  match r with
  | .by_continue (pos', memory') =>
      generic_match_periodic_from text patn l p pos' memory'
  | .by_break res => MonadErr.ret res
  

noncomputable def generic_match_phase (text patn : List Int) (l p : Int)
  : program Unit (Option Int) :=
  choice
    (assume!! (repetitive_split patn l p);;
     generic_match_periodic_from text patn l p 0 0)
    (assume!! (¬ repetitive_split patn l p);;
     generic_match_from text patn l (max l (Zlength patn - l) + 1) 0)

noncomputable def two_way_generic_after_factorization
    (text patn : List Int) : (Int × Int) -> program Unit (Option Int) :=
  fun res =>
    let (l, p) := res;
    generic_match_phase text patn l p

noncomputable def two_way_generic_prog (text patn : List Int)
  : program Unit (Option Int) :=
  (l, p) <- critical_factorization_prog patn;;
  generic_match_phase text patn l p

end SimpleC.stdlib.glibc.two_way_rel_lib
