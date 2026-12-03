import MonadLib.Examples.kmp
import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.kmp_rel_lib

open AUXLib
open MonadLib
open MonadLib.Examples.kmp
open scoped MonadNotation

def applyf {A B : Type} (f : A -> B) (a : A) : B := f a

def option_int_repr : Option Int -> Int
  | some n => n
  | none => -1

def constr_loop_from {A : Type} (default : A) (str : List A) (i : Int)
    (vnext : List Int) (j : Int) : program Unit (List Int) :=
  (vnext', _) <- range_iter i (Zlength str) (constr_body default str) (vnext, j) ;;
  MonadErr.ret vnext'

def constr_loop_from_after {A : Type} (default : A) (str : List A) (i : Int)
    (vnext : List Int) : Int -> program Unit (List Int) :=
  fun j => constr_loop_from default str (i + 1) (vnext ++ [j]) j

def match_loop_from {A : Type} (default : A) (patn text : List A)
    (vnext : List Int) (i j : Int) : program Unit (Option Int) :=
  res <- range_iter_break i (Zlength text) (match_body default patn text vnext) j ;;
  match res with
  | .by_continue _ => MonadErr.ret none
  | .by_break r => MonadErr.ret (some r)

def match_loop_from_after {A : Type} (default : A) (patn text : List A)
    (vnext : List Int) (i : Int) : Int -> program Unit (Option Int) :=
  fun j =>
    res <- choice
      (testPure (j = Zlength patn) ;;
        MonadLib.break (i - Zlength patn + 1))
      (testPure (j < Zlength patn) ;;
        MonadLib.continue j) ;;
    res' <- (match res with
      | .by_continue j' =>
          range_iter_break (i + 1) (Zlength text)
            (match_body default patn text vnext) j'
      | .by_break r => MonadLib.break r) ;;
    match res' with
    | .by_continue _ => MonadErr.ret none
    | .by_break r => MonadErr.ret (some r)

theorem first_occur_nonneg {A : Type} (patn text : List A) (z : Int) :
    patn ≠ [] -> first_occur patn text z -> z >= 0 := by
  intro hpat hfirst
  rcases hfirst with ⟨hsub, _⟩
  by_cases hz : z >= 0
  · exact hz
  have hzlt : z < 0 := by omega
  have hlen := congrArg AUXLib.Zlength hsub
  change ListLib.Zlength (ListLib.sublist z
    (z + ListLib.Zlength patn) text) = ListLib.Zlength patn at hlen
  rw [ListLib.Zlength_sublist'] at hlen
  have hpatlen : 0 < patn.length := by
    cases patn with
    | nil => exact (hpat rfl).elim
    | cons => simp
  have hzto : z.toNat = 0 := Int.toNat_of_nonpos (by omega)
  have hub : (z + Int.ofNat patn.length).toNat < patn.length := by
    rw [Int.toNat_lt' hpatlen]
    exact (show z + Int.ofNat patn.length < Int.ofNat patn.length by omega)
  have hlen' :
      Int.ofNat
          (min (z + Int.ofNat patn.length).toNat text.length - z.toNat) =
        Int.ofNat patn.length := by
    simpa only [AUXLib.Zlength] using hlen
  rw [hzto, Nat.sub_zero] at hlen'
  have hmin :
      min (z + Int.ofNat patn.length).toNat text.length <=
        (z + Int.ofNat patn.length).toNat := Nat.min_le_left _ _
  have hlenNat :
      min (z + Int.ofNat patn.length).toNat text.length = patn.length :=
    Int.ofNat_inj.mp hlen'
  omega

theorem string_Zlength (str : List Int) (a n : Int) :
    AUXLib.Zlength (str ++ [a]) = n + 1 -> AUXLib.Zlength str = n := by
  rw [AUXLib.Zlength_app]
  simp [AUXLib.Zlength]

theorem replace_Znth_length {A : Type} (l : List A) (n : Int) (a : A) :
    AUXLib.Zlength (AUXLib.replace_Znth n a l) = AUXLib.Zlength l := by
  unfold AUXLib.replace_Znth
  generalize Int.toNat n = k
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k =>
          simp only [AUXLib.replace_nth, AUXLib.Zlength_cons]
          rw [ih k]

end SimpleC.EE.kmp_rel_lib
