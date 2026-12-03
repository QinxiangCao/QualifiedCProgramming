import SimpleC.SL.LeanPrinterPrelude

/-! The case library from `Rocq/stdlib/string_lib.v`. String validity is a
separate contract premise; `store_string` describes only the backing array. -/
namespace SimpleC.stdlib.string_lib

open AUXLib SimpleC.SL.SeparationLogic

def all_ascii (s : List Int) : Prop :=
  ∀ i, 0 ≤ i ∧ i < Zlength s → 0 ≤ Znth i s 0 ∧ Znth i s 0 ≤ 127

def no_inner_nul (s : List Int) : Prop :=
  ∀ i, 0 ≤ i ∧ i < Zlength s → Znth i s 0 ≠ 0

def valid_string (s : List Int) : Prop := all_ascii s ∧ no_inner_nul s

def c_string (s : List Int) : List Int := s ++ [0]

def string_length (s : List Int) : Int := Zlength s

noncomputable def store_string (p : Int) (s : List Int) : naive_C_Rules.expr :=
  naive_C_Rules.CharArray.full p (string_length s + 1) (c_string s)

def memchr_result (bytes : List Int) (c n ret s : Int) : Prop :=
  (∃ i, (0 ≤ i ∧ i < n) ∧ Znth i bytes 0 = c ∧
    (∀ k, 0 ≤ k ∧ k < i → Znth k bytes 0 ≠ c) ∧ ret = s + i) ∨
  ((∀ k, 0 ≤ k ∧ k < n → Znth k bytes 0 ≠ c) ∧ ret = 0)

def strchr_result (str : List Int) (c ret s : Int) : Prop :=
  (∃ i, (0 ≤ i ∧ i < string_length str) ∧ Znth i str 0 = c ∧
    (∀ k, 0 ≤ k ∧ k < i → Znth k str 0 ≠ c) ∧ ret = s + i) ∨
  ((∀ k, 0 ≤ k ∧ k < string_length str → Znth k str 0 ≠ c) ∧
    ((c = 0 ∧ ret = s + string_length str) ∨ (c ≠ 0 ∧ ret = 0)))

def strcmp_result (str1 str2 : List Int) (ret : Int) : Prop :=
  ∃ i, (0 ≤ i ∧ i ≤ string_length str1) ∧ i ≤ string_length str2 ∧
    (∀ k, 0 ≤ k ∧ k < i → Znth k (c_string str1) 0 = Znth k (c_string str2) 0) ∧
    ret = Znth i (c_string str1) 0 - Znth i (c_string str2) 0 ∧
    (Znth i (c_string str1) 0 = 0 ∨ Znth i (c_string str1) 0 ≠ Znth i (c_string str2) 0)

def strncmp_result (str1 str2 : List Int) (n ret : Int) : Prop :=
  ∃ i, (0 ≤ i ∧ i ≤ n) ∧ i ≤ string_length str1 ∧ i ≤ string_length str2 ∧
    (∀ k, 0 ≤ k ∧ k < i → Znth k (c_string str1) 0 = Znth k (c_string str2) 0) ∧
    ((i = n ∧ ret = 0) ∨ (i < n ∧
      ret = Znth i (c_string str1) 0 - Znth i (c_string str2) 0 ∧
      (Znth i (c_string str1) 0 = 0 ∨ Znth i (c_string str1) 0 ≠ Znth i (c_string str2) 0)))

def strncpy_content (src : List Int) (n : Int) (out : List Int) : Prop :=
  0 ≤ n ∧ ((n ≤ string_length src ∧ out = sublist 0 n src) ∨
    (string_length src < n ∧ out = src ++ List.replicate (n - string_length src).toNat 0))

def strncat_result (dst src : List Int) (n : Int) (out : List Int) : Prop :=
  0 ≤ n ∧ ((string_length src ≤ n ∧ out = dst ++ src) ∨
    (n < string_length src ∧ out = dst ++ sublist 0 n src))

def memmove_content (before : List Int) (source destination count : Int) : List Int :=
  sublist 0 destination before ++ sublist source (source + count) before ++
    sublist (destination + count) (Zlength before) before

open AUXLib

theorem string_length_nonneg (str : List Int) : 0 ≤ string_length str :=
  Zlength_nonneg str

theorem c_string_Znth_inside (str : List Int) (i d : Int)
    (hi : 0 ≤ i ∧ i < string_length str) : Znth i (c_string str) d = Znth i str d :=
  ListLib.app_Znth1 d str [0] i hi

theorem c_string_Znth_terminator (str : List Int) (d : Int) :
    Znth (string_length str) (c_string str) d = 0 := by
  unfold string_length c_string
  rw [app_Znth2 d str [0] (Zlength str) (le_refl _), Int.sub_self]
  rfl

theorem c_string_nonzero_index_lt (str : List Int) (i : Int)
    (hlo : 0 ≤ i) (hhi : i ≤ string_length str)
    (hn : Znth i (c_string str) 0 ≠ 0) : i < string_length str := by
  by_contra h
  have he : i = string_length str := by omega
  rw [he, c_string_Znth_terminator] at hn
  exact hn rfl

theorem c_string_zero_index_eq_length (str : List Int) (i : Int)
    (hv : valid_string str) (hlo : 0 ≤ i) (hhi : i ≤ string_length str)
    (hz : Znth i (c_string str) 0 = 0) : i = string_length str := by
  by_contra h
  have hi : 0 ≤ i ∧ i < string_length str := by omega
  rw [c_string_Znth_inside str i 0 hi] at hz
  exact hv.2 i hi hz

theorem c_string_char_bound (str : List Int) (i : Int) (hv : valid_string str)
    (hi : 0 ≤ i ∧ i ≤ string_length str) : 0 ≤ Znth i (c_string str) 0 ∧ Znth i (c_string str) 0 ≤ 127 := by
  by_cases he : i = string_length str
  · rw [he, c_string_Znth_terminator]
    omega
  · have hb : 0 ≤ i ∧ i < string_length str := by omega
    rw [c_string_Znth_inside str i 0 hb]
    exact hv.1 i hb


end SimpleC.stdlib.string_lib
