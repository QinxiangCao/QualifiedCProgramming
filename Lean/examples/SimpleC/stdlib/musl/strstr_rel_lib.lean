import SimpleC.SL.LeanPrinterPrelude

namespace SimpleC.stdlib.musl.strstr_rel_lib
open AUXLib
open scoped CoqZ

def substring_at (hay needle : List Int) (i : Int) : Prop :=
  0 ≤ i ∧ i + Zlength needle ≤ Zlength hay ∧ sublist i (i + Zlength needle) hay = needle
def first_substring (hay needle : List Int) (i : Int) : Prop :=
  substring_at hay needle i ∧ (∀ j, 0 ≤ j ∧ j < i → ¬ substring_at hay needle j)
def no_match_before (hay needle : List Int) (i : Int) : Prop :=
  ∀ j, 0 ≤ j ∧ j < i → ¬ substring_at hay needle j
def strstr_result (hay needle : List Int) (base result : Int) : Prop :=
  (result = 0 ∧ ∀ i, ¬ substring_at hay needle i) ∨
  (∃ i, first_substring hay needle i ∧ result = base + i)
def memchr_zero_result (hay : List Int) (base start count result : Int) : Prop :=
  (Zlength hay - start < count ∧ result = base + Zlength hay ∧ result ≠ 0) ∨
  (count ≤ Zlength hay - start ∧ result = 0)
def nonzero_bytes (s : List Int) : Prop := Forall (fun c => 0 < c ∧ c < 256) s
def first_byte_at (hay : List Int) (c i : Int) : Prop :=
  (0 ≤ i ∧ i < Zlength hay) ∧ Znth i hay 0 = c ∧
  (∀ j, 0 ≤ j ∧ j < i → Znth j hay 0 ≠ c)
def strchr_result (hay : List Int) (c base result : Int) : Prop :=
  (result = 0 ∧ ∀ i, ¬ first_byte_at hay (Z.land c 255) i) ∨
  (∃ i, first_byte_at hay (Z.land c 255) i ∧ result = base + i ∧ result ≠ 0)
def rolling2 (hay : List Int) (i word : Int) : Prop :=
  (1 ≤ i ∧ i ≤ Zlength hay) ∧
  word = Z.land (256 * Znth (i - 1) (hay ++ [0]) 0 + Znth i (hay ++ [0]) 0) 65535
def needle2 (needle : List Int) (word : Int) : Prop :=
  Zlength needle = 2 ∧ word = 256 * Znth 0 needle 0 + Znth 1 needle 0
def rolling3 (hay : List Int) (i word : Int) : Prop :=
  (2 ≤ i ∧ i ≤ Zlength hay) ∧
  word = Z.land (16777216 * Znth (i - 2) (hay ++ [0]) 0 +
    65536 * Znth (i - 1) (hay ++ [0]) 0 + 256 * Znth i (hay ++ [0]) 0) 4294967295
def needle3 (needle : List Int) (word : Int) : Prop :=
  Zlength needle = 3 ∧ word = 16777216 * Znth 0 needle 0 + 65536 * Znth 1 needle 0 + 256 * Znth 2 needle 0
def rolling4 (hay : List Int) (i word : Int) : Prop :=
  (3 ≤ i ∧ i ≤ Zlength hay) ∧
  word = Z.land (16777216 * Znth (i - 3) (hay ++ [0]) 0 +
    65536 * Znth (i - 2) (hay ++ [0]) 0 + 256 * Znth (i - 1) (hay ++ [0]) 0 +
    Znth i (hay ++ [0]) 0) 4294967295
def needle4 (needle : List Int) (word : Int) : Prop :=
  Zlength needle = 4 ∧ word = 16777216 * Znth 0 needle 0 +
    65536 * Znth 1 needle 0 + 256 * Znth 2 needle 0 + Znth 3 needle 0
def memcmp_zero (bytes : List Int) (i j count ret : Int) : Prop :=
  0 ≤ count ∧ (ret = 0 ↔ sublist i (i + count) bytes = sublist j (j + count) bytes)
def byteset_prefix (needle : List Int) (upto : Int) (bits : List Int) : Prop :=
  ∀ c, 0 ≤ c ∧ c < 256 →
    (Z.testbit (Znth (c / 64) bits 0) (c % 64) = true ↔
     ∃ j, (0 ≤ j ∧ j < upto) ∧ Znth j needle 0 = c)
def shift_prefix (needle : List Int) (upto : Int) (entries : List Int) : Prop :=
  ∀ c j, 0 ≤ c ∧ c < 256 → 0 ≤ j ∧ j < upto → Znth j needle 0 = c →
    (∀ k, j < k ∧ k < upto → Znth k needle 0 ≠ c) → Znth c entries 0 = j + 1
def matched_range (hay needle : List Int) (pos lo hi : Int) : Prop :=
  ∀ j, lo ≤ j ∧ j < hi → Znth (pos + j) hay 0 = Znth j needle 0
def right_half_matched (hay needle : List Int) (pos split memory next : Int) : Prop :=
  max split memory ≤ next ∧ matched_range hay needle pos (max split memory) next
def maxsuf_cut_index64 (index length : Int) : Prop :=
  0 ≤ index ∧ (index = 18446744073709551615 ∨ index < length)
def string_period (needle : List Int) (period : Int) : Prop :=
  0 < period ∧ ∀ j, 0 ≤ j → j + period < Zlength needle → Znth j needle 0 = Znth (j + period) needle 0
def least_string_period (needle : List Int) (period : Int) : Prop :=
  string_period needle period ∧ ∀ q, string_period needle q → period ≤ q
def local_period (needle : List Int) (split period : Int) : Prop :=
  (0 ≤ split ∧ split ≤ Zlength needle) ∧ 0 < period ∧
  ∀ j, 0 ≤ j ∧ j < period → 0 ≤ split + j - period ∧ split + j - period < split →
    split + j < Zlength needle → Znth (split + j - period) needle 0 = Znth (split + j) needle 0
def critical_split (needle : List Int) (split shift : Int) : Prop :=
  ∃ period, least_string_period needle period ∧ (0 ≤ split ∧ split < period) ∧
    (0 < shift ∧ shift ≤ period) ∧ local_period needle split period
def critical_min_local (needle : List Int) (split : Int) : Prop :=
  ∃ period, least_string_period needle period ∧ local_period needle split period ∧
    ∀ q, local_period needle split q → period ≤ q
def critical_search_split (needle : List Int) (split shift : Int) : Prop :=
  critical_split needle split shift ∧ critical_min_local needle split
def periodic_memory_state (needle : List Int) (shift memory remembered : Int) : Prop :=
  (memory = 0 ∨ memory = remembered) ∧
  (remembered = 0 ∨ remembered = Zlength needle - shift) ∧
  (remembered ≠ 0 → string_period needle shift)

end SimpleC.stdlib.musl.strstr_rel_lib
