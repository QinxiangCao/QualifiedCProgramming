import SimpleC.SL.LeanPrinterPrelude

namespace SimpleC.stdlib.glibc.horspool_memmem_lib
open AUXLib
open scoped CoqZ
def hp_hash (previous current : Int) : Int := (current - 8 * previous) % 256
def hp_hash_at (bytes : List Int) (position : Int) : Int :=
  hp_hash (Znth (position - 1) bytes 0) (Znth position bytes 0)
def hp_inputs (bytes : List Int) (length hayoff haylen needleoff needlelen : Int) : Prop :=
  Zlength bytes = length ∧ (0 ≤ length ∧ length ≤ 2147483647) ∧
  0 ≤ hayoff ∧ 0 ≤ haylen ∧ hayoff + haylen ≤ length ∧
  0 ≤ needleoff ∧ (3 ≤ needlelen ∧ needlelen ≤ 256) ∧ needleoff + needlelen ≤ length ∧
  Forall (fun value => 0 ≤ value ∧ value ≤ 255) bytes
def hp_match_at (bytes : List Int) (hayoff haylen needleoff needlelen position : Int) : Prop :=
  0 ≤ position ∧ position + needlelen ≤ haylen ∧
  ∀ index, 0 ≤ index ∧ index < needlelen →
    Znth (hayoff + position + index) bytes 0 = Znth (needleoff + index) bytes 0
def hp_no_match_before (bytes : List Int) (hayoff haylen needleoff needlelen bound : Int) : Prop :=
  ∀ position, 0 ≤ position ∧ position < bound →
    ¬ hp_match_at bytes hayoff haylen needleoff needlelen position
def hp_result (bytes : List Int) (base hayoff haylen needleoff needlelen result : Int) : Prop :=
  (result = 0 ∧ ∀ position, ¬ hp_match_at bytes hayoff haylen needleoff needlelen position) ∨
  ∃ position, result = base + hayoff + position ∧
    hp_match_at bytes hayoff haylen needleoff needlelen position ∧
    hp_no_match_before bytes hayoff haylen needleoff needlelen position
def hp_rightmost (bytes : List Int) (needleoff «prefix» hash value : Int) : Prop :=
  (0 ≤ value ∧ value < «prefix») ∧
  (value = 0 ∨ (1 ≤ value ∧ hp_hash_at bytes (needleoff + value) = hash)) ∧
  ∀ index, 1 ≤ index ∧ index < «prefix» → hp_hash_at bytes (needleoff + index) = hash → index ≤ value
def hp_table_prefix (bytes : List Int) (needleoff «prefix» : Int) (table : List Int) : Prop :=
  Zlength table = 256 ∧
  ∀ hash, 0 ≤ hash ∧ hash < 256 → hp_rightmost bytes needleoff «prefix» hash (Znth hash table 0)
def hp_table_final (bytes : List Int) (needleoff needlelen : Int) (table : List Int) (shift1 : Int) : Prop :=
  ∃ internal, hp_table_prefix bytes needleoff (needlelen - 1) internal ∧
    shift1 = needlelen - 1 - Znth (hp_hash_at bytes (needleoff + needlelen - 1)) internal 0 ∧
    table = replace_Znth (hp_hash_at bytes (needleoff + needlelen - 1)) (needlelen - 1) internal
def hp_filter_offset (last offset : Int) : Prop :=
  15 ≤ last → 0 ≤ offset ∧ offset + 8 ≤ last
def hp_memcmp_result (bytes : List Int) (left right count result : Int) : Prop :=
  result = 0 ↔ ∀ index, 0 ≤ index ∧ index < count →
    Znth (left + index) bytes 0 = Znth (right + index) bytes 0

end SimpleC.stdlib.glibc.horspool_memmem_lib
