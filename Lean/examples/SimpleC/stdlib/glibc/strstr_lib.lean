import SimpleC.stdlib.glibc.horspool_dynamic_lib

namespace SimpleC.stdlib.glibc.strstr_lib
open AUXLib SimpleC.stdlib.glibc.horspool_memmem_lib SimpleC.stdlib.glibc.horspool_dynamic_lib

def gs_bytes (b : List Int) := Forall (fun x => 0 ≤ x ∧ x ≤ 255) b
def gs_inputs (b : List Int) (len ho hl no nl : Int) : Prop :=
  Zlength b = len ∧ (0 ≤ len ∧ len ≤ 2147483647) ∧
  0 ≤ ho ∧ 0 ≤ hl ∧ ho + hl < len ∧
  0 ≤ no ∧ 0 ≤ nl ∧ no + nl < len ∧
  gs_bytes b ∧ hp_cstring b ho hl ∧ hp_cstring b no nl ∧
  (256 < nl → ho + hl < no ∨ no + nl < ho)
def gs_strchr (b : List Int) (base ho hl c r : Int) : Prop :=
  (r = 0 ∧ ∀ i, 0 ≤ i ∧ i < hl → Znth (ho + i) b 0 ≠ c) ∨
  ∃ i, (0 ≤ i ∧ i < hl) ∧ r = base + ho + i ∧ r ≠ 0 ∧
    Znth (ho + i) b 0 = c ∧ (∀ j, 0 ≤ j ∧ j < i → Znth (ho + j) b 0 ≠ c)
def gs_probe (total limit result : Int) := result = min total limit
def gs_lag (b : List Int) (ho pos lag : Int) :=
  if pos < lag then 0 else Znth (ho + pos - lag) b 0
def gs_word (b : List Int) (ho k pos : Int) :=
  if k = 2 then 65536 * gs_lag b ho pos 2 + gs_lag b ho pos 1
  else 16777216 * gs_lag b ho pos 3 + 65536 * gs_lag b ho pos 2 + 256 * gs_lag b ho pos 1
def gs_short (b : List Int) (ho hl no k pos h1 h2 : Int) : Prop :=
  h1 = gs_word b no k k ∧ h2 = gs_word b ho k pos ∧
  hp_no_match_before b ho hl no k (pos - k)

end SimpleC.stdlib.glibc.strstr_lib
