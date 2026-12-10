import SimpleC.stdlib.glibc.memmove_model

namespace SimpleC.stdlib.glibc.memmove_lib
open SimpleC.stdlib.glibc.memmove_model

def mm_cells (base len : Int) (m : mm_memory) : List (Option Int) :=
  (List.range len.toNat).map (fun k => m (base + Int.ofNat k))
def mm_lookup (m : mm_memory) (p : Int) := m p
def mm_in (p b1 n1 b2 n2 : Int) :=
  (b1 ≤ p ∧ p < b1 + n1) ∨ (b2 ≤ p ∧ p < b2 + n2)
def mm_separated (b1 n1 b2 n2 : Int) :=
  b1 + n1 ≤ b2 ∨ b2 + n2 ≤ b1 ∨ n1 = 0 ∨ n2 = 0
def mm_initialized (m : mm_memory) (p : Int) := ∃ v, m p = some v
def mm_access (m : mm_memory) (s d n b1 n1 b2 n2 : Int) :=
  ∀ i, 0 ≤ i ∧ i < n →
    mm_in (s + i) b1 n1 b2 n2 ∧ mm_in (d + i) b1 n1 b2 n2 ∧
    mm_initialized m (s + i)

end SimpleC.stdlib.glibc.memmove_lib
