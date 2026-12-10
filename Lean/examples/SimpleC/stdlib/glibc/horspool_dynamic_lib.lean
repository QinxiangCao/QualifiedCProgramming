import SimpleC.stdlib.glibc.horspool_memmem_lib
namespace SimpleC.stdlib.glibc.horspool_dynamic_lib
open AUXLib
def hp_cstring (bytes : List Int) (hayoff haylen : Int) : Prop :=
  (∀ i, 0 ≤ i ∧ i < haylen → Znth (hayoff + i) bytes 0 ≠ 0) ∧
  Znth (hayoff + haylen) bytes 0 = 0
def hp_probe_result (haylen start count result : Int) : Prop :=
  result = min (haylen - start) count
end SimpleC.stdlib.glibc.horspool_dynamic_lib
