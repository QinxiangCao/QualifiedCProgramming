import SimpleC.SL.LeanPrinterPrelude

namespace SimpleC.stdlib.glibc.memmove_model

def mm_memory := Int → Option Int
def mm_write (m : mm_memory) (p : Int) (v : Option Int) : mm_memory :=
  fun a => if a = p then v else m a
def mm_snapshot (before : mm_memory) (s d n : Int) : mm_memory :=
  fun a => if d ≤ a ∧ a < d + n then before (s + a - d) else before a

end SimpleC.stdlib.glibc.memmove_model
