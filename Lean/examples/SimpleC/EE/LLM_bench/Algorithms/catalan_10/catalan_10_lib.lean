import AUXLib.Arithmetic

namespace SimpleC.EE.LLM_bench.Algorithms.catalan_10.catalan_10_lib

/-- The recurrence used by the Rocq specification, with C₀ = 1. -/
def catalan_nat : Nat → Int
  | 0 => 1
  | k + 1 => catalan_nat k * (4 * Int.ofNat (k + 1) - 2) / (Int.ofNat (k + 1) + 1)

def catalan (n : Int) : Int := catalan_nat n.toNat

theorem catalan_ten : catalan 10 = 16796 := by decide

end SimpleC.EE.LLM_bench.Algorithms.catalan_10.catalan_10_lib
