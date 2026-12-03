import Std.Tactic

namespace AUXLib

def andb_true_left_true {b1 b2 : Bool} :
    (b1 && b2) = true -> b1 = true := by
  cases b1 <;> simp

def andb_true_right_true {b1 b2 : Bool} :
    (b1 && b2) = true -> b2 = true := by
  cases b1 <;> simp

end AUXLib
