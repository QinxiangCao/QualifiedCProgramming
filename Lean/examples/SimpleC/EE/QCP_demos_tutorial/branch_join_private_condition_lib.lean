import SimpleC.SL.IntLib

namespace SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_lib

def step (x : Int) : Int :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

end SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_lib
