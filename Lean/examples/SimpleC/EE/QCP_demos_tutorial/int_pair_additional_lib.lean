import SimpleC.SL.CNotation
import SimpleC.EE.QCP_demos_tutorial.swap_simple1_lib

namespace SimpleC.EE.QCP_demos_tutorial

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance : SacContext := ⟨naive_C_Rules⟩

variable [CEnv]

noncomputable def store_int_pair_x_only (p x : Int) : Assertion :=
  (&((p # struct "int_pair") ->ₛ "a")) # Int |-> x

noncomputable def store_int_pair_y_only (p y : Int) : Assertion :=
  (&((p # struct "int_pair") ->ₛ "b")) # Int |-> y

end SimpleC.EE.QCP_demos_tutorial
