import SimpleC.SL.CNotation
import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.QCP_demos_tutorial

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance : SacContext := ⟨naive_C_Rules⟩

variable [CEnv]

noncomputable def store_pos_int_pair (p x y : Int) : Assertion :=
  “ x >= 0 ” && “ y >= 0 ” &&
  (((&((p # struct "int_pair") ->ₛ "a")) # Int |-> x) **
   ((&((p # struct "int_pair") ->ₛ "b")) # Int |-> y))

noncomputable def store_pos_int_pair_x_only (p x y : Int) : Assertion :=
  “ x >= 0 ” && “ y >= 0 ” && ((&((p # struct "int_pair") ->ₛ "a")) # Int |-> x)

noncomputable def store_pos_int_pair_y_only (p x y : Int) : Assertion :=
  “ x >= 0 ” && “ y >= 0 ” && ((&((p # struct "int_pair") ->ₛ "b")) # Int |-> y)

end SimpleC.EE.QCP_demos_tutorial
