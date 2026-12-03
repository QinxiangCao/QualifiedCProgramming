import GraphLibTests.PathBehavior

namespace GraphLibTests.PathInstancePriority

open GraphLib GraphLibTests.PathBehavior

noncomputable section

-- These are global, not local binder instances: derived instances must not steal them.
instance directCons : Destruct1nPath Unit Unit Int (List Int) paths empties singles concats := consView
instance directSnoc : Destructn1Path Unit Unit Int (List Int) paths empties singles concats := snocView
instance sourceInd : PathInd1n.{0,0,0,0,0} Unit Unit Int (List Int) paths empties singles concats := consInd
instance sourceIndSnoc : PathIndn1.{0,0,0,0,0} Unit Unit Int (List Int) paths empties singles concats := snocInd

def chosenCons : Destruct1nPath Unit Unit Int (List Int) paths empties singles concats := inferInstance
def chosenSnoc : Destructn1Path Unit Unit Int (List Int) paths empties singles concats := inferInstance

example : chosenCons = directCons := rfl
example : chosenSnoc = directSnoc := rfl
example : destruct_1n_path () ([7, 8, 9] : List Int) trivial = DestructStep1n [8, 9] () () 7 := rfl
example : destruct_n1_path () ([7, 8, 9] : List Int) trivial = DestructStepn1 [7, 8] () () 9 := rfl

-- The earlier tests also prove synthesis without either direct implementation.
-- Changing which class was registered most recently must not change the choice here.
instance laterDirectCons : Destruct1nPath Unit Unit Int (List Int) paths empties singles concats := consView
instance laterDirectSnoc : Destructn1Path Unit Unit Int (List Int) paths empties singles concats := snocView

example : (inferInstance : Destruct1nPath Unit Unit Int (List Int) paths empties singles concats) =
    laterDirectCons := rfl
example : (inferInstance : Destructn1Path Unit Unit Int (List Int) paths empties singles concats) =
    laterDirectSnoc := rfl

end

end GraphLibTests.PathInstancePriority
