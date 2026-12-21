import SimpleC.SL.SeparationLogic
import SimpleC.SL.CNotation

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance avl_shapeSacContext : SacContext := ⟨naive_C_Rules⟩

variable [CEnv]

abbrev key := Int
abbrev value := Int

inductive tree : Type
  | empty : tree
  | make_tree : tree -> tree -> tree

def store_tree (p : addr) : tree -> Assertion
  | .empty => “ p = NULL ” && emp
  | .make_tree l r =>
      EX pl : addr, EX pr : addr, EX k : Int, EX v : Int, EX h : Int,
        “ p ≠ NULL ” &&
        ((&((p # struct "tree") ->ₛ "key")) # INT |-> (k)) **
        ((&((p # struct "tree") ->ₛ "value")) # INT |-> (v)) **
        ((&((p # struct "tree") ->ₛ "height")) # UCHAR |-> (h)) **
        ((&((p # struct "tree") ->ₛ "lchild")) # PTR |-> (pl)) **
        ((&((p # struct "tree") ->ₛ "rchild")) # PTR |-> (pr)) **
        store_tree pl l ** store_tree pr r

def store_tree_shape (p : addr) : Assertion :=
  EX tr : tree, store_tree p tr

def store_non_empty_tree (p : addr) : Assertion :=
  “ p ≠ NULL ” && store_tree_shape p

def single_tree_node (p : addr) (k : key) (v : value) (h : Int)
    (l r : addr) : Assertion :=
  ((&((p # struct "tree") ->ₛ "key")) # INT |-> (k)) **
  ((&((p # struct "tree") ->ₛ "value")) # INT |-> (v)) **
  ((&((p # struct "tree") ->ₛ "height")) # UCHAR |-> (h)) **
  ((&((p # struct "tree") ->ₛ "lchild")) # PTR |-> (l)) **
  ((&((p # struct "tree") ->ₛ "rchild")) # PTR |-> (r))

end SimpleC.EE
