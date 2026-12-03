import AUXLib.BinaryTree.Key

/- Root LT/EQ/GT patterns from auxlibs/BinaryTree.v:3301-3303.
Opt in locally so the source LT pattern does not shadow Lean's LT class globally. -/
open Lean Elab Command in
elab "binary_tree_dec_notation" : command => do
  elabCommand (← `(local notation "LT" => AUXLib.sumor.inleft (AUXLib.Sumbool.left _)))
  elabCommand (← `(local notation "EQ" => AUXLib.sumor.inright _))
  elabCommand (← `(local notation "GT" => AUXLib.sumor.inleft (AUXLib.Sumbool.right _)))
