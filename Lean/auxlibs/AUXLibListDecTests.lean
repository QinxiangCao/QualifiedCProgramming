import AUXLib.ListDec
open AUXLib
namespace AUXLib.ListDec.Tests
example : diff [3, 1, 3, 2, 2] [1, 2, 1] = [3, 3] := rfl
example : inclb [1, 1, 2] [2, 1] = true := rfl
example : disjointb [1, 2, 3] [3] = false := rfl
example : bool_decide (NoDup [1, 2, 1]) = false := rfl
example : bool_decide (incl [3, 3] [1, 3]) = true := rfl
example : bool_decide (disjoint [1, 1] [2, 3]) = true := rfl
example {A : Type u} [EqDec A] (a : A) (l : List A) : Decision (In a l) := inferInstance
example {A : Type u} [EqDec A] (x : A) (xs ys : List A) :
    diff (x::xs) ys = (if inb x ys then diff xs ys else x :: diff xs ys) := rfl
example (xs ys : List (Type u)) : disjoint xs ys → disjoint ys xs := disjoint_sym.symm _ _
#print axioms NoDup_dec
#print axioms diff_app_r
end AUXLib.ListDec.Tests
