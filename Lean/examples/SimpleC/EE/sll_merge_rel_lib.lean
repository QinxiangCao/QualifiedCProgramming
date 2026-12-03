import MonadLib.Examples.mergesort

namespace SimpleC.EE.sll_merge_rel_lib

def maketuple (x p : List Int) : List Int × List Int := (x, p)

def applyf {A B : Type} (f : A -> B) (a : A) : B := f a

end SimpleC.EE.sll_merge_rel_lib
