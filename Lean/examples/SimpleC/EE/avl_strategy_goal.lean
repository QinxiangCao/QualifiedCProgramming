import SimpleC.EE.avl_shape

namespace SimpleC.EE

open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance avl_strategy_goalSacContext : SacContext := ⟨naive_C_Rules⟩

variable [CEnv]

def avl_strategy0 : Prop :=
  forall (p : Int) (tr0 : tree),
    TT && emp ** store_tree p tr0 |--
      (TT && emp) **
        (ALL tr1 : tree,
          (TT && “ tr0 = tr1 ” && emp) -*
            (TT && emp ** store_tree p tr1))

def avl_strategy9 : Prop :=
  forall p : Int,
    TT && emp ** store_tree_shape p |--
      (TT && emp) **
        ((TT && emp) -* (TT && emp ** store_tree_shape p))

def avl_strategy12 : Prop :=
  forall p : Int,
    TT && emp ** store_non_empty_tree p |--
      (TT && emp) **
        ((TT && emp) -* (TT && emp ** store_non_empty_tree p))

def avl_strategy25 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_uchar p x |--
      (TT && “ x >= 0 ” && emp ** naive_C_Rules.poly_store FET_uchar p x) **
        ((TT && emp) -* (TT && emp))

def avl_strategy26 : Prop :=
  forall (x p : Int),
    TT && emp ** naive_C_Rules.poly_store FET_uchar p x |--
      (TT && “ x <= 255 ” && emp ** naive_C_Rules.poly_store FET_uchar p x) **
        ((TT && emp) -* (TT && emp))

def avl_strategy7 : Prop :=
  forall (l v k h r p : Int),
    TT && emp **
      naive_C_Rules.poly_store FET_int (&((p # struct "tree") ->ₛ "key")) k **
      naive_C_Rules.poly_store FET_int (&((p # struct "tree") ->ₛ "value")) v **
      naive_C_Rules.poly_store FET_uchar (&((p # struct "tree") ->ₛ "height")) h **
      naive_C_Rules.poly_store FET_ptr (&((p # struct "tree") ->ₛ "lchild")) l **
      naive_C_Rules.poly_store FET_ptr (&((p # struct "tree") ->ₛ "rchild")) r |--
      (TT && emp ** single_tree_node p k v h l r) **
        ((TT && emp) -* (TT && emp))

def avl_strategy8 : Prop :=
  TT && emp |--
    (TT && emp) **
      (ALL p : Int, ALL v : Int, ALL l : Int, ALL r : Int,
        ALL h : Int, ALL k : Int,
          (TT && emp ** single_tree_node p k v h l r) -*
            (TT && emp **
              naive_C_Rules.poly_store FET_int (&((p # struct "tree") ->ₛ "key")) k **
              naive_C_Rules.poly_store FET_int (&((p # struct "tree") ->ₛ "value")) v **
              naive_C_Rules.poly_store FET_uchar (&((p # struct "tree") ->ₛ "height")) h **
              naive_C_Rules.poly_store FET_ptr (&((p # struct "tree") ->ₛ "lchild")) l **
              naive_C_Rules.poly_store FET_ptr (&((p # struct "tree") ->ₛ "rchild")) r))

def avl_strategy1 : Prop :=
  forall (p : Int) (tr : tree),
    TT && “ p ≠ 0 ” && emp ** store_tree p tr |--
      EX k : Int, EX v : Int, EX h : Int, EX l : Int, EX r : Int,
        EX tr1 : tree, EX tr2 : tree,
          (TT && “ p ≠ 0 ” && “ tr = tree.make_tree tr1 tr2 ” && emp **
            single_tree_node p k v h l r ** store_tree l tr1 ** store_tree r tr2) **
          ((TT && emp) -* (TT && emp))

def avl_strategy2 : Prop :=
  forall p : Int,
    TT && “ p ≠ 0 ” && emp |--
      (TT && “ p ≠ 0 ” && emp) **
        (ALL tr : tree, ALL tr1 : tree, ALL tr2 : tree, ALL l : Int,
          ALL v : Int, ALL h : Int, ALL k : Int, ALL r : Int,
            (TT && “ tr = tree.make_tree tr1 tr2 ” && emp **
              single_tree_node p k v h l r ** store_tree l tr1 ** store_tree r tr2) -*
            (TT && emp ** store_tree p tr))

def avl_strategy3 : Prop :=
  forall (p : Int) (tr : tree),
    TT && “ p = 0 ” && emp ** store_tree p tr |--
      (TT && “ p = 0 ” && “ tr = tree.empty ” && emp) **
        ((TT && emp) -* (TT && emp))

def avl_strategy4 : Prop :=
  forall p : Int,
    TT && “ p = 0 ” && emp |--
      (TT && “ p = 0 ” && emp) **
        (ALL tr : tree,
          (TT && “ tr = tree.empty ” && emp) -*
            (TT && emp ** store_tree p tr))

def avl_strategy10 : Prop :=
  forall p : Int,
    TT && emp ** store_tree_shape p |--
      EX tr : tree,
        (TT && emp ** store_tree p tr) **
          ((TT && emp) -* (TT && emp))

def avl_strategy11 : Prop :=
  TT && emp |--
    (TT && emp) **
      (ALL p : Int, ALL tr : tree,
        (TT && emp ** store_tree p tr) -*
          (TT && emp ** store_tree_shape p))

def avl_strategy13 : Prop :=
  forall p : Int,
    TT && emp ** store_non_empty_tree p |--
      (TT && “ p ≠ 0 ” && emp ** store_tree_shape p) **
        ((TT && emp) -* (TT && emp))

def avl_strategy15 : Prop :=
  forall p : Int,
    TT && “ p ≠ 0 ” && emp |--
      (TT && “ p ≠ 0 ” && emp) **
        ((TT && emp ** store_tree_shape p) -*
          (TT && emp ** store_non_empty_tree p))

def avl_strategy16 : Prop :=
  forall p : Int,
    TT && “ p ≠ 0 ” && emp |--
      (TT && “ p ≠ 0 ” && emp) **
        (ALL tr : tree, ALL tr1 : tree, ALL tr2 : tree, ALL l : Int,
          ALL v : Int, ALL h : Int, ALL k : Int, ALL r : Int,
            (TT && “ tr = tree.make_tree tr1 tr2 ” && emp **
              single_tree_node p k v h l r ** store_tree l tr1 ** store_tree r tr2) -*
            (TT && emp ** store_tree p tr))

def avl_strategy17 : Prop :=
  TT && emp |--
    (TT && emp) **
      (ALL tr : tree,
        (TT && “ tr = tree.empty ” && emp) -*
          (TT && emp ** store_tree 0 tr))

def avl_strategy5 : Prop :=
  forall (p v l r h k : Int),
    TT && emp ** single_tree_node p k v h l r |--
      (TT && emp **
        naive_C_Rules.poly_store FET_int (&((p # struct "tree") ->ₛ "key")) k **
        naive_C_Rules.poly_store FET_int (&((p # struct "tree") ->ₛ "value")) v **
        naive_C_Rules.poly_store FET_uchar (&((p # struct "tree") ->ₛ "height")) h **
        naive_C_Rules.poly_store FET_ptr (&((p # struct "tree") ->ₛ "lchild")) l **
        naive_C_Rules.poly_store FET_ptr (&((p # struct "tree") ->ₛ "rchild")) r) **
      ((TT && emp) -* (TT && emp))

def avl_strategy6 : Prop :=
  TT && emp |--
    (TT && emp) **
      (ALL l : Int, ALL v : Int, ALL k : Int, ALL h : Int, ALL r : Int, ALL p : Int,
        (TT && emp **
          naive_C_Rules.poly_store FET_int (&((p # struct "tree") ->ₛ "key")) k **
          naive_C_Rules.poly_store FET_int (&((p # struct "tree") ->ₛ "value")) v **
          naive_C_Rules.poly_store FET_uchar (&((p # struct "tree") ->ₛ "height")) h **
          naive_C_Rules.poly_store FET_ptr (&((p # struct "tree") ->ₛ "lchild")) l **
          naive_C_Rules.poly_store FET_ptr (&((p # struct "tree") ->ₛ "rchild")) r) -*
        (TT && emp ** single_tree_node p k v h l r))

structure avl_Strategy_Correct : Type where
  avl_strategy0_correctness : avl_strategy0
  avl_strategy9_correctness : avl_strategy9
  avl_strategy12_correctness : avl_strategy12
  avl_strategy25_correctness : avl_strategy25
  avl_strategy26_correctness : avl_strategy26
  avl_strategy7_correctness : avl_strategy7
  avl_strategy8_correctness : avl_strategy8
  avl_strategy1_correctness : avl_strategy1
  avl_strategy2_correctness : avl_strategy2
  avl_strategy3_correctness : avl_strategy3
  avl_strategy4_correctness : avl_strategy4
  avl_strategy10_correctness : avl_strategy10
  avl_strategy11_correctness : avl_strategy11
  avl_strategy13_correctness : avl_strategy13
  avl_strategy15_correctness : avl_strategy15
  avl_strategy16_correctness : avl_strategy16
  avl_strategy17_correctness : avl_strategy17
  avl_strategy5_correctness : avl_strategy5
  avl_strategy6_correctness : avl_strategy6

end SimpleC.EE
