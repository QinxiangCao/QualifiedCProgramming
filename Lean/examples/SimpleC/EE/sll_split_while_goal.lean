import SimpleC.EE.sll_lib
import SimpleC.EE.sll_merge_rel_lib
import SimpleC.EE.safeexec_strategy_proof
import MonadLib.Examples.mergesort

namespace SimpleC.EE.sll_split_while_goal

open MonadLib
open MonadLib.StateRelMonad
open MonadLib.Examples.mergesort
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open SimpleC.EE
open SimpleC.EE.sll_merge_rel_lib
open scoped SimpleC.SL.SAC
open scoped MonadNotation StateRelMonadNotation

local instance sll_split_while_goalSacContext : SacContext :=
  ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

noncomputable def split_while_entail_wit_2_2 : Prop :=
  (forall (q_pre p_pre : Int)
      (X_low_level_spec : (List Int × List Int) -> Unit -> Prop)
      (p_pre_v q_pre_v q_v_2 x : Int) (l_2 l1_2 l2_2 : List Int)
      (x_next x_data : Int) (l1_new : List Int)
      (PreH1 : x_next = 0)
      (PreH2 : safeExec MonadLib.StateRelMonad.ATrue
        (r <- split_rec_rel l1_new l2_2 (x_data :: l1_2) ;;
          reversepair r) X_low_level_spec)
      (PreH3 : l_2 = x_data :: l1_new) (PreH4 : x ≠ 0)
      (PreH5 : q_pre_v = 0) (PreH6 : p_pre_v = 0),
    (p_pre # PTR |-> (x)) ** sll x (x_data :: l1_2) **
        sll x_next l1_new ** (q_pre # PTR |-> (q_v_2)) **
        sll q_v_2 l2_2 ** (&("t") # PTR |-> (x_next)) |--
      EX q_v : Int, EX p_v : Int, EX l : List Int,
        EX l1 : List Int, EX l2 : List Int,
          “ safeExec MonadLib.StateRelMonad.ATrue (split_rec_rel l l1 l2) X_low_level_spec ” &&
          “ q_pre_v = 0 ” && “ p_pre_v = 0 ” &&
          sll x_next l ** (p_pre # PTR |-> (p_v)) ** sll p_v l1 **
          (q_pre # PTR |-> (q_v)) ** sll q_v l2 **
          (&("t") # PTR |->_)) ∨
  (forall (X_low_level_spec : (List Int × List Int) -> Unit -> Prop)
      (p_pre_v q_pre_v x : Int) (l_2 l1_2 l2_2 : List Int)
      (x_next x_data : Int) (l1_new : List Int)
      (PreH1 : x_next = 0)
      (PreH2 : safeExec MonadLib.StateRelMonad.ATrue
        (r <- split_rec_rel l1_new l2_2 (x_data :: l1_2) ;;
          reversepair r) X_low_level_spec)
      (PreH3 : l_2 = x_data :: l1_new) (PreH4 : x ≠ 0)
      (PreH5 : q_pre_v = 0) (PreH6 : p_pre_v = 0),
    sll x_next l1_new |--
      “ safeExec MonadLib.StateRelMonad.ATrue (split_rec_rel [] (x_data :: l1_2) l2_2)
          X_low_level_spec ” && emp)

noncomputable def split_while_return_wit_1 : Prop :=
  (forall (q_pre p_pre : Int)
      (X_low_level_spec : (List Int × List Int) -> Unit -> Prop)
      (p_pre_v_2 q_pre_v_2 q_v p_v x : Int) (l l1 l2 : List Int)
      (PreH1 : x = 0)
      (PreH2 : safeExec MonadLib.StateRelMonad.ATrue (split_rec_rel l l1 l2) X_low_level_spec)
      (PreH3 : q_pre_v_2 = 0) (PreH4 : p_pre_v_2 = 0),
    sll x l ** (p_pre # PTR |-> (p_v)) ** sll p_v l1 **
        (q_pre # PTR |-> (q_v)) ** sll q_v l2 |--
      EX q_pre_v : Int, EX p_pre_v : Int, EX s1 : List Int,
        EX s2 : List Int,
          “ safeExec MonadLib.StateRelMonad.ATrue (StateRelMonad.ret (maketuple s1 s2))
              X_low_level_spec ” &&
          (p_pre # PTR |-> (p_pre_v)) ** sll p_pre_v s1 **
          (q_pre # PTR |-> (q_pre_v)) ** sll q_pre_v s2) ∨
  (forall (X_low_level_spec : (List Int × List Int) -> Unit -> Prop)
      (p_pre_v_2 q_pre_v_2 x : Int) (l l1 l2 : List Int)
      (PreH1 : x = 0)
      (PreH2 : safeExec MonadLib.StateRelMonad.ATrue (split_rec_rel l l1 l2) X_low_level_spec)
      (PreH3 : q_pre_v_2 = 0) (PreH4 : p_pre_v_2 = 0),
    sll x l |--
      “ safeExec MonadLib.StateRelMonad.ATrue (StateRelMonad.ret (maketuple l1 l2))
          X_low_level_spec ” && emp)

noncomputable def split_while_which_implies_wit_2 : Prop :=
  (forall (X_low_level_spec : (List Int × List Int) -> Unit -> Prop)
      (x_data : Int) (l_new l2 l1 l : List Int)
      (p p_v p_v_next x q q_v : Int)
      (PreH1 : safeExec MonadLib.StateRelMonad.ATrue (split_rec_rel l l1 l2) X_low_level_spec)
      (PreH2 : l = x_data :: l_new) (PreH3 : p_v ≠ 0),
    (p # PTR |-> (p_v)) **
        ((&((p_v # struct "list") ->ₛ "data")) # INT |-> (x_data)) **
        ((&((p_v # struct "list") ->ₛ "next")) # PTR |-> (p_v_next)) **
        sll p_v_next l1 ** sll x l_new **
        (q # PTR |-> (q_v)) ** sll q_v l2 |--
      “ safeExec MonadLib.StateRelMonad.ATrue
          (r <- split_rec_rel l_new l2 (x_data :: l1) ;; reversepair r)
          X_low_level_spec ” &&
      (p # PTR |-> (p_v)) ** sll p_v (x_data :: l1) **
      sll x l_new ** (q # PTR |-> (q_v)) ** sll q_v l2) ∨
  (forall (X_low_level_spec : (List Int × List Int) -> Unit -> Prop)
      (x_data : Int) (l_new l2 l1 l : List Int) (p_v : Int)
      (PreH1 : safeExec MonadLib.StateRelMonad.ATrue (split_rec_rel l l1 l2) X_low_level_spec)
      (PreH2 : l = x_data :: l_new) (PreH3 : p_v ≠ 0),
    TT && emp |--
      “ safeExec MonadLib.StateRelMonad.ATrue
          (r <- split_rec_rel l_new l2 (x_data :: l1) ;; reversepair r)
          X_low_level_spec ” && emp)

noncomputable def split_while_which_implies_wit_4 : Prop :=
  (forall (X_low_level_spec : (List Int × List Int) -> Unit -> Prop)
      (x_data2 x_data : Int) (l_new l2 l1 l : List Int)
      (q q_v q_v_next x p p_v : Int)
      (PreH1 : safeExec MonadLib.StateRelMonad.ATrue
        (r <- split_rec_rel l l2 (x_data :: l1) ;; reversepair r)
        X_low_level_spec)
      (PreH2 : l = x_data2 :: l_new) (PreH3 : q_v ≠ 0),
    (q # PTR |-> (q_v)) **
        ((&((q_v # struct "list") ->ₛ "data")) # INT |-> (x_data2)) **
        ((&((q_v # struct "list") ->ₛ "next")) # PTR |-> (q_v_next)) **
        sll q_v_next l2 ** sll x l_new **
        (p # PTR |-> (p_v)) ** sll p_v (x_data :: l1) |--
      “ safeExec MonadLib.StateRelMonad.ATrue
          (split_rec_rel l_new (x_data :: l1) (x_data2 :: l2))
          X_low_level_spec ” &&
      (p # PTR |-> (p_v)) ** sll p_v (x_data :: l1) **
      (q # PTR |-> (q_v)) ** sll q_v (x_data2 :: l2) **
      sll x l_new) ∨
  (forall (X_low_level_spec : (List Int × List Int) -> Unit -> Prop)
      (x_data2 x_data : Int) (l_new l2 l1 l : List Int) (q_v : Int)
      (PreH1 : safeExec MonadLib.StateRelMonad.ATrue
        (r <- split_rec_rel l l2 (x_data :: l1) ;; reversepair r)
        X_low_level_spec)
      (PreH2 : l = x_data2 :: l_new) (PreH3 : q_v ≠ 0),
    TT && emp |--
      “ safeExec MonadLib.StateRelMonad.ATrue
          (split_rec_rel l_new (x_data :: l1) (x_data2 :: l2))
          X_low_level_spec ” && emp)

end SimpleC.EE.sll_split_while_goal
