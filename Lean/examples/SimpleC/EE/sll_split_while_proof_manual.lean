import SimpleC.EE.sll_split_while_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace SimpleC.EE.sll_split_while_proof_manual

open MonadLib
open MonadLib.StateRelMonad
open MonadLib.Examples.mergesort
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open SimpleC.EE
open SimpleC.EE.sll_merge_rel_lib
open SimpleC.EE.sll_split_while_goal
open scoped SimpleC.SL.SAC

local instance sll_split_while_proof_manualSacContext : SacContext :=
  ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

theorem proof_of_split_while_entail_wit_2_2 :
    split_while_entail_wit_2_2 := by
  pre_process
  sepcon_lift (sll x_next l1_new)
  subst x_next
  sep_apply (sll_zero 0 l1_new rfl)
  Intros
  subst_vars
  Exists q_v_2 x ([] : List Int) (x_data :: l1_2) l2_2
  rw [sll.eq_1]
  entailer!
  sep_apply (SimpleC.SL.StoreAux.StoreLibSig.store_bytes_Z_undef_store_bytes
    naive_C_Rules.Endian naive_C_Rules &("t") 4 0)
  entailer!
  unfold split_rec_rel at PreH2 ⊢
  rw [StateRelMonad.program_eq_of_equiv
    (split_rec_rel_unfold (([] : List Int), l2_2, x_data :: l1_2))] at PreH2
  rw [StateRelMonad.program_eq_of_equiv
    (split_rec_rel_unfold (([] : List Int), x_data :: l1_2, l2_2))]
  simp only [split_rec_rel_f] at PreH2 ⊢
  state_prog_nf in PreH2
  change safeExec MonadLib.StateRelMonad.ATrue
    (MonadLib.ret (x_data :: l1_2, l2_2)) X_low_level_spec at PreH2
  entailer!

theorem proof_of_split_while_return_wit_1 : split_while_return_wit_1 := by
  pre_process
  Exists q_v p_v l1 l2
  sep_apply (sll_zero x l PreH1)
  Intros
  entailer!
  subst_vars
  apply highstependret_derive (P' := fun _ => MonadLib.StateRelMonad.ATrue)
  exact split_rec_rel_eval_xnil l1 l2 MonadLib.StateRelMonad.ATrue
  exact PreH2

theorem proof_of_split_while_which_implies_wit_2 :
    split_while_which_implies_wit_2 := by
  pre_process
  entailer!
  · sep_apply (sllseg_len1 p_v x_data p_v_next PreH3)
    sep_apply sllseg_sll
    simp only [List.cons_append]
    exact SacContext.rules.toContext.derivable1_refl _
  · subst l
    exact split_rel_eval_xnotnil x_data l_new l1 l2 MonadLib.StateRelMonad.ATrue
      X_low_level_spec PreH1

theorem proof_of_split_while_which_implies_wit_4 :
    split_while_which_implies_wit_4 := by
  pre_process
  entailer!
  · sep_apply (sllseg_len1 q_v x_data2 q_v_next PreH3)
    sep_apply sllseg_sll
    simp only [List.cons_append]
    exact SacContext.rules.toContext.derivable1_refl _
  · subst l
    unfold split_rec_rel at PreH1
    rw [StateRelMonad.program_eq_of_equiv
      (split_rec_rel_unfold (x_data2 :: l_new, l2, x_data :: l1))] at PreH1
    simp only [split_rec_rel_f] at PreH1
    change safeExec MonadLib.StateRelMonad.ATrue
      (StateRelMonad.bind
        (StateRelMonad.bind
          (split_rec_rel' (l_new, x_data :: l1, x_data2 :: l2)) reversepair)
        reversepair) X_low_level_spec at PreH1
    state_prog_nf in PreH1
    have hreverse :
        (fun p : List Int × List Int =>
          StateRelMonad.bind (reversepair p) reversepair) =
        (fun p => StateRelMonad.ret p) := by
      funext pair
      exact StateRelMonad.program_eq_of_equiv
        (bind_2_reversepair_equiv_Id pair)
    rw [hreverse] at PreH1
    state_prog_nf in PreH1
    exact PreH1

end SimpleC.EE.sll_split_while_proof_manual
