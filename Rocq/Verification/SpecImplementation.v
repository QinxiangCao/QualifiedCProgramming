From Stdlib Require Import String.
From SimpleC.SL Require Import FunAssertion CNotation.

(* Keys distinguish contracts even when their C signatures coincide.
   S is the selected Rules.Spec signature, not a hard-wired memory model. *)
Class SpecImplementation (env : CNotation.CEnv) (fn contract : string) (S : Type) := {
  implementation_spec : S
}.
Arguments implementation_spec {env fn contract S} _.

(* Lift the ordinary pre/post VC to semantic refinement. Existential
   witnesses are chosen inside the precondition, not once for every call. *)
Module SpecBridge (Import R : FunAssertion.SL).
  Lemma strengthen {A} (P P' : Assertion) c (Q : A -> Assertion) st :
    derivable1 P P' -> HoareExpr P' c Q st -> HoareExpr P c Q st.
  Proof.
    intros H. apply (HoareExpr_mono _ _ H c c eq_refl Q Q).
    intros r. reflexivity.
  Qed.

  Lemma choose {A B} (P : B -> Assertion) c (Q : A -> Assertion) st :
    (forall b, HoareExpr (P b) c Q st) -> HoareExpr (exp P) c Q st.
  Proof. exact (proj2 (HoareExpr_exists P Q c) st). Qed.

  Lemma discharge {A} (P : Assertion) c (Q Q' : A -> Assertion) st :
    HoareExpr P c Q st ->
    HoareExpr (sepcon P (allp A (fun r => wand (Q r) (Q' r)))) c Q' st.
  Proof.
    intro H.
    refine (HoareExpr_mono _ _ _ c c eq_refl _ Q' _ st
              (frame_rule_sound c P Q _ st H)).
    - reflexivity.
    - intro r. rewrite derivable1_sepcon_comm.
      rewrite derivable1s_wand_sepcon_adjoint.
      apply (derivable1s_allp_l _ _ _ r). reflexivity.
  Qed.
End SpecBridge.
