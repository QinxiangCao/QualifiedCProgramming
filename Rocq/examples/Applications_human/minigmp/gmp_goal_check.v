From SimpleC.EE.Applications_human.minigmp Require Import gmp_goal gmp_proof_auto gmp_proof_manual.

Module VC_Correctness : VC_Correct.
  Include gmp_strategy_proof.
  Include gmp_proof_auto.
  Include gmp_proof_manual.
End VC_Correctness.

From SimpleC.Verification Require Import VCPrelude SpecImplementation.
Module Bridge := SpecBridge(naive_C_Rules).

Definition checked_mpn_sub_implementation_entail_default :
  SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_sub.requires_default_from_implementation
    (CEnv := gmp_c_program.ProgramCEnv) (I := gmp_c_program_spec.Specs.mpn_sub.instance_implementation (CEnv := gmp_c_program.ProgramCEnv)) :=
  fun F st H x0 x1 args =>
  let '(p0, (p1, (p2, (p3, p4)))) := args in
  Bridge.strengthen _ _ _ _ _
    (VC_Correctness.proof_of_mpn_sub_implementation_entail_default x0 x1 p0 p1 p2 p3 p4)
    (Bridge.choose _ _ _ _ (fun w0 =>
     Bridge.choose _ _ _ _ (fun w1 =>
     Bridge.discharge _ _ _ _ _ (H w0 w1 (p0, (p1, (p2, (p3, p4)))))))).

Definition checked_mpn_sub_n_implementation_entail_default :
  SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_sub_n.requires_default_from_implementation
    (CEnv := gmp_c_program.ProgramCEnv) (I := gmp_c_program_spec.Specs.mpn_sub_n.instance_implementation (CEnv := gmp_c_program.ProgramCEnv)) :=
  fun F st H x0 x1 args =>
  let '(p0, (p1, (p2, p3))) := args in
  Bridge.strengthen _ _ _ _ _
    (VC_Correctness.proof_of_mpn_sub_n_implementation_entail_default x0 x1 p0 p1 p2 p3)
    (Bridge.choose _ _ _ _ (fun w0 =>
     Bridge.choose _ _ _ _ (fun w1 =>
     Bridge.discharge _ _ _ _ _ (H w0 w1 (p0, (p1, (p2, p3))))))).

Definition checked_mpn_add_n_implementation_entail_default :
  SimpleC.EE.Applications_human.minigmp.mini_gmp_h_program_spec.Specs.mpn_add_n.requires_default_from_implementation
    (CEnv := gmp_c_program.ProgramCEnv) (I := gmp_c_program_spec.Specs.mpn_add_n.instance_implementation (CEnv := gmp_c_program.ProgramCEnv)) :=
  fun F st H x0 x1 args =>
  let '(p0, (p1, (p2, p3))) := args in
  Bridge.strengthen _ _ _ _ _
    (VC_Correctness.proof_of_mpn_add_n_implementation_entail_default x0 x1 p0 p1 p2 p3)
    (Bridge.choose _ _ _ _ (fun w0 =>
     Bridge.choose _ _ _ _ (fun w1 =>
     Bridge.discharge _ _ _ _ _ (H w0 w1 (p0, (p1, (p2, p3))))))).
