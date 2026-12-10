theory ExtensionTactic
  imports
    "./TheoryOfJudgement"
    "../../lib/register_typeclass"
  keywords "pose_registered" :: prf_decl
    and "register_conversion" :: thy_decl
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/ProofTheory/ExtensionTactic.v
  Rocq SHA-256: 9EE4DA54AD72D9EB3E2DACAA7A5D067A75410E56D2E1FD4A32BCDDEB56A7B213
  Lean: Lean/unifysl/Unifysl/MinimumLogic/ProofTheory/ExtensionTactic.lean
  Lean SHA-256: 3668FED4211CE85B9B16B9C8A688323879F0880A8F8F165EE972809727C67C09

  Rocq uses empty inductives as heterogeneous registry tags.  HOL types are
  nonempty, so singleton datatypes are used only as tags; actual proof values
  remain checked Isabelle theorems in a registry keyed by category and index.
  Named-theorem collections are derived inspection views, not lookup order.
\<close>

datatype (plugins del: "quickcheck") P2D_reg = P2D_reg_token
datatype (plugins del: "quickcheck") D2P_reg = D2P_reg_token
datatype (plugins del: "quickcheck") P2D1_reg = P2D1_reg_token
datatype (plugins del: "quickcheck") P2E_reg = P2E_reg_token
datatype (plugins del: "quickcheck") D12P_reg = D12P_reg_token
datatype (plugins del: "quickcheck") D12E_reg = D12E_reg_token

record ProofRegistration =
  registration_local_name :: string
  registration_theorem_name :: string

named_theorems P2D_instances
named_theorems D2P_instances
named_theorems P2D1_instances
named_theorems P2E_instances
named_theorems D12P_instances
named_theorems D12E_instances



text \<open>Registration indices, local names and actual theorems are bound
  together by register_conversion. Methods add proved facts; pose_registered
  retains a named fact in the surrounding Isar proof context.\<close>

definition AddSequentCalculus :: unit where "AddSequentCalculus = ()"
definition AddAxiomatizationFromSequentCalculus :: unit where
  "AddAxiomatizationFromSequentCalculus = ()"
definition AddAxiomatizationFromDeduction :: unit where
  "AddAxiomatizationFromDeduction = ()"
definition AddAxiomatization :: unit where "AddAxiomatization = ()"
definition AddDeduction :: unit where "AddDeduction = ()"
definition AddEquiv :: unit where "AddEquiv = ()"

ML_file "proof_registry.ML"

ML \<open>
local
  val operands = Scan.option (Args.term -- Args.term);
  fun indexed binding kind = Method.setup binding
    (Scan.lift Parse.nat >> Unifysl_Proof_Registry.indexed_method kind)
    "insert the proved conversion at its registered index; preserve the goal";
  fun add binding family = Method.setup binding
    (operands >> Unifysl_Proof_Registry.add_method family)
    "construct the selected conversion and visit consecutive registered indices";
in
  val _ = Theory.setup (
    indexed @{binding pose_proof_P2D_instance} @{term P2D_reg_token} #>
    indexed @{binding pose_proof_D2P_instance} @{term D2P_reg_token} #>
    indexed @{binding pose_proof_P2D1_instance} @{term P2D1_reg_token} #>
    indexed @{binding pose_proof_P2E_instance} @{term P2E_reg_token} #>
    indexed @{binding pose_proof_D12P_instance} @{term D12P_reg_token} #>
    add @{binding AddSequentCalculus} "P2D" #>
    add @{binding AddAxiomatizationFromSequentCalculus} "D2P" #>
    add @{binding AddAxiomatizationFromDeduction} "D12P" #>
    add @{binding AddAxiomatization} "AUTO" #>
    add @{binding AddDeduction} "P2D1" #>
    add @{binding AddEquiv} "P2E");
end
\<close>

register_conversion reg_Axiomatization2SequentCalculus_GammaPD P2D_reg_token 0 SC Axiomatization2SequentCalculus_GammaPD

register_conversion reg_Axiomatization2SequentCalculus_bSC P2D_reg_token 1 bSC Axiomatization2SequentCalculus_bSC

register_conversion reg_Axiomatization2SequentCalculus_fwSC P2D_reg_token 2 fwSC Axiomatization2SequentCalculus_fwSC

register_conversion reg_Axiomatization2SequentCalculus_minSC P2D_reg_token 3 minSC Axiomatization2SequentCalculus_minSC

register_conversion reg_SequentCalculus2Axiomatization_GammaDP D2P_reg_token 0 AX SequentCalculus2Axiomatization_GammaDP

register_conversion reg_SequentCalculus2Axiomatization_minAX D2P_reg_token 1 minAX SequentCalculus2Axiomatization_minAX

register_conversion reg_Axiomatization2Deduction_bD P2D1_reg_token 0 BD Axiomatization2Deduction_bD

register_conversion reg_Axiomatization2Equiv_bE P2E_reg_token 0 bE Axiomatization2Equiv_bE

end
