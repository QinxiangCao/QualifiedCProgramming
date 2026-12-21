theory PredRulesSig
  imports "../StoreAux"
begin

text \<open>The reusable predicate base shares one separation-logic/storage
  model. StoreLibSig_Internal already inherits its logic, architecture and
  endian assumptions. Program CEnv is deliberately not a parameter here.\<close>

locale CStoreRulesSig = StoreLibSig_Internal

text \<open>The 32-bit bound uses the memory architecture, never a program's
  CEnv. Endian operations remain generic because none of these bounds reads a
  byte value. Concrete 32-bit Rules satisfy these geometry equations.\<close>

locale CStoreRules32Sig = CStoreRulesSig +
  assumes pointer_size_32: "arch_ptr_size = 4"
    and pointer_align_32: "arch_ptr_align = 4"
    and address_max_32: "arch_addr_max_unsigned = Int.max_unsigned"
begin

lemma store_ptr_align4_32: "store_ptr x v |-- store_align4_n 1"
  by (rule store_ptr_align4; simp add: ptr_size_def ptr_align_def pointer_size_32 pointer_align_32)

end

end
