theory Rule_Assembly_Test
  imports SimpleCSeparationLogic "NestedCriticalSTS_Review.NestedCriticalSTS"
begin

lemma equality_marker_is_only_true: "should_be_equal (0::int) 1"
  by (simp add: should_be_equal_def)

text \<open>These interpretations prove that the actual memory/Arch/Endian
assemblies satisfy their inherited interfaces. The address model is deliberately
degenerate, and the literal families empty: this is satisfiability, not a C ABI.\<close>
interpretation source_memory: Assertion.SL by unfold_locales

interpretation diagnostic32: CRules32_Internal
  "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 1"
  "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic64: CRules64_Internal
  "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 1"
  "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic_naive32: naive_C_Rules32_Internal
  "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 1"
  "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic_naive64: naive_C_Rules64_Internal
  "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 1"
  "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic_snaive32: Snaive_C_Rules32_Internal
  "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 1"
  "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic_snaive64: Snaive_C_Rules64_Internal
  "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 0" "\<lambda>_. 1"
  "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)


end
