theory string_strategy_proof
  imports string_strategy_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: string_strategy_goal.string_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_string_strategy1 [string_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.string_strategy1"
  proof -
  have package: "P \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join P
      (DerivedNamesSig.wand FunAssertion.SL.join Q Q)" for P Q
  proof
    fix m assume P: "m \<in> P"
    obtain u where U: "FunAssertion.SL.is_unit u"
      and J: "FunAssertion.SL.join m u m"
      using FunAssertion.SL.unit_join[THEN spec, of m] by blast
    have W: "u \<in> DerivedNamesSig.wand FunAssertion.SL.join Q Q"
      unfolding DerivedNamesSig.wand_def
      using U FunAssertion.SL.unit_spec FunAssertion.SL.join_comm by blast
    show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
      (DerivedNamesSig.wand FunAssertion.SL.join Q Q)"
      unfolding DerivedNamesSig.sepcon_def using P J W by blast
  qed
  show ?thesis
    unfolding Stdlib_StringLib.store_string_def
      DerivedNamesSig.derivable1_def
      Stdlib_StringLib.c_string_def StringLibSig.c_string_def
      Stdlib_StringLib.string_length_def StringLibSig.string_length_def Zlength_def
    using package unfolding subset_iff by blast
qed

lemma proof_of_string_strategy2 [string_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.string_strategy2"
  proof -
  have package: "P \<subseteq> DerivedNamesSig.sepcon FunAssertion.SL.join P
      (DerivedNamesSig.allp (\<lambda>x. DerivedNamesSig.allp (\<lambda>y.
        DerivedNamesSig.wand FunAssertion.SL.join (Q x y) (Q x y))))" for P Q
  proof
    fix m assume P: "m \<in> P"
    obtain u where U: "FunAssertion.SL.is_unit u"
      and J: "FunAssertion.SL.join m u m"
      using FunAssertion.SL.unit_join[THEN spec, of m] by blast
    have W: "u \<in> DerivedNamesSig.allp (\<lambda>x. DerivedNamesSig.allp (\<lambda>y.
        DerivedNamesSig.wand FunAssertion.SL.join (Q x y) (Q x y)))"
      unfolding DerivedNamesSig.allp_def DerivedNamesSig.wand_def
      using U FunAssertion.SL.unit_spec FunAssertion.SL.join_comm by blast
    show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join P
      (DerivedNamesSig.allp (\<lambda>x. DerivedNamesSig.allp (\<lambda>y.
        DerivedNamesSig.wand FunAssertion.SL.join (Q x y) (Q x y))))"
      unfolding DerivedNamesSig.sepcon_def using P J W by blast
  qed
  show ?thesis
    unfolding Stdlib_StringLib.store_string_def
      DerivedNamesSig.derivable1_def
      Stdlib_StringLib.c_string_def StringLibSig.c_string_def
      Stdlib_StringLib.string_length_def StringLibSig.string_length_def Zlength_def
    by (rule package[unfolded subset_iff])
qed

end

end
