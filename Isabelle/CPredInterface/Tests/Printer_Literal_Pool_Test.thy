theory Printer_Literal_Pool_Test
  imports "SimpleC_Printer_Interface.Printer_String_Instances"
begin

context Snaive_C_Rules32
begin

lemma snaive32_decode: "n_bytes_to_Z 2 [1, 2] = 513"
  by (simp add: n_bytes_to_Z_def CArch.LittleEndian.n_bytes_to_Z.simps numeral_eq_Suc)

lemma snaive32_encode: "Z_to_n_bytes 258 2 = [2, 1]"
  by (simp add: Z_to_n_bytes_def CArch.LittleEndian.Z_to_n_bytes.simps numeral_eq_Suc)

end

context Snaive_C_Rules64
begin

lemma snaive64_decode: "n_bytes_to_Z 2 [1, 2] = 513"
  by (simp add: n_bytes_to_Z_def CArch.LittleEndian.n_bytes_to_Z.simps numeral_eq_Suc)

lemma snaive64_encode: "Z_to_n_bytes 258 2 = [2, 1]"
  by (simp add: Z_to_n_bytes_def CArch.LittleEndian.Z_to_n_bytes.simps numeral_eq_Suc)

end

ML \<open>
  fun check_endian locale endian =
    let
      val ctxt = Named_Target.init [] locale @{theory};
      fun check operation =
        let
          val actual = Syntax.read_term ctxt operation;
          val equation = Proof_Context.get_thm ctxt (operation ^ "_def");
          val expanded = Simplifier.rewrite (ctxt addsimps [equation])
              (Thm.cterm_of ctxt actual)
            |> Thm.rhs_of |> Thm.term_of |> Envir.beta_eta_contract;
          val expected = Syntax.read_term ctxt (endian ^ "." ^ operation);
        in if expanded aconv expected then ()
          else error ("Wrong endian binding: " ^ locale ^ "." ^ operation)
        end;
    in List.app check ["bytes_eqm", "n_bytes_to_Z", "Z_to_n_bytes",
      "merge_n_bytes", "merge_short", "merge_int", "merge_int64"] end;
  val _ = List.app (fn name => check_endian name "CArch.LittleEndian")
    [@{locale Snaive_C_Rules}, @{locale Snaive_C_Rules32}, @{locale Snaive_C_Rules64},
     @{locale QCP32LE_Operations}, @{locale QCP64LE_Operations}];
  val _ = List.app (fn name => check_endian name "CArch.BigEndian")
    [@{locale naive_C_Rules32}, @{locale naive_C_Rules64},
     @{locale QCP32BE_Operations}, @{locale QCP64BE_Operations}];
\<close>

text \<open>Literal-pool transfer keeps the same operations and all five source laws.
  Only the selected endian interface changes; no pool implementation is chosen.\<close>

ML \<open>
  val (lhs, rhs) = Logic.dest_equals (Thm.prop_of @{thm StringLibSig_Internal_axioms_def});
  val (_, args) = strip_comb lhs;
  fun fields (Const (@{const_name HOL.conj}, _) $ x $ y) = fields x @ fields y
    | fields term = [term];
  val _ = if length args = 11 andalso
      fastype_of rhs = HOLogic.boolT andalso length (fields rhs) = 5 then ()
    else error "The literal-pool contract has unexpected parameters or laws";
  val _ = List.app (fn name =>
    let val ctxt = Named_Target.init [] name @{theory}
    in if null (Locale.params_of @{theory} name) andalso
        null (Assumption.all_assms_of ctxt) then ()
      else error ("Fixed literal-pool interface exposes parameters or laws: " ^ name)
    end)
    [@{locale CRules32}, @{locale CRules64}, @{locale naiver_C_Rules32}, @{locale naiver_C_Rules64}, @{locale Snaive_C_Rules32}, @{locale Snaive_C_Rules64},
     @{locale naive_C_Rules32}, @{locale naive_C_Rules64},
     @{locale QCP32BE_String_Operations}, @{locale QCP32LE_String_Operations},
     @{locale QCP64BE_String_Operations}, @{locale QCP64LE_String_Operations},
     @{locale QCP32BE_String_Rules}, @{locale QCP32LE_String_Rules},
     @{locale QCP64BE_String_Rules}, @{locale QCP64LE_String_Rules}];
  fun pool_name locale operation =
    let
      val ctxt = Named_Target.init [] locale @{theory};
      val term = Syntax.read_term ctxt operation |> Envir.beta_eta_contract;
    in case term of Const (name, _) => name
      | _ => error "A fixed literal-pool operation has extra arguments"
    end;
  val _ = List.app (fn (be, le, pool, missing) =>
    if pool_name be "GlobalStrings" = pool andalso
       pool_name le "GlobalStrings" = pool andalso
       pool_name be "GlobalStrings_missing" = missing andalso
       pool_name le "GlobalStrings_missing" = missing then ()
    else error "BE and LE do not select the same source literal pool")
    [(@{locale QCP32BE_String_Operations}, @{locale QCP32LE_String_Operations},
      @{const_name SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings},
      @{const_name SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings_missing}),
     (@{locale QCP64BE_String_Operations}, @{locale QCP64LE_String_Operations},
      @{const_name SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings},
      @{const_name SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings_missing})];
  val _ = if @{const_name SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings} <>
      @{const_name SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings}
    then () else error "Architecture-specific source pool identities were merged";
  val pool_axioms = Theory.all_axioms_of @{theory}
    |> filter (fn (name, _) => String.isSuffix ".literal_pool_contract" name);
  val _ = if length pool_axioms = 8 then ()
    else error "Unexpected additional literal-pool axiom";
  val _ = if Thm.prop_of @{thm SimpleCSeparationLogic.CRules32.literal_pool_contract} =
      @{prop "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
        Assertion.SL.join Assertion.SL.is_unit Assertion.SL.mstore
        CNotation.sizeof_struct_type CNotation.sizeof_union_type
        CNotation.sizeof_enum_type CNotation.sizeof_alias_type
        SimpleCSeparationLogic.CRules32.GlobalStrings
        SimpleCSeparationLogic.CRules32.GlobalStrings_missing"}
    then () else error "CRules32 selects the wrong literal-pool instance";
  val _ = if Thm.prop_of @{thm SimpleCSeparationLogic.CRules64.literal_pool_contract} =
      @{prop "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
        Assertion.SL.join Assertion.SL.is_unit Assertion.SL.mstore
        CNotation.sizeof_struct_type CNotation.sizeof_union_type
        CNotation.sizeof_enum_type CNotation.sizeof_alias_type
        SimpleCSeparationLogic.CRules64.GlobalStrings
        SimpleCSeparationLogic.CRules64.GlobalStrings_missing"}
    then () else error "CRules64 selects the wrong literal-pool instance";
  val _ = if Thm.prop_of @{thm SimpleCSeparationLogic.naiver_C_Rules32.literal_pool_contract} =
      @{prop "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
        ConAssertion.naive_CSL.join ConAssertion.naive_CSL.is_unit ConAssertion.naive_CSL.mstore
        CNotation.sizeof_struct_type CNotation.sizeof_union_type
        CNotation.sizeof_enum_type CNotation.sizeof_alias_type
        SimpleCSeparationLogic.naiver_C_Rules32.GlobalStrings
        SimpleCSeparationLogic.naiver_C_Rules32.GlobalStrings_missing"}
    then () else error "naiver_C_Rules32 selects the wrong literal-pool instance";
  val _ = if Thm.prop_of @{thm SimpleCSeparationLogic.naiver_C_Rules64.literal_pool_contract} =
      @{prop "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
        ConAssertion.naive_CSL.join ConAssertion.naive_CSL.is_unit ConAssertion.naive_CSL.mstore
        CNotation.sizeof_struct_type CNotation.sizeof_union_type
        CNotation.sizeof_enum_type CNotation.sizeof_alias_type
        SimpleCSeparationLogic.naiver_C_Rules64.GlobalStrings
        SimpleCSeparationLogic.naiver_C_Rules64.GlobalStrings_missing"}
    then () else error "naiver_C_Rules64 selects the wrong literal-pool instance";
  val _ = if Thm.prop_of @{thm SimpleCSeparationLogic.Snaive_C_Rules32.literal_pool_contract} =
      @{prop "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
        FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
        CNotation.sizeof_struct_type CNotation.sizeof_union_type
        CNotation.sizeof_enum_type CNotation.sizeof_alias_type
        SimpleCSeparationLogic.Snaive_C_Rules32.GlobalStrings
        SimpleCSeparationLogic.Snaive_C_Rules32.GlobalStrings_missing"}
    then () else error "Snaive_C_Rules32 selects the wrong literal-pool instance";
  val _ = if Thm.prop_of @{thm SimpleCSeparationLogic.Snaive_C_Rules64.literal_pool_contract} =
      @{prop "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
        FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
        CNotation.sizeof_struct_type CNotation.sizeof_union_type
        CNotation.sizeof_enum_type CNotation.sizeof_alias_type
        SimpleCSeparationLogic.Snaive_C_Rules64.GlobalStrings
        SimpleCSeparationLogic.Snaive_C_Rules64.GlobalStrings_missing"}
    then () else error "Snaive_C_Rules64 selects the wrong literal-pool instance";
  val pool_heads = map (fn (_, prop) =>
    let val (_, args) = strip_comb (HOLogic.dest_Trueprop prop)
    in List.drop (args, 9) end) pool_axioms;
  val _ = if length (distinct (op =) (maps I pool_heads)) = 16 then ()
    else error "Source module literal-pool identities were merged";
  val _ = if Thm.prop_of @{thm SimpleCSeparationLogic.naive_C_Rules32.literal_pool_contract} =
      @{prop "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
        FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
        CNotation.sizeof_struct_type CNotation.sizeof_union_type
        CNotation.sizeof_enum_type CNotation.sizeof_alias_type
        SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings
        SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings_missing"}
    then () else error "The 32-bit pool contract uses the wrong instance";
  val _ = if Thm.prop_of @{thm SimpleCSeparationLogic.naive_C_Rules64.literal_pool_contract} =
      @{prop "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
        FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
        CNotation.sizeof_struct_type CNotation.sizeof_union_type
        CNotation.sizeof_enum_type CNotation.sizeof_alias_type
        SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings
        SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings_missing"}
    then () else error "The 64-bit pool contract uses the wrong instance";
\<close>

context
  fixes pool :: "(string \<Rightarrow> addr) \<Rightarrow> FunAssertion.SL.model set"
    and missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> FunAssertion.SL.model set"
begin

lemma literal_pool_32_be_to_le:
  assumes source: "StringLibSig_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
    CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64
    CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv pool missing"
  shows "StringLibSig_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
    CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64
    CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv pool missing"
proof -
  have own: "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
      FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
      CNotation.sizeof_struct_type CNotation.sizeof_union_type
      CNotation.sizeof_enum_type CNotation.sizeof_alias_type pool missing"
    using source unfolding StringLibSig_Internal_def by blast
  interpret target: QCP32LE_Rules by unfold_locales
  show ?thesis using own
    by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)
qed

lemma literal_pool_32_le_to_be:
  assumes source: "StringLibSig_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
    CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64
    CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv pool missing"
  shows "StringLibSig_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
    CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64
    CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv pool missing"
proof -
  have own: "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
      FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
      CNotation.sizeof_struct_type CNotation.sizeof_union_type
      CNotation.sizeof_enum_type CNotation.sizeof_alias_type pool missing"
    using source unfolding StringLibSig_Internal_def by blast
  interpret target: QCP32BE_Rules by unfold_locales
  show ?thesis using own
    by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)
qed

lemma literal_pool_64_be_to_le:
  assumes source: "StringLibSig_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
    CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64
    CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv pool missing"
  shows "StringLibSig_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
    CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64
    CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv pool missing"
proof -
  have own: "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
      FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
      CNotation.sizeof_struct_type CNotation.sizeof_union_type
      CNotation.sizeof_enum_type CNotation.sizeof_alias_type pool missing"
    using source unfolding StringLibSig_Internal_def by blast
  interpret target: QCP64LE_Rules by unfold_locales
  show ?thesis using own
    by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)
qed

lemma literal_pool_64_le_to_be:
  assumes source: "StringLibSig_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
    CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64
    CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv pool missing"
  shows "StringLibSig_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
    CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64
    CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv pool missing"
proof -
  have own: "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
      FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
      CNotation.sizeof_struct_type CNotation.sizeof_union_type
      CNotation.sizeof_enum_type CNotation.sizeof_alias_type pool missing"
    using source unfolding StringLibSig_Internal_def by blast
  interpret target: QCP64BE_Rules by unfold_locales
  show ?thesis using own
    by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)
qed

end

ML \<open>
  val _ = List.app (fn th =>
    if null (Thm_Deps.all_oracles [th]) then ()
    else error "Literal-pool transfer depends on an oracle")
    @{thms literal_pool_32_be_to_le literal_pool_32_le_to_be
      literal_pool_64_be_to_le literal_pool_64_le_to_be};
\<close>

end

