theory Printer_Function_Profile_Test
  imports SimpleC_Printer_Interface.IsabellePrinterPrelude
begin

ML \<open>
  val _ = List.app (fn name =>
    let
      val ctxt = Named_Target.init [] name @{theory};
    in
      if null (Locale.params_of @{theory} name) andalso
         null (Assumption.all_assms_of ctxt) then ()
      else error ("Fixed printer profile exposes parameters or assumptions: " ^ name)
    end)
    [@{locale QCP32BE_Operations}, @{locale QCP32BE_Rules},
     @{locale QCP64BE_Operations}, @{locale QCP64BE_Rules},
     @{locale QCP32LE_Operations}, @{locale QCP32LE_Rules},
     @{locale QCP64LE_Operations}, @{locale QCP64LE_Rules}];
structure Printer_Function_Profile_Test =
struct
  fun check ctxt expected_endian =
    let
      val store = Syntax.read_term ctxt "store_int" |> Envir.beta_eta_contract;
      val names = Term.add_const_names store [];
      val endian_names = Term.add_const_names expected_endian [];
      val _ = if member (op =) names @{const_name FunAssertion.SL.mstore} then ()
        else error ("Printer profile store mismatch: " ^ ML_Syntax.print_term store);
      val _ = if forall (member (op =) names) endian_names then ()
        else error ("Printer profile endian mismatch: " ^ ML_Syntax.print_term store);
    in () end;
end
\<close>

context QCP32BE_Operations
begin
ML \<open>Printer_Function_Profile_Test.check @{context} @{term CArch.BigEndian.merge_int}\<close>
end

context QCP32LE_Operations
begin
ML \<open>Printer_Function_Profile_Test.check @{context} @{term CArch.LittleEndian.merge_int}\<close>
end

context QCP64BE_Operations
begin
ML \<open>Printer_Function_Profile_Test.check @{context} @{term CArch.BigEndian.merge_int}\<close>
end

context QCP64LE_Operations
begin
ML \<open>Printer_Function_Profile_Test.check @{context} @{term CArch.LittleEndian.merge_int}\<close>
end

lemma illegal_value_is_not_a_source_witness:
  "\<not> qcp_front_end_value_wf FET_float (FETV_Z 0)"
  "\<not> qcp_front_end_value_wf FET_int (FETV_float x)"
  "qcp_front_end_value_wf FET_bool (FETV_Z 17)"
  by simp_all

lemma restricted_universal_does_not_require_illegal_values:
  "{st::unit. \<forall>v. st \<in> qcp_guard_all (qcp_front_end_value_wf ty v) UNIV} = UNIV"
  by auto

lemma restricted_existential_rejects_wrong_label:
  "qcp_guard_ex (qcp_front_end_value_wf FET_float (FETV_Z 0)) (UNIV::unit set) = {}"
  by (simp add: qcp_guard_ex_def)

end
