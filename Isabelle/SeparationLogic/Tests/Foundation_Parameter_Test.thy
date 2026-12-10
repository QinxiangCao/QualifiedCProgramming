theory Foundation_Parameter_Test imports "SimpleC_SL.CNotation" begin

text \<open>Source Parameter types. Vector indices are separately discharged by
  the CArch completeness and source-contract tests, not forgotten here.\<close>

ML \<open>
  val thy = @{theory};
  fun check locale expected =
    let val params = map (fn ((n,T),_) => (n,T)) (Locale.params_of thy locale)
    in List.app (fn (n,T) =>
      if AList.lookup (op =) params n = SOME T then ()
      else error ("Source Parameter type changed: " ^ locale ^ "." ^ n)) expected end;
  fun check_exact locale expected =
    (check locale expected;
     if length (Locale.params_of thy locale) = length expected then ()
     else error ("Extra public parameters: " ^ locale));
  val _ = check_exact @{locale CEndianSig}
    [("n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"})];
  val _ = check_exact @{locale c_size_parameters} [];
  val _ = check_exact @{locale c_layout_operations} [("ptr_size", @{typ int})];
  val _ = check_exact @{locale CNotationSig}
    [("arch_ptr_size", @{typ nat}), ("arch_ptr_align", @{typ int}),
     ("arch_addr_max_unsigned", @{typ int})];
  val _ = if Sign.the_const_type thy @{const_name CNotation.eval_addr_expr}
      = @{typ "rvalue_expr \<Rightarrow> addr"} then ()
    else error "Fixed evaluator type changed";
  val _ = check @{locale CArchSig}
    [("ptr_size", @{typ nat}), ("ptr_align", @{typ int}), ("addr_max_unsigned", @{typ int})];
  val _ = check @{locale CEndianSig_Internal}
    [("bytes_eqm", @{typ "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"}),
     ("n_bytes_to_Z", @{typ "nat \<Rightarrow> int list \<Rightarrow> int"}),
     ("Z_to_n_bytes", @{typ "int \<Rightarrow> nat \<Rightarrow> int list"}),
     ("merge_n_bytes", @{typ "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"}),
     ("merge_short", @{typ "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"}),
     ("merge_int", @{typ "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"}),
     ("merge_int64", @{typ "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"})];
  val _ = check @{locale c_size_parameters_Internal}
    [("sizeof_struct_type", @{typ "string \<Rightarrow> int"}),
     ("sizeof_union_type", @{typ "string \<Rightarrow> int"}),
     ("sizeof_enum_type", @{typ "string \<Rightarrow> int"}),
     ("sizeof_alias_type", @{typ "string \<Rightarrow> int"})];
  val _ = check @{locale c_layout_operations_Internal}
    [("eval_addr_expr", @{typ "rvalue_expr \<Rightarrow> int"}),
     ("rvalue_expr_equiv", @{typ "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"}),
     ("lvalue_expr_equiv", @{typ "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"})];
\<close>

context TestNotations_Internal
begin
lemma source_test_module_architecture: "sizeof_front_end_type FET_ptr = 4"
  by (simp add: c_layout_operations_Internal.sizeof_front_end_type_def
    c_size_parameters_Internal.sizeof_front_end_type_of_ptr_size.simps Arch32.ptr_size_def)
end

end
