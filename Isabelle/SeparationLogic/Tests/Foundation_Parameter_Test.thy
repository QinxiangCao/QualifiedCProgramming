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
  val _ = check_exact @{locale CEnv} [("env", @{typ c_env})];
  val _ = if Sign.the_const_type thy @{const_name eval_addr_expr_with_env}
      = @{typ "c_env \<Rightarrow> rvalue_expr \<Rightarrow> addr"} then ()
    else error "Environment evaluator type changed";
  val _ = if Sign.the_const_type thy @{const_name sizeof_front_end_type_with_env}
      = @{typ "c_env \<Rightarrow> front_end_type \<Rightarrow> int"} then ()
    else error "Environment sizeof type changed";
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
\<close>

interpretation source_test_env: CEnv EmptyCEnv .
lemma source_test_module_architecture: "source_test_env.sizeof_front_end_type FET_ptr = 4"
  by (simp add: sizeof_front_end_type_with_env_def EmptyCEnv_def emptyCEnvOfPtrSize_def)

end
