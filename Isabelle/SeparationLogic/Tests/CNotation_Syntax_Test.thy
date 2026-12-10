theory CNotation_Syntax_Test imports "SimpleC_SL.CNotation" begin

context c_layout_operations_Internal opening simplec_c_notation
begin
lemma source_primitive_size_syntax:
  "sizeof(INT) = 4" "sizeof(BOOL) = 1" "sizeof(CHAR) = 1"
  "sizeof(INT64) = 8" "sizeof(SHORT) = 2" "sizeof(UINT) = 4"
  "sizeof(UCHAR) = 1" "sizeof(UINT64) = 8" "sizeof(INT128) = 16"
  "sizeof(UINT128) = 16" "sizeof(USHORT) = 2" "sizeof(FLOAT) = 4"
  "sizeof(DOUBLE) = 8" "sizeof(LONGDOUBLE) = 16" "sizeof(PTR) = ptr_size"
  by (simp_all add: sizeof_front_end_type_def)

lemma source_named_size_syntax:
  "sizeof(struct s) = sizeof_struct_type s"
  "sizeof(union s) = sizeof_union_type s"
  "sizeof(s) = sizeof_alias_type s"
  by (simp_all add: sizeof_front_end_type_def)
end

context c_layout_operations_Internal
begin
text \<open>An operation instance is present, but the bundle is deliberately
  not enabled. A missing instance must not mask accidental global activation.\<close>
ML \<open>
  val outside = Exn.capture (Syntax.read_term @{context}) "sizeof(BOOL)";
  val _ = case outside of Exn.Exn _ => () | Exn.Res t =>
    if Term.exists_subterm (fn Const (n,_) =>
      n = @{const_name c_layout_operations_Internal.sizeof_front_end_type} | _ => false) t
    then error "SimpleC sizeof syntax leaked outside its bundle" else ();
\<close>
end

context includes simplec_c_notation
begin
ML \<open>
  val _ = case Exn.capture (Syntax.read_term @{context}) "sizeof(BOOL)" of
    Exn.Exn _ => () | Exn.Res _ => error "sizeof accepted without an operation instance";
\<close>
end

end
