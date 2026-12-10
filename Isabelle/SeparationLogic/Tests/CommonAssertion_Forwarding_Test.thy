theory CommonAssertion_Forwarding_Test
  imports CommonAssertion
begin

lemma base_signature_source_equation:
  "BasePredSig J store undef \<longleftrightarrow>
    ((\<forall>p v m. m \<in> store p v \<longrightarrow> m \<in> undef p) \<and>
     (\<forall>p v v'. Byte.eqm v v' \<longrightarrow>
       DerivedNamesSig.derivable1 (store p v) (store p v')) \<and>
     (\<forall>p. DerivedNamesSig.derivable1
       (DerivedNamesSig.sepcon J (undef p) (undef p)) (DerivedNamesSig.coq_prop False)))"
  unfolding BasePredSig_def DerivedNamesSig.derivable1_def
    DerivedNamesSig.sepcon_def DerivedNamesSig.coq_prop_def
  by blast

ML \<open>
  val base_slots = Locale.params_of @{theory} @{locale BasePredSig}
    |> map (fn ((name, _), _) => name);
  val _ = if base_slots = ["join", "is_unit", "mstore", "mstore_noninit"] then ()
    else error "BasePredSig operation slots changed";
\<close>

context DerivedPred_Operations_Internal
begin

lemma forwarding_arch:
  "addr_max_unsigned = arch_addr_max_unsigned"
  "ptr_size = arch_ptr_size"
  "ptr_align = arch_ptr_align"
  "ptr_size_Z = CArch_Operations.ptr_size_Z arch_ptr_size"
  "ptr_width_Z = CArch_Operations.ptr_width_Z arch_ptr_size"
  "aligned a x = CArch_Operations.aligned a x"
  by (simp_all only: forwarding_defs)

lemma forwarding_endian:
  "bytes_eqm = endian_bytes_eqm"
  "n_bytes_to_Z = endian_n_bytes_to_Z"
  "Z_to_n_bytes = endian_Z_to_n_bytes"
  "merge_n_bytes = endian_merge_n_bytes"
  "merge_short = endian_merge_short"
  "merge_int = endian_merge_int"
  "merge_int64 = endian_merge_int64"
  by (simp_all only: forwarding_defs)

lemma forwarding_ranges:
  "valid_addr_range p len = CArch_Operations.valid_addr_range arch_addr_max_unsigned p len"
  "valid_object p len alignment = CArch_Operations.valid_object arch_addr_max_unsigned p len alignment"
  "valid_ptr_value v \<longleftrightarrow> 0 \<le> v \<and> v \<le> addr_max_unsigned"
  by (simp_all only: valid_addr_range_def valid_object_def valid_ptr_value_def)

lemma signed_store_source_order:
  "store_short x v = andp (coq_prop (isvalidptr_short x \<and> v \<le> 32767 \<and> -32768 \<le> v)) (store_2byte x v)"
  "store_int x v = andp (coq_prop (isvalidptr_int x \<and> v \<le> Int.max_signed \<and> Int.min_signed \<le> v)) (store_4byte x v)"
  "store_int64 x v = andp (coq_prop (isvalidptr_int64 x \<and> v \<le> Int64.max_signed \<and> Int64.min_signed \<le> v)) (store_8byte x v)"
  "store_int128 x v = andp (coq_prop (isvalidptr_int128 x \<and> v \<le> Int128.max_signed \<and> Int128.min_signed \<le> v)) (store_16byte x v)"
  by (rule store_short_def, rule store_int_def, rule store_int64_def, rule store_int128_def)

end

context SimpleC_Store_Operations
begin

lemma char_store_source_order:
  "store_char x v = andp (coq_prop (isvalidptr_char x \<and> v \<le> Byte.max_signed \<and> Byte.min_signed \<le> v)) (store_byte x v)"
  by (rule store_char_def)

lemma validity_forms:
  "isvalidptr_char x \<longleftrightarrow> 0 \<le> x \<and> x \<le> addr_max_unsigned"
  "isvalidptr_short x \<longleftrightarrow> 0 \<le> x \<and> x+1 \<le> addr_max_unsigned \<and> aligned_2 x"
  "isvalidptr_int x \<longleftrightarrow> 0 \<le> x \<and> x+3 \<le> addr_max_unsigned \<and> aligned_4 x"
  "isvalidptr_int64 x \<longleftrightarrow> 0 \<le> x \<and> x+7 \<le> addr_max_unsigned \<and> aligned_4 x"
  "isvalidptr_int128 x \<longleftrightarrow> 0 \<le> x \<and> x+15 \<le> addr_max_unsigned \<and> aligned_4 x"
  "isvalidptr_float x \<longleftrightarrow> 0 \<le> x \<and> x+3 \<le> addr_max_unsigned \<and> aligned_4 x"
  "isvalidptr_double x \<longleftrightarrow> 0 \<le> x \<and> x+7 \<le> addr_max_unsigned \<and> aligned_8 x"
  "isvalidptr_long_double x \<longleftrightarrow> 0 \<le> x \<and> x+15 \<le> addr_max_unsigned \<and> aligned_8 x"
  by (simp_all only: isvalidptr_char_def isvalidptr_short_def isvalidptr_int_def
    isvalidptr_int64_def isvalidptr_int128_def isvalidptr_float_def isvalidptr_double_def
    isvalidptr_long_double_def)

end

lemma independent_forwarding_sizes:
  "DerivedPred_Operations_Internal.ptr_size 4 = 4"
  "DerivedPred_Operations_Internal.ptr_size 8 = 8"
  by (simp_all only: DerivedPred_Operations_Internal.ptr_size_def)

ML \<open>
  val _ = List.app (fn th => if Thm.nprems_of th=0 then ()
    else error "forwarded computation acquired a law premise")
    @{thms DerivedPred_Operations_Internal.forwarding_defs};
  fun equation th =
    let val t = Thm.prop_of th in
      (case try Logic.dest_equals t of SOME p => p
      | NONE => HOLogic.dest_eq (HOLogic.dest_Trueprop t)) end;
  fun check_forward expected th =
    let val (lhs,rhs) = equation th;
        val (_,arguments) = strip_comb lhs;
        val expected_rhs = case expected of NONE => List.last arguments
          | SOME name =>
              let val (head,args) = strip_comb rhs;
                  val _ = if eq_list (op aconv) (args,arguments) then ()
                    else error "forwarded operation argument changed";
              in case head of Const (actual,_) => if actual=name then rhs
                   else error "forwarded operation owner changed"
                 | _ => error "forwarded operation is not the parent constant" end;
    in if rhs aconv expected_rhs then () else error "forwarded operation RHS changed" end;
  val _ = List.app (check_forward NONE)
    @{thms DerivedPred_Operations_Internal.addr_max_unsigned_def DerivedPred_Operations_Internal.ptr_size_def
      DerivedPred_Operations_Internal.ptr_align_def DerivedPred_Operations_Internal.bytes_eqm_def
      DerivedPred_Operations_Internal.n_bytes_to_Z_def DerivedPred_Operations_Internal.Z_to_n_bytes_def
      DerivedPred_Operations_Internal.merge_n_bytes_def DerivedPred_Operations_Internal.merge_short_def
      DerivedPred_Operations_Internal.merge_int_def DerivedPred_Operations_Internal.merge_int64_def};
  val _ = check_forward (SOME @{const_name CArch_Operations.ptr_size_Z})
    @{thm DerivedPred_Operations_Internal.ptr_size_Z_def};
  val _ = check_forward (SOME @{const_name CArch_Operations.ptr_width_Z})
    @{thm DerivedPred_Operations_Internal.ptr_width_Z_def};
  val _ = check_forward (SOME @{const_name CArch_Operations.aligned})
    @{thm DerivedPred_Operations_Internal.aligned_def};
  val _ = check_forward (SOME @{const_name CArch_Operations.valid_addr_range})
    @{thm DerivedPred_Operations_Internal.valid_addr_range_def};
  val _ = check_forward (SOME @{const_name CArch_Operations.valid_object})
    @{thm DerivedPred_Operations_Internal.valid_object_def};
  val _ = List.app (fn name => if Sign.declared_const @{theory} ("CommonAssertion." ^ name)
    then error "legacy explicit validity constant remains" else ())
    ["isvalidptr_char","isvalidptr_short","isvalidptr_int","isvalidptr_int64",
     "isvalidptr_int128","isvalidptr_float","isvalidptr_double","isvalidptr_long_double"];
\<close>

end
