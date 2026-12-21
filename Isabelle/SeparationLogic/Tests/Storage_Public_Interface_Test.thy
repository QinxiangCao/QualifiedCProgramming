theory Storage_Public_Interface_Test
  imports "SimpleC_SL.StoreAux"
begin

ML \<open>
  val expected = ["arch_ptr_size", "arch_ptr_align", "arch_addr_max_unsigned",
    "join", "is_unit", "mstore", "mstore_noninit",
    "endian_n_bytes_to_Z", "endian_Z_to_n_bytes"];
  val _ = List.app (fn name =>
    if map (fn ((n, _), _) => n) (Locale.params_of @{theory} name) = expected
    then () else error ("Unexpected storage interface parameters: " ^ name))
    [@{locale DerivedPred_Operations}, @{locale DerivedPredSig},
     @{locale StoreLib_Operations}, @{locale StoreLibSig}];
  val internal_expected = ["arch_ptr_size", "arch_ptr_align", "arch_addr_max_unsigned",
    "join", "is_unit", "mstore", "mstore_noninit", "endian_bytes_eqm",
    "endian_n_bytes_to_Z", "endian_Z_to_n_bytes", "endian_merge_n_bytes",
    "endian_merge_short", "endian_merge_int", "endian_merge_int64"];
  val _ = List.app (fn name =>
    if map (fn ((n, _), _) => n) (Locale.params_of @{theory} name) = internal_expected
    then () else error ("Storage interface acquired a program/layout dependency: " ^ name))
    [@{locale DerivedPred_Operations_Internal}, @{locale DerivedPredSig_Internal},
     @{locale StoreLib_Operations_Internal}, @{locale StoreLibSig_Internal}];
  val _ = List.app (fn th =>
    if Thm.nprems_of th = 0 then ()
    else error "A storage computation acquired a law premise")
    @{thms DerivedPred_Operations_Internal.store_ptr_def
      SimpleC_Arch_Operations.undef_store_ptr_def};
\<close>

context DerivedPred_Operations
begin

lemma public_merge_uses_the_selected_decoder:
  "merge_n_bytes n xs v \<longleftrightarrow>
    vector_wf n xs \<and> v mod (2^(8*n)) = endian_n_bytes_to_Z n xs"
  by (simp add: DerivedPred_Operations_Internal.merge_n_bytes_def
    CEndian_Operations.merge_n_bytes_def)

end

context StoreLibSig
begin

lemma public_pointer_weakening:
  "derivable1 (store_ptr p v) (undef_store_ptr p)"
  by (rule store_ptr_undef_store_ptr)

end

end
