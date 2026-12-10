theory Array_Module_Alias_Test
  imports SimpleC_SL.Array2Lib SimpleC_SL.Array3Lib SimpleC_SL.PtrArray2Lib
begin

text \<open>
  Each Rocq module alias is a real Isabelle locale.  Entering the four
  representative contexts checks their public names; the corresponding
  ``sublocale ... < Array2Lib_Internal/Array3Lib_Internal`` commands in production already prove
  that they inherit the generic implementation without copying constants.
\<close>

ML \<open>
  val expected =
    ["BoolArray2", "CharArray2", "UCharArray2", "ShortArray2", "UShortArray2",
     "IntArray2", "UIntArray2", "Int64Array2", "UInt64Array2",
     "Int128Array2", "UInt128Array2", "FloatArray2", "DoubleArray2",
     "LongDoubleArray2", "FiniteFloatArray2", "FiniteDoubleArray2",
     "FiniteLongDoubleArray2", "PtrArray2",
     "BoolArray3", "CharArray3", "UCharArray3", "ShortArray3", "UShortArray3",
     "IntArray3", "UIntArray3", "Int64Array3", "UInt64Array3",
     "Int128Array3", "UInt128Array3", "FloatArray3", "DoubleArray3",
     "LongDoubleArray3", "FiniteFloatArray3", "FiniteDoubleArray3",
     "FiniteLongDoubleArray3", "PtrArray3"];
  val available = Locale.get_locales @{theory};
  val missing = filter_out (fn short =>
    exists (fn full => Long_Name.base_name full = short) available) expected;
  val _ = if null missing then ()
    else error ("Missing concrete array locales: " ^ commas missing);
\<close>

context CharArray2
begin

lemma char_array2_public_context:
  True
  by simp

end

context BoolArray2
begin

lemma bool_array2_public_context:
  True
  by simp

end

context CharArray3
begin

lemma char_array3_public_context:
  True
  by simp

end

context BoolArray3
begin

lemma bool_array3_public_context:
  True
  by simp

end

context DerivedPredSig_Internal
begin

lemma bool_array_store_binding:
  "store_bool (x + lo) v |-- undef_store_bool (x + lo)"
  by (rule store_bool_undef_store_bool)

lemma bool_ptr_array2_store_binding:
  "store_bool (x + lo) v |-- store_align_n 1"
  by (rule store_bool_align)

lemma bool_ptr_array2_undef_binding:
  "undef_store_bool (x + lo) |-- store_align_n 1"
  by (rule undef_store_bool_align)

lemma bool_ptr_array2_pointer_binding:
  "store_ptr (x + lo * ptr_size_Z) v |--
    undef_store_ptr (x + lo * ptr_size_Z)"
  by (rule store_ptr_undef_store_ptr)

end

context PtrArray2
begin

lemma ptr_array2_public_context:
  True
  by simp

end

context PtrArray3
begin

lemma ptr_array3_public_context:
  True
  by simp

end

end
