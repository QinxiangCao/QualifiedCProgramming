theory CArch_Operations_Test imports "SimpleC_SL.CArch" begin

context CArch_Operations
begin

text \<open>The shared architecture definitions are available without law
  premises. Their parameters select the same actual architecture instance.\<close>

lemma source_ptr_size_Z: "ptr_size_Z = int ptr_size"
  by (rule ptr_size_Z_def)

lemma source_ptr_width_Z: "ptr_width_Z = 8 * ptr_size_Z"
  by (rule ptr_width_Z_def)

lemma source_aligned: "aligned alignment p \<longleftrightarrow> p mod alignment = 0"
  by (rule aligned_def)

lemma source_valid_addr_range:
  "valid_addr_range p len \<longleftrightarrow>
    0 \<le> p \<and> 0 \<le> len \<and> p + len - 1 \<le> addr_max_unsigned"
  by (rule valid_addr_range_def)

lemma source_valid_object:
  "valid_object p len alignment \<longleftrightarrow> valid_addr_range p len \<and> aligned alignment p"
  by (rule valid_object_def)

lemma source_valid_ptr_value:
  "valid_ptr_value v \<longleftrightarrow> 0 \<le> v \<and> v \<le> addr_max_unsigned"
  by (rule valid_ptr_value_def)

end

ML \<open>
  val facts = [@{thm CArch_Operations.ptr_size_Z_def},
    @{thm CArch_Operations.ptr_width_Z_def}, @{thm CArch_Operations.aligned_def},
    @{thm CArch_Operations.valid_addr_range_def}, @{thm CArch_Operations.valid_object_def},
    @{thm CArch_Operations.valid_ptr_value_def}];
  val _ = List.app (fn th => if Thm.nprems_of th = 0 then ()
    else error "CArch computation acquired an architecture law premise") facts;
\<close>

end
