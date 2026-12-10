theory Selected_Array3LibCore_Mirror_Test imports "SimpleC_SL.Array3LibCore" begin
context Array3Lib_Operations
begin
lemma source_plane_address:
  "plane_addr x m k i = x+i*m*k*sizeA" by (rule plane_addr_def)
lemma source_plane_interface:
  "plane_store m k x i plane = PlaneArray.full (plane_addr x m k i) m k plane"
  by (rule plane_store_def)
end
context Array3Lib
begin
lemma plane_row_count:
  "derivable1 (plane_store m k x i plane) (coq_prop (Zlength plane=m))"
  unfolding plane_store_def by (rule PlaneArray.full_Zlength)
lemma outer_plane_count:
  "derivable1 (full x n m k planes) (coq_prop (Zlength planes=n))"
  by (rule full_Zlength)
lemma plane_forgetting:
  "derivable1 (mixed_plane_store m k x i plane) (undef_plane_store m k x i)"
  by (rule mixed_plane_store_to_undef_plane_store)

end
ML_file "Selected_Array3Core_Dependent_Source_Requests.ML"

end
