theory RecordArrayInitializedByteBridge
  imports RecordArrayByteBridge RecordInitializedByteBridge
begin

context ArrayLibSig_Internal
begin

lemma uchar_full_bytes:
  assumes shape: "vector_wf n bs"
  shows "UCharArray.full p (int n) bs --||-- store_bytes_as store_uchar p n bs"
proof -
  have length: "length bs = n" using shape unfolding vector_wf_def .
  have equality: "UCharArray.full p (int n) bs = store_bytes_as store_uchar p n bs"
    using uchar_indexed_seg_bytes[OF length, of p 0]
    by (simp add: UCharArray.full_def UCharArray.seg_def indexed_full_def
      StoreUCharAsElement_Internal.sizeA_def StoreUCharAsElement_Internal.cell_def)
  show ?thesis unfolding equality logic_equiv_def derivable1_def by blast
qed

lemma uchar_full_to_store_integer:
  assumes positive: "0 < n" and shape: "vector_wf n bs"
    and alignment: "aligned a p" and merged: "merge_n_bytes n bs v"
    and value_range: "valid_signed_value n v"
  shows "UCharArray.full p (int n) bs |-- store_integer n a p v"
  using uchar_full_bytes[OF shape, of p]
    uchar_bytes_to_store_integer[OF positive shape alignment merged value_range]
  unfolding logic_equiv_def derivable1_def by blast

lemma uchar_full_to_store_uinteger:
  assumes positive: "0 < n" and shape: "vector_wf n bs"
    and alignment: "aligned a p" and merged: "merge_n_bytes n bs v"
    and value_range: "valid_unsigned_value n v"
  shows "UCharArray.full p (int n) bs |-- store_uinteger n a p v"
  using uchar_full_bytes[OF shape, of p]
    uchar_bytes_to_store_uinteger[OF positive shape alignment merged value_range]
  unfolding logic_equiv_def derivable1_def by blast

end

end
