theory BstNodeStore
  imports PredRulesSig BstKeyValue
begin

locale BstFieldAddrSig =
  fixes key_addr :: "addr \<Rightarrow> addr"
    and value_addr :: "addr \<Rightarrow> addr"
    and left_addr :: "addr \<Rightarrow> addr"
    and right_addr :: "addr \<Rightarrow> addr"

locale BstNodeStoreSig = CStoreRulesSig + BstKeyValueSig + BstFieldAddrSig +
  fixes valid_key :: "'key \<Rightarrow> bool"
    and store_key :: "addr \<Rightarrow> 'key \<Rightarrow> 'm Model_L"
    and store_value :: "addr \<Rightarrow> 'value \<Rightarrow> 'm Model_L"
    and store_left :: "addr \<Rightarrow> addr \<Rightarrow> 'm Model_L"
    and store_right :: "addr \<Rightarrow> addr \<Rightarrow> 'm Model_L"
  assumes store_left_eq: "store_left p q = store_ptr (left_addr p) q"
    and store_right_eq: "store_right p q = store_ptr (right_addr p) q"

locale BstIntPtrNodeStore = CStoreRulesSig + BstFieldAddrSig
begin

sublocale NodeStore: BstNodeStoreSig
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
  endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
  endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  "(<) :: int \<Rightarrow> int \<Rightarrow> bool"
  "\<lambda>x y. if x < y then order_lt else if x = y then order_eq else order_gt"
  "(=) :: int \<Rightarrow> int \<Rightarrow> bool" "(\<le>) :: int \<Rightarrow> int \<Rightarrow> bool"
  "(=) :: int \<Rightarrow> int \<Rightarrow> bool"
  key_addr value_addr left_addr right_addr
  "\<lambda>k. INT_MIN \<le> k \<and> k \<le> INT_MAX"
  "\<lambda>p. store_int (key_addr p)" "\<lambda>p. store_int (value_addr p)"
  "\<lambda>p. store_ptr (left_addr p)" "\<lambda>p. store_ptr (right_addr p)"
  by unfold_locales (auto split: if_splits)

end

end
