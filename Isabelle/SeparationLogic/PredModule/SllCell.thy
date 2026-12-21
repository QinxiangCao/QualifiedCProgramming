theory SllCell
  imports SllPred PredRulesSig
begin

locale SllCellSig = demo932 join is_unit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool" +
  fixes store_data :: "addr \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and store_link :: "addr \<Rightarrow> addr \<Rightarrow> 'm Model_L"
    and link_addr :: "addr \<Rightarrow> addr"
    and store_link_slot :: "addr \<Rightarrow> addr \<Rightarrow> 'm Model_L"
  assumes store_link_from_slot: "store_link_slot (link_addr x) y |-- store_link x y"

locale SllPredSig = SllCellSig
begin

abbreviation sll where "sll \<equiv> generic_sll store_data store_link"
abbreviation sllseg where "sllseg \<equiv> generic_sllseg store_data store_link"
abbreviation sllbseg where "sllbseg \<equiv> generic_sllbseg store_data store_link_slot link_addr"

lemmas sll_zero = generic_sll_zero[where data=store_data and link=store_link]
lemmas sll_not_zero = generic_sll_not_zero[where data=store_data and link=store_link]
lemmas sll_not_zero' = generic_sll_not_zero'[where data=store_data and link=store_link]
lemmas sllseg_len1 = generic_sllseg_len1[where data=store_data and link=store_link]
lemmas sllseg_sllseg = generic_sllseg_sllseg[where data=store_data and link=store_link]
lemmas sllseg_sll = generic_sllseg_sll[where data=store_data and link=store_link]
lemmas sllbseg_len1 = generic_sllbseg_len1[where data=store_data and slot=store_link_slot and field=link_addr]
lemmas sllbseg_sllbseg = generic_sllbseg_sllbseg[where data=store_data and slot=store_link_slot and field=link_addr]
lemmas sllseg_0_sll = generic_sllseg_0_sll[where data=store_data and link=store_link]
lemmas sllbseg_2_sllseg = generic_sllbseg_2_sllseg[where data=store_data and slot=store_link_slot
  and field=link_addr and link=store_link, OF store_link_from_slot]

end

locale SllFieldAddrSig =
  fixes data_addr :: "addr \<Rightarrow> addr"
    and next_addr :: "addr \<Rightarrow> addr"

locale SllIntPtrPredSig = CStoreRulesSig + SllFieldAddrSig
begin

sublocale Cell: SllPredSig join is_unit
  "\<lambda>x. store_int (data_addr x)" "\<lambda>x. store_ptr (next_addr x)" next_addr store_ptr
  by unfold_locales (rule derivable1_refl)

end

end
