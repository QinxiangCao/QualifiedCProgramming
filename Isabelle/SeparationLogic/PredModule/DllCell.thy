theory DllCell
  imports DllPred PredRulesSig
begin

locale DllCellSig = demo932 join is_unit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool" +
  fixes store_data :: "addr \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and store_next :: "addr \<Rightarrow> addr \<Rightarrow> 'm Model_L"
    and store_prev :: "addr \<Rightarrow> addr \<Rightarrow> 'm Model_L"
    and store_queue_head :: "addr \<Rightarrow> addr \<Rightarrow> 'm Model_L"
    and store_queue_tail :: "addr \<Rightarrow> addr \<Rightarrow> 'm Model_L"

locale DllCellPredSig = DllCellSig
begin

abbreviation dlistrep where "dlistrep \<equiv> generic_dlistrep store_data store_next store_prev"
abbreviation dllseg where "dllseg \<equiv> generic_dllseg store_data store_next store_prev"
abbreviation store_queue where "store_queue \<equiv>
  generic_store_queue store_data store_next store_prev store_queue_head store_queue_tail"

lemmas dllseg_len1 = generic_dllseg_len1[where data=store_data and next=store_next and prev=store_prev]
lemmas dllseg_dllseg = generic_dllseg_dllseg[where data=store_data and next=store_next and prev=store_prev]
lemmas dllseg_head_zero = generic_dllseg_head_zero[where data=store_data and next=store_next and prev=store_prev]
lemmas dllseg_head_neq = generic_dllseg_head_neq[where data=store_data and next=store_next and prev=store_prev]
lemmas dllseg_head_neq_destruct_tail_aux = generic_dllseg_head_neq_destruct_tail_aux[where data=store_data and next=store_next and prev=store_prev]
lemmas dllseg_head_neq_destruct_tail = generic_dllseg_head_neq_destruct_tail[where data=store_data and next=store_next and prev=store_prev]
lemmas dllseg_head_neq_destruct_tail' = generic_dllseg_head_neq_destruct_tail'[where data=store_data and next=store_next and prev=store_prev]
lemmas dll_zero = generic_dll_zero[where data=store_data and next=store_next and prev=store_prev]
lemmas dll_not_zero = generic_dll_not_zero[where data=store_data and next=store_next and prev=store_prev]
lemmas dllseg_dlistrep = generic_dllseg_dlistrep[where data=store_data and next=store_next and prev=store_prev]

end

locale DllFieldAddrSig =
  fixes data_addr :: "addr \<Rightarrow> addr"
    and next_addr :: "addr \<Rightarrow> addr"
    and prev_addr :: "addr \<Rightarrow> addr"
    and queue_head_addr :: "addr \<Rightarrow> addr"
    and queue_tail_addr :: "addr \<Rightarrow> addr"

locale DllPredSig = CStoreRulesSig + DllFieldAddrSig
begin

sublocale Cell: DllCellPredSig join is_unit
  "\<lambda>x. store_int (data_addr x)" "\<lambda>x. store_ptr (next_addr x)"
  "\<lambda>x. store_ptr (prev_addr x)" "\<lambda>x. store_ptr (queue_head_addr x)"
  "\<lambda>x. store_ptr (queue_tail_addr x)"
  by unfold_locales

end

end
