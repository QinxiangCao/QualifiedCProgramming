theory SllPred32
  imports SllCell
begin

locale SllPred32Sig = CStoreRules32Sig + SllIntPtrPredSig
begin

lemma sll_length:
  "Cell.sll x xs |-- store_align4_n (Zlength xs * 2)"
proof (induction xs arbitrary: x)
  case Nil
  have empty: "emp |-- store_align4_n 0"
  proof (unfold derivable1_def, intro allI impI)
    fix w
    assume "w \<in> emp"
    moreover have "interval_list 3 0 addr_max_unsigned []" by (rule interval_list_nil)
    ultimately show "w \<in> store_align4_n 0"
      unfolding store_align4_n_def addr_max_unsigned_def ptr_size_def ptr_align_def
        exp_def andp_def coq_prop_def
      by (auto intro!: exI[where x="[]"])
  qed
  show ?case using empty by (auto simp: derivable1_def andp_def coq_prop_def Zlength_def)
next
  case (Cons a xs)
  have node: "store_int (data_addr x) a \<star>\<^sub>p store_ptr (next_addr x) y |-- store_align4_n 2" for y
    using derivable1_trans[OF derivable1_sepcon_mono[OF store_int_align4 store_ptr_align4_32] store_align4_merge,
      of "data_addr x" a "next_addr x" y] by simp
  have body: "(store_int (data_addr x) a \<star>\<^sub>p store_ptr (next_addr x) y) \<star>\<^sub>p Cell.sll y xs
    |-- store_align4_n (Zlength (a # xs) * 2)" for y
    using derivable1_trans[OF derivable1_sepcon_mono[OF node Cons.IH] store_align4_merge, of y]
    by (simp add: Zlength_def algebra_simps)
  show ?case using body
    by (auto simp: derivable1_def andp_def coq_prop_def exp_def)
qed

lemma sll_length_max:
  "Cell.sll x xs |-- \<lceil>Zlength xs * 2 \<le> Int.max_unsigned div 4 + 1\<rceil>\<^sub>p"
  using derivable1_trans[OF sll_length store_align4_n_valid, of x xs]
  by (simp add: addr_max_unsigned_def address_max_32)

end

end
