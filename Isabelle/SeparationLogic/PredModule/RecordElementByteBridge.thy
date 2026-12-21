theory RecordElementByteBridge
  imports RecordArrayByteBridge
begin

locale RecordElementByteBridge = ArrayLib_Internal
begin

sublocale Bytes: ArrayLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned
  join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
  endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

lemma undef_full_one: "undef_full p 1 --||-- undef_cell p"
  by (simp add: undef_full_def indexed_undef_full_def andp_def coq_prop_def
    storeaux_sep_emp logic_equiv_def derivable1_def)

lemma undef_full_nat_to_uchar_full:
  assumes element: "\<And>p. undef_cell p |-- Bytes.UCharArray.undef_full p sizeA"
  shows "undef_full p (int n) |-- Bytes.UCharArray.undef_full p (int n * sizeA)"
proof (induction n arbitrary: p)
  case 0
  have f: "undef_full p 0 |-- emp" using undef_full_empty[of p]
    unfolding logic_equiv_def by blast
  have b: "emp |-- Bytes.UCharArray.undef_full p 0" using Bytes.UCharArray.undef_full_empty[of p]
    unfolding logic_equiv_def by blast
  show ?case using derivable1_trans[OF f b] by simp
next
  case (Suc n)
  show ?case
  proof (cases "0 \<le> sizeA")
    case True
    have split: "undef_full p (int (Suc n)) |--
      undef_full p 1 \<star>\<^sub>p undef_full (p + sizeA) (int n)"
      using undef_full_split_to_undef_full[of 1 "int (Suc n)" p] by simp
    have head: "undef_full p 1 |-- Bytes.UCharArray.undef_full p sizeA"
      using undef_full_one[of p] element[of p]
      unfolding logic_equiv_def derivable1_def by blast
    have frames: "undef_full p 1 \<star>\<^sub>p undef_full (p + sizeA) (int n) |--
      Bytes.UCharArray.undef_full p sizeA \<star>\<^sub>p Bytes.UCharArray.undef_full (p + sizeA) (int n * sizeA)"
      by (rule derivable1_sepcon_mono[OF head Suc.IH])
    have merge: "Bytes.UCharArray.undef_full p sizeA \<star>\<^sub>p Bytes.UCharArray.undef_full (p + sizeA) (int n * sizeA) |--
      Bytes.UCharArray.undef_full p (int (Suc n) * sizeA)"
      using Bytes.UCharArray.undef_full_merge_to_undef_full[of sizeA "int (Suc n) * sizeA" p] True
      by (simp add: StoreUCharAsElement_Internal.sizeA_def algebra_simps)
    show ?thesis by (rule derivable1_trans[OF split derivable1_trans[OF frames merge]])
  next
    case False
    have negative: "int (Suc n) * sizeA < 0" using False by (simp add: mult_pos_neg)
    show ?thesis using undef_full_length_range[of p "int (Suc n)"] negative
      by (auto simp: derivable1_def coq_prop_def split: if_splits)
  qed
qed

lemma uchar_full_to_undef_full_nat:
  assumes alignment_positive: "0 < a" and stride: "sizeA mod a = 0"
    and element: "\<And>p. aligned a p \<Longrightarrow> Bytes.UCharArray.undef_full p sizeA |-- undef_cell p"
    and base: "aligned a p"
  shows "Bytes.UCharArray.undef_full p (int n * sizeA) |-- undef_full p (int n)"
  using base
proof (induction n arbitrary: p)
  case 0
  have f: "Bytes.UCharArray.undef_full p 0 |-- emp" using Bytes.UCharArray.undef_full_empty[of p]
    unfolding logic_equiv_def by blast
  have b: "emp |-- undef_full p 0" using undef_full_empty[of p]
    unfolding logic_equiv_def by blast
  show ?case using derivable1_trans[OF f b] by simp
next
  case (Suc n)
  show ?case
  proof (cases "0 \<le> sizeA")
    case True
    have split: "Bytes.UCharArray.undef_full p (int (Suc n) * sizeA) |--
      Bytes.UCharArray.undef_full p sizeA \<star>\<^sub>p Bytes.UCharArray.undef_full (p + sizeA) (int n * sizeA)"
      using Bytes.UCharArray.undef_full_split_to_undef_full[of sizeA "int (Suc n) * sizeA" p] True
      by (simp add: StoreUCharAsElement_Internal.sizeA_def algebra_simps)
    have head: "Bytes.UCharArray.undef_full p sizeA |-- undef_full p 1"
      using element[OF Suc.prems] undef_full_one[of p]
      unfolding logic_equiv_def derivable1_def by blast
    have aligned_next: "aligned a (p + sizeA)"
    proof -
      have base_mod: "p mod a = 0" using Suc.prems
        unfolding aligned_def CArch_Operations.aligned_def .
      have "(p + sizeA) mod a = (p mod a + sizeA mod a) mod a"
        by (rule mod_add_eq[symmetric])
      also have "... = 0" using base_mod stride by simp
      finally show ?thesis unfolding aligned_def CArch_Operations.aligned_def .
    qed
    have frames: "Bytes.UCharArray.undef_full p sizeA \<star>\<^sub>p Bytes.UCharArray.undef_full (p + sizeA) (int n * sizeA) |--
      undef_full p 1 \<star>\<^sub>p undef_full (p + sizeA) (int n)"
      by (rule derivable1_sepcon_mono[OF head Suc.IH[OF aligned_next]])
    have merge: "undef_full p 1 \<star>\<^sub>p undef_full (p + sizeA) (int n) |-- undef_full p (int (Suc n))"
      using undef_full_merge_to_undef_full[of 1 "int (Suc n)" p] by simp
    show ?thesis by (rule derivable1_trans[OF split derivable1_trans[OF frames merge]])
  next
    case False
    have negative: "int (Suc n) * sizeA < 0" using False by (simp add: mult_pos_neg)
    show ?thesis using Bytes.UCharArray.undef_full_length_range[of p "int (Suc n) * sizeA"] negative
      by (auto simp: derivable1_def coq_prop_def StoreUCharAsElement_Internal.sizeA_def split: if_splits)
  qed
qed

lemma undef_full_to_uchar_full:
  assumes element: "\<And>p. undef_cell p |-- Bytes.UCharArray.undef_full p sizeA"
    and length: "0 \<le> n"
  shows "undef_full p n |-- Bytes.UCharArray.undef_full p (n * sizeA)"
  using undef_full_nat_to_uchar_full[OF element, of p "nat n"] length by simp

lemma uchar_full_to_undef_full:
  assumes alignment_positive: "0 < a" and stride: "sizeA mod a = 0"
    and element: "\<And>p. aligned a p \<Longrightarrow> Bytes.UCharArray.undef_full p sizeA |-- undef_cell p"
    and length: "0 \<le> n" and base: "aligned a p"
  shows "Bytes.UCharArray.undef_full p (n * sizeA) |-- undef_full p n"
  using uchar_full_to_undef_full_nat[OF alignment_positive stride element base, of "nat n"] length by simp

end

end
