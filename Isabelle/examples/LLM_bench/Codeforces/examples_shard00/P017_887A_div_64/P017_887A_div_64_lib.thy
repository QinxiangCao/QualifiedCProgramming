theory P017_887A_div_64_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition ChosenBinaryDigits :: "int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "ChosenBinaryDigits s indices digits \<longleftrightarrow> 0 < Zlength indices \<and>
    list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength s \<and> digit = Znth index s 0) indices digits \<and>
    mono_inc indices"

definition BinaryValue :: "int list \<Rightarrow> int" where
  "BinaryValue digits = foldl (\<lambda>acc character. 2 * acc + (character - 48)) 0 digits"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre s \<longleftrightarrow> 1 \<le> Zlength s \<and> Zlength s \<le> 100 \<and> list_all (\<lambda>character. character = 48 \<or> character = 49) s"

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec s out \<longleftrightarrow> (out = 0 \<or> out = 1) \<and>
    (out = 1 \<longleftrightarrow> (\<exists>indices digits. ChosenBinaryDigits s indices digits \<and> BinaryValue digits > 0 \<and> (64 dvd BinaryValue digits)))"

definition PrefixScan :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "PrefixScan prefix seen_one zero_count \<longleftrightarrow>
    (seen_one = 0 \<and> zero_count = 0 \<and> 49 \<notin> set prefix) \<or>
    (seen_one = 1 \<and> (\<exists>before after. prefix = before @ 49 # after \<and> 49 \<notin> set before \<and> zero_count = int (count_list after 48)))"

lemma terminator_nonzero_index__prefix_scan_transitions:
  fixes source_text :: "int list"
  assumes "0 \<le> i \<and> i \<le> Zlength source_text" "Znth i (source_text @ [0]) 0 \<noteq> 0"
  shows "i < Zlength source_text \<and> Znth i (source_text @ [0]) 0 = Znth i source_text 0"
proof -
  have "i \<noteq> Zlength source_text" using assms(2) by (auto simp: Znth_def)
  then have h: "0 \<le> i" "i < Zlength source_text" using assms(1) by auto
  show ?thesis using h app_Znth1[OF h, of "[0]" 0] by blast
qed

lemma sublist_snoc_at_index__prefix_scan_transitions:
  fixes source_text :: "int list"
  assumes "0 \<le> i \<and> i < Zlength source_text"
  shows "sublist 0 (i+1) source_text = sublist 0 i source_text @ [Znth i source_text 0]"
  using assms by (subst sublist_split[where mid=i]) (auto simp: sublist_single)

lemma prefix_scan_append_one__prefix_scan_transitions:
  assumes "0 \<le> i \<and> i < Zlength source_text" "Znth i source_text 0 = 49"
    "PrefixScan (sublist 0 i source_text) seen_one zero_count"
  shows "PrefixScan (sublist 0 (i+1) source_text) 1 zero_count"
proof -
  have sn: "sublist 0 (i+1) source_text = sublist 0 i source_text @ [49]"
    using sublist_snoc_at_index__prefix_scan_transitions[OF assms(1)] assms(2) by simp
  consider (unseen) "zero_count = 0" "49 \<notin> set (sublist 0 i source_text)" |
    (seen) before after where "sublist 0 i source_text = before @ 49#after"
      "49 \<notin> set before" "zero_count = int (count_list after 48)"
    using assms(3) unfolding PrefixScan_def by blast
  then show ?thesis
  proof cases
    case unseen
    have ex: "\<exists>before after. sublist 0 (i+1) source_text = before @ 49#after \<and>
      49 \<notin> set before \<and> zero_count = int (count_list after 48)"
      apply (rule exI[where x="sublist 0 i source_text"])
      apply (rule exI[where x="[]"])
      using unseen sn by simp
    show ?thesis using ex unfolding PrefixScan_def by simp
  next
    case (seen before after)
    have ex: "\<exists>before after. sublist 0 (i+1) source_text = before @ 49#after \<and>
      49 \<notin> set before \<and> zero_count = int (count_list after 48)"
      apply (rule exI[where x=before])
      apply (rule exI[where x="after @ [49]"])
      using seen sn by (simp add: append_assoc)
    show ?thesis using ex unfolding PrefixScan_def by simp
  qed
qed

lemma prefix_scan_append_zero_seen__prefix_scan_transitions:
  assumes "0 \<le> i \<and> i < Zlength source_text" "Znth i source_text 0 = 48"
    "PrefixScan (sublist 0 i source_text) 1 zero_count"
  shows "PrefixScan (sublist 0 (i+1) source_text) 1 (zero_count+1)"
proof -
  obtain before after where h: "sublist 0 i source_text = before @ 49#after"
    "49 \<notin> set before" "zero_count = int (count_list after 48)"
    using assms(3) unfolding PrefixScan_def by auto
  have sn: "sublist 0 (i+1) source_text = sublist 0 i source_text @ [48]"
    using sublist_snoc_at_index__prefix_scan_transitions[OF assms(1)] assms(2) by simp
  have ex: "\<exists>before after. sublist 0 (i+1) source_text = before @ 49#after \<and>
    49 \<notin> set before \<and> zero_count+1 = int (count_list after 48)"
    apply (rule exI[where x=before])
    apply (rule exI[where x="after @ [48]"])
    using h sn by (simp add: append_assoc)
  show ?thesis using ex unfolding PrefixScan_def by simp
qed

lemma prefix_scan_append_zero_unseen__prefix_scan_transitions:
  assumes "0 \<le> i \<and> i < Zlength source_text" "Znth i source_text 0 = 48"
    "PrefixScan (sublist 0 i source_text) 0 zero_count"
  shows "PrefixScan (sublist 0 (i+1) source_text) 0 zero_count"
  using assms unfolding sublist_snoc_at_index__prefix_scan_transitions[OF assms(1)]
  by (auto simp: PrefixScan_def)

lemma terminator_full_prefix__final_spec:
  fixes source_text :: "int list"
  assumes "0 \<le> i \<and> i \<le> Zlength source_text"
    "\<forall>j. 0 \<le> j \<and> j < Zlength source_text \<longrightarrow> Znth j source_text 0 = 48 \<or> Znth j source_text 0 = 49"
    "Znth i (source_text @ [0]) 0 = 0"
  shows "i = Zlength source_text \<and> sublist 0 i source_text = source_text"
proof -
  have "\<not> i < Zlength source_text" using assms app_Znth1[of i source_text "[0]" 0] by auto
  then have "i = Zlength source_text" using assms(1) by auto
  then show ?thesis by (simp add: sublist_def)
qed

lemma binary_value_snoc__final_spec:
  "BinaryValue (digits @ [digit]) = 2 * BinaryValue digits + (digit - 48)"
  by (simp add: BinaryValue_def foldl_append)

lemma list_last_decompose__final_spec:
  "(l :: 'a list) \<noteq> [] \<Longrightarrow> \<exists>prefix last. l = prefix @ [last]"
  by (metis append_butlast_last_id)

lemma binary_value_all_zero__final_spec:
  "list_all (\<lambda>digit. digit = 48) digits \<Longrightarrow> BinaryValue digits = 0"
  unfolding BinaryValue_def by (induction digits) auto

lemma binary_positive_contains_one__final_spec:
  assumes "list_all (\<lambda>digit. digit = 48 \<or> digit = 49) digits" "BinaryValue digits > 0"
  shows "49 \<in> set digits"
proof (rule ccontr)
  assume "49 \<notin> set digits"
  then have "list_all (\<lambda>digit. digit = 48) digits" using assms(1) by (auto simp: list_all_iff)
  then show False using binary_value_all_zero__final_spec assms(2) by force
qed

lemma binary_power_suffix:
  assumes "list_all (\<lambda>d. d = 48 \<or> d = 49) digits" "BinaryValue digits > 0"
    "(2::int)^n dvd BinaryValue digits"
  shows "\<exists>prefix. digits = prefix @ replicate n 48 \<and> BinaryValue prefix > 0"
  using assms
proof (induction n arbitrary: digits)
  case 0
  then show ?case by auto
next
  case (Suc n)
  have ne: "digits \<noteq> []" using Suc.prems(2) by (auto simp: BinaryValue_def)
  obtain ds d where ds: "digits = ds @ [d]" using list_last_decompose__final_spec[OF ne] by blast
  have bits: "list_all (\<lambda>d. d = 48 \<or> d = 49) ds" and bit: "d = 48 \<or> d = 49"
    using Suc.prems(1) ds by auto
  obtain q where eq: "BinaryValue digits = 2^Suc n * q" using Suc.prems(3) by (auto elim: dvdE)
  have eq': "2 * BinaryValue ds + (d-48) = 2 * (2^n * q)"
    using eq unfolding ds binary_value_snoc__final_spec power_Suc by (simp add: algebra_simps)
  have d: "d = 48" using bit eq' by presburger
  have pos: "BinaryValue ds > 0" using Suc.prems(2) ds d binary_value_snoc__final_spec by simp
  have div: "2^n dvd BinaryValue ds" using eq' d by (auto intro!: dvdI[where k=q])
  obtain prefix where "ds = prefix @ replicate n 48" "BinaryValue prefix > 0"
    using Suc.IH[OF bits pos div] by blast
  then show ?case unfolding ds d by (auto simp: replicate_app_Cons_same append_assoc)
qed

lemma binary_divisible64_has_six_zero_suffix__final_spec:
  assumes "list_all (\<lambda>digit. digit = 48 \<or> digit = 49) digits" "BinaryValue digits > 0"
    "64 dvd BinaryValue digits"
  shows "\<exists>prefix. digits = prefix @ [48,48,48,48,48,48] \<and> BinaryValue prefix > 0"
  using binary_power_suffix[OF assms(1,2), where n=6] assms(3) by (simp add: numeral_eq_Suc)

lemma chosen_digits_are_bits__final_spec:
  assumes "\<forall>j. 0 \<le> j \<and> j < Zlength source_text \<longrightarrow> Znth j source_text 0 = 48 \<or> Znth j source_text 0 = 49"
    "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) indices digits"
  shows "list_all (\<lambda>digit. digit = 48 \<or> digit = 49) digits"
  using assms(2)
proof induction
  case Nil
  then show ?case by simp
next
  case (Cons index indices digit digits)
  have "digit = 48 \<or> digit = 49" using assms(1) Cons.hyps(1) by blast
  then show ?case using Cons.IH by simp
qed

lemma mono_inc_map_add_one__final_spec:
  "mono_inc indices \<Longrightarrow> mono_inc (map (\<lambda>index. index+1) indices)"
  by (induction indices) (auto simp: mono_inc_cons mono_inc_nil list_all_iff)

lemma mono_inc_map_sub_one__final_spec:
  "mono_inc indices \<Longrightarrow> mono_inc (map (\<lambda>index. index-1) indices)"
  by (induction indices) (auto simp: mono_inc_cons mono_inc_nil list_all_iff)

lemma indexed_mapping_indices_nonnegative__final_spec:
  "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) indices digits
    \<Longrightarrow> list_all (\<lambda>index. 0 \<le> index) indices"
  by (induction rule: list_all2_induct) auto

lemma indexed_mapping_lift_source__final_spec:
  assumes "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) indices digits"
  shows "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (head#source_text) \<and> digit = Znth index (head#source_text) 0)
    (map (\<lambda>index. index+1) indices) digits"
  using assms by induction (auto simp: Znth_cons)

lemma indexed_mapping_shift_source__final_spec:
  assumes "list_all (\<lambda>index. 0 < index) indices"
    "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (head#source_text) \<and> digit = Znth index (head#source_text) 0) indices digits"
  shows "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0)
    (map (\<lambda>index. index-1) indices) digits"
  using assms(2,1) by induction (auto simp: Znth_cons)

lemma indexed_mapping_count_occ_le__final_spec:
  fixes source_text indices digits :: "int list"
  assumes "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) indices digits"
    "mono_inc indices"
  shows "count_list digits val \<le> count_list source_text val"
  using assms
proof (induction source_text arbitrary: indices digits)
  case Nil
  then have "indices = [] \<and> digits = []" by (cases indices; cases digits) auto
  then show ?case by simp
next
  case (Cons head source_text)
  note source_prems = Cons.prems
  note source_IH = Cons.IH
  show ?case
  proof (cases indices)
    case Nil
    then show ?thesis using source_prems by simp
  next
    case (Cons index tail)
    obtain digit rest where ds: "digits = digit#rest" and hd:
      "0 \<le> index" "index < Zlength (head#source_text)" "digit = Znth index (head#source_text) 0"
      and tl: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (head#source_text) \<and> digit = Znth index (head#source_text) 0) tail rest"
      using source_prems(1) unfolding Cons by (cases digits) auto
    have mono: "mono_inc tail" and greater: "list_all (\<lambda>other. index < other) tail"
      using source_prems(2) unfolding Cons mono_inc_cons by auto
    show ?thesis
    proof (cases "index = 0")
      case True
      have pos: "list_all (\<lambda>other. 0 < other) tail" using greater True by simp
      have shifted: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0)
          (map (\<lambda>index. index-1) tail) rest"
        by (rule indexed_mapping_shift_source__final_spec[OF pos tl])
      have "count_list rest val \<le> count_list source_text val"
        by (rule source_IH[OF shifted mono_inc_map_sub_one__final_spec[OF mono]])
      then show ?thesis using hd(3) True unfolding ds by (simp add: Znth0_cons)
    next
      case False
      have pos: "list_all (\<lambda>other. 0 < other) indices"
        using hd(1) greater False Cons by (auto simp: list_all_iff)
      have shifted: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0)
          (map (\<lambda>index. index-1) indices) digits"
        by (rule indexed_mapping_shift_source__final_spec[OF pos source_prems(1)])
      have "count_list digits val \<le> count_list source_text val"
        by (rule source_IH[OF shifted mono_inc_map_sub_one__final_spec[OF source_prems(2)]])
      then show ?thesis by simp
    qed
  qed
qed

lemma indexed_mapping_after_first__final_spec:
  fixes before after indices selected :: "int list"
  assumes "49 \<notin> set before"
    "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (before @ 49#after) \<and> digit = Znth index (before @ 49#after) 0) indices (49#selected)"
    "mono_inc indices"
  shows "\<exists>selected_indices. list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength after \<and> digit = Znth index after 0) selected_indices selected \<and> mono_inc selected_indices"
  using assms
proof (induction before arbitrary: indices)
  case Nil
  obtain index tail where ids: "indices = index#tail" and hd: "0 \<le> index"
    and tl: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (49#after) \<and> digit = Znth index (49#after) 0) tail selected"
    using Nil.prems(2) by (cases indices) auto
  have mono: "mono_inc tail" and gt: "list_all (\<lambda>other. index < other) tail"
    using Nil.prems(3) ids by (auto simp: mono_inc_cons)
  have pos: "list_all (\<lambda>other. 0 < other) tail"
    using hd gt by (auto simp: list_all_iff)
  show ?case using indexed_mapping_shift_source__final_spec[OF pos tl]
    mono_inc_map_sub_one__final_spec[OF mono] by blast
next
  case (Cons head before)
  obtain index tail where ids: "indices = index#tail" and hd:
    "0 \<le> index" "49 = Znth index (head#before @ 49#after) 0"
    using Cons.prems(2) by (cases indices) auto
  have idx: "0 < index" using hd Cons.prems(1) by (cases "index = 0") (auto simp: Znth0_cons)
  have pos: "list_all (\<lambda>other. 0 < other) indices"
    using Cons.prems(3) idx ids by (auto simp: mono_inc_cons list_all_iff)
  have mp0: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (head#(before @ 49#after)) \<and>
      digit = Znth index (head#(before @ 49#after)) 0) indices (49#selected)"
    using Cons.prems(2) by simp
  have shifted: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (before @ 49#after) \<and> digit = Znth index (before @ 49#after) 0)
    (map (\<lambda>index. index-1) indices) (49#selected)"
    by (rule indexed_mapping_shift_source__final_spec[OF pos mp0])
  show ?case by (rule Cons.IH[OF _ shifted mono_inc_map_sub_one__final_spec[OF Cons.prems(3)]])
    (use Cons.prems(1) in simp)
qed

lemma indexed_mapping_repeat_from_count__final_spec:
  fixes source_text :: "int list"
  assumes "n \<le> count_list source_text val"
  shows "\<exists>indices. list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) indices (replicate n val) \<and> mono_inc indices"
  using assms
proof (induction source_text arbitrary: n)
  case Nil
  then show ?case by (auto simp: mono_inc_nil)
next
  case (Cons head source_text)
  show ?case
  proof (cases n)
    case 0
    then show ?thesis by (auto simp: mono_inc_nil)
  next
    case (Suc m)
    show ?thesis
    proof (cases "head = val")
      case True
      have ct: "m \<le> count_list source_text val" using Cons.prems Suc True by simp
      obtain indices where mp: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) indices (replicate m val)"
        and mono: "mono_inc indices" using Cons.IH[OF ct] by blast
      have pos: "list_all (\<lambda>i. 0 < i) (map (\<lambda>i. i+1) indices)"
        using indexed_mapping_indices_nonnegative__final_spec[OF mp] by (auto simp: list_all_iff)
      have mp': "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (head#source_text) \<and> digit = Znth index (head#source_text) 0)
        (0#map (\<lambda>index. index+1) indices) (replicate n val)"
        using indexed_mapping_lift_source__final_spec[OF mp, where head=head] True Suc
        by (simp add: Znth0_cons)
      have mono': "mono_inc (0#map (\<lambda>index. index+1) indices)"
        using pos mono_inc_map_add_one__final_spec[OF mono] by (simp add: mono_inc_cons)
      show ?thesis using mp' mono' by blast
    next
      case False
      have ct: "n \<le> count_list source_text val" using Cons.prems False by simp
      obtain indices where mp: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) indices (replicate n val)"
        and mono: "mono_inc indices" using Cons.IH[OF ct] by blast
      show ?thesis using indexed_mapping_lift_source__final_spec[OF mp, where head=head]
        mono_inc_map_add_one__final_spec[OF mono] by blast
    qed
  qed
qed

lemma indexed_mapping_under_prefix__final_spec:
  fixes prefix source_text indices digits :: "int list"
  assumes "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) indices digits" "mono_inc indices"
  shows "\<exists>lifted_indices. list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (prefix@source_text) \<and> digit = Znth index (prefix@source_text) 0) lifted_indices digits \<and> mono_inc lifted_indices"
proof (induction prefix)
  case Nil
  then show ?case using assms by auto
next
  case (Cons head prefix)
  then obtain ids where mp: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (prefix@source_text) \<and> digit = Znth index (prefix@source_text) 0) ids digits"
    and mono: "mono_inc ids" by blast
  show ?case using indexed_mapping_lift_source__final_spec[OF mp, where head=head]
    mono_inc_map_add_one__final_spec[OF mono] by auto
qed

lemma chosen_divisible64_forces_six_source_zeros__final_spec:
  assumes chars: "\<forall>j. 0 \<le> j \<and> j < Zlength source_text \<longrightarrow> Znth j source_text 0 = 48 \<or> Znth j source_text 0 = 49"
    and chosen: "ChosenBinaryDigits source_text indices digits" and pos: "BinaryValue digits > 0"
    and div: "64 dvd BinaryValue digits" and scan: "PrefixScan source_text seen_one zero_count"
  shows "6 \<le> zero_count"
proof -
  have mp: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) indices digits"
    and mono: "mono_inc indices" using chosen by (auto simp: ChosenBinaryDigits_def)
  have bits: "list_all (\<lambda>d. d = 48 \<or> d = 49) digits" by (rule chosen_digits_are_bits__final_spec[OF chars mp])
  obtain prefix where ds: "digits = prefix @ [48,48,48,48,48,48]" and pp: "BinaryValue prefix > 0"
    using binary_divisible64_has_six_zero_suffix__final_spec[OF bits pos div] by blast
  have "49 \<in> set prefix" by (rule binary_positive_contains_one__final_spec[OF _ pp]) (use bits ds in auto)
  then obtain left right where pr: "prefix = left @ 49#right" by (meson split_list)
  obtain left_ids suffix_ids where ids: "indices = left_ids @ suffix_ids"
    and sm: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0)
      suffix_ids (49#(right @ [48,48,48,48,48,48]))"
    using mp unfolding ds pr append_assoc by (auto simp: list_all2_append2)
  have smono: "mono_inc suffix_ids" using mono unfolding ids mono_inc_iff_ind mono_inc_ind_app by blast
  obtain one_id rest_ids where hd: "0 \<le> one_id" "one_id < Zlength source_text" "49 = Znth one_id source_text 0"
    using sm by (cases suffix_ids) auto
  have ix: "nat one_id < length source_text" using hd(1,2) by simp
  have member: "source_text ! nat one_id \<in> set source_text" by (rule nth_mem[OF ix])
  have eq49: "49 = source_text ! nat one_id" using hd(3) ix by (simp add: Znth_def)
  have in49: "49 \<in> set source_text" using member eq49 by metis
  obtain before after where tx: "source_text = before @ 49#after" and no: "49 \<notin> set before"
    and z: "zero_count = int (count_list after 48)" using scan in49 by (auto simp: PrefixScan_def)
  have sm': "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (before @ 49#after) \<and>
      digit = Znth index (before @ 49#after) 0) suffix_ids (49#(right @ [48,48,48,48,48,48]))"
    using sm tx by simp
  obtain after_ids where am: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength after \<and> digit = Znth index after 0)
      after_ids (right @ [48,48,48,48,48,48])" and amo: "mono_inc after_ids"
    using indexed_mapping_after_first__final_spec[OF no sm' smono] by blast
  have ct: "count_list (right @ [48,48,48,48,48,48]) 48 \<le> count_list after 48"
    by (rule indexed_mapping_count_occ_le__final_spec[OF am amo])
  show ?thesis using ct z by simp
qed

lemma six_source_zeros_choose_64__final_spec:
  assumes "PrefixScan source_text seen_one zero_count" "6 \<le> zero_count"
  shows "\<exists>indices. ChosenBinaryDigits source_text indices [49,48,48,48,48,48,48] \<and> BinaryValue [49,48,48,48,48,48,48] = 64"
proof -
  obtain before after where tx: "source_text = before @ 49#after" and ct: "6 \<le> count_list after 48"
    using assms by (auto simp: PrefixScan_def)
  obtain ids where mp: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength after \<and> digit = Znth index after 0) ids (replicate 6 48)"
    and mono: "mono_inc ids" using indexed_mapping_repeat_from_count__final_spec[OF ct] by blast
  have mp': "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength (49#after) \<and> digit = Znth index (49#after) 0)
    (0#map (\<lambda>i. i+1) ids) [49,48,48,48,48,48,48]"
    using indexed_mapping_lift_source__final_spec[OF mp, where head=49] by (simp add: Znth0_cons numeral_eq_Suc)
  have mono': "mono_inc (0#map (\<lambda>i. i+1) ids)"
    using indexed_mapping_indices_nonnegative__final_spec[OF mp] mono_inc_map_add_one__final_spec[OF mono]
    by (auto simp: mono_inc_cons list_all_iff)
  obtain lifted where lm: "list_all2 (\<lambda>index digit. 0 \<le> index \<and> index < Zlength source_text \<and> digit = Znth index source_text 0) lifted [49,48,48,48,48,48,48]"
    and lmono: "mono_inc lifted"
    using indexed_mapping_under_prefix__final_spec[OF mp' mono', where prefix=before] tx by blast
  have "ChosenBinaryDigits source_text lifted [49,48,48,48,48,48,48]"
    using lm lmono list_all2_lengthD[OF lm] by (auto simp: ChosenBinaryDigits_def)
  then show ?thesis by (auto simp: BinaryValue_def)
qed

end
