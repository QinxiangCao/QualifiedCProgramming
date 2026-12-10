theory STS_Carrier_Sets imports Main begin

text \<open>Representation support, not a Rocq declaration target. The host
  element type is nonempty; its represented carrier may be empty. The set
  representation type contains exactly the subsets of that carrier.\<close>

locale Carrier_Set_Operations =
  fixes carrier :: "'a set"
    and decode :: "'r \<Rightarrow> 'a set"
    and encode :: "'a set \<Rightarrow> 'r"
begin
definition rep_empty :: 'r where "rep_empty = encode {}"
definition rep_full :: 'r where "rep_full = encode carrier"
definition rep_union :: "'r \<Rightarrow> 'r \<Rightarrow> 'r" where
  "rep_union a b = encode (decode a \<union> decode b)"
definition rep_inter :: "'r \<Rightarrow> 'r \<Rightarrow> 'r" where
  "rep_inter a b = encode (decode a \<inter> decode b)"
definition rep_complement :: "'r \<Rightarrow> 'r" where
  "rep_complement a = encode (carrier - decode a)"
end

locale Carrier_Set_Representation = Carrier_Set_Operations carrier decode encode
  for carrier :: "'a set" and decode :: "'r \<Rightarrow> 'a set" and encode :: "'a set \<Rightarrow> 'r" +
  assumes decode_valid: "decode a \<subseteq> carrier"
    and decode_encode: "X \<subseteq> carrier \<Longrightarrow> decode (encode X) = X"
    and encode_decode: "encode (decode a) = a"
begin
lemma decode_injective: "decode a = decode b \<longleftrightarrow> a = b"
  using encode_decode by metis
lemma decode_empty: "decode rep_empty = {}"
  unfolding rep_empty_def by (rule decode_encode) simp
lemma decode_full: "decode rep_full = carrier"
  unfolding rep_full_def by (rule decode_encode) simp
lemma decode_union: "decode (rep_union a b) = decode a \<union> decode b"
  unfolding rep_union_def by (rule decode_encode) (use decode_valid in blast)
lemma decode_inter: "decode (rep_inter a b) = decode a \<inter> decode b"
  unfolding rep_inter_def by (rule decode_encode) (use decode_valid in blast)
lemma decode_complement: "decode (rep_complement a) = carrier - decode a"
  unfolding rep_complement_def by (rule decode_encode) blast
lemma member_valid: "x \<in> decode a \<Longrightarrow> x \<in> carrier"
  using decode_valid by blast
lemma empty_carrier_unique:
  "carrier = {} \<Longrightarrow> a = rep_empty"
  using decode_valid decode_empty decode_injective by blast
lemma union_assoc: "rep_union (rep_union a b) c = rep_union a (rep_union b c)"
  by (rule decode_injective[THEN iffD1]) (simp only: decode_union Un_assoc)
lemma union_comm: "rep_union a b = rep_union b a"
  by (rule decode_injective[THEN iffD1]) (simp only: decode_union Un_commute)
lemma inter_assoc: "rep_inter (rep_inter a b) c = rep_inter a (rep_inter b c)"
  by (rule decode_injective[THEN iffD1]) (simp only: decode_inter Int_assoc)
lemma inter_comm: "rep_inter a b = rep_inter b a"
  by (rule decode_injective[THEN iffD1]) (simp only: decode_inter Int_commute)
lemma union_empty: "rep_union a rep_empty = a"
  by (rule decode_injective[THEN iffD1]) (simp add: decode_union decode_empty)
lemma inter_full: "rep_inter a rep_full = a"
  by (rule decode_injective[THEN iffD1]) (use decode_valid in \<open>auto simp: decode_inter decode_full\<close>)
lemma full_complement: "rep_union a (rep_complement a) = rep_full"
  by (rule decode_injective[THEN iffD1]) (use decode_valid in \<open>auto simp: decode_union decode_complement decode_full\<close>)
end

lemma full_carrier_representation:
  "Carrier_Set_Representation (UNIV::'a set) id id"
  by unfold_locales auto

lemma empty_carrier_representation:
  "Carrier_Set_Representation ({}::'a set) (\<lambda>(_::unit). {}) (\<lambda>_. ())"
  by unfold_locales auto

text \<open>These are proved representation obligations, not assumptions
  about memory, transitions, token ownership, or a particular C architecture.\<close>
end
