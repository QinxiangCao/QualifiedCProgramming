theory BstKeyValue
  imports AUXLib.OrdersDecFact
begin

text \<open>Keys and values are independent HOL carriers. Comparison is an
  explicit three-result operation, not the CompCert comparison opcode. Two
  interpretations may order the same carrier differently; there is no global
  order instance. HOL's nonempty-type representation condition applies.\<close>

locale BstKeyValueSig =
  fixes key_lt :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and key_compare :: "'key \<Rightarrow> 'key \<Rightarrow> order_decision"
    and key_eq_dec :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and key_le :: "'key \<Rightarrow> 'key \<Rightarrow> bool"
    and value_eq_dec :: "'value \<Rightarrow> 'value \<Rightarrow> bool"
  assumes key_lt_irrefl: "\<not> key_lt x x"
    and key_lt_trans: "key_lt x y \<Longrightarrow> key_lt y z \<Longrightarrow> key_lt x z"
    and key_compare_spec: "case key_compare x y of
      order_lt \<Rightarrow> key_lt x y | order_eq \<Rightarrow> x = y | order_gt \<Rightarrow> key_lt y x"
    and key_eq_dec_spec: "key_eq_dec x y \<longleftrightarrow> x = y"
    and key_le_lteq: "key_le x y \<longleftrightarrow> key_lt x y \<or> x = y"
    and value_eq_dec_spec: "value_eq_dec v w \<longleftrightarrow> v = w"
begin

lemma key_lt_compat:
  "x = x' \<Longrightarrow> y = y' \<Longrightarrow> (key_lt x y \<longleftrightarrow> key_lt x' y')"
  by simp

lemma key_lt_asymm: "key_lt x y \<Longrightarrow> \<not> key_lt y x"
  using key_lt_irrefl key_lt_trans by blast

lemma key_trichotomy: "key_lt x y \<or> x = y \<or> key_lt y x"
  using key_compare_spec[of x y] by (cases "key_compare x y"; auto)

lemma compare_iff:
  "(key_compare x y = order_lt \<longleftrightarrow> key_lt x y) \<and>
   (key_compare x y = order_eq \<longleftrightarrow> x = y) \<and>
   (key_compare x y = order_gt \<longleftrightarrow> key_lt y x)"
  using key_compare_spec[of x y] key_lt_asymm key_lt_irrefl
  by (cases "key_compare x y"; auto)

sublocale Key: OrderedTypeFullDecFacts "(=)" key_lt key_compare key_eq_dec
  by unfold_locales
    (auto intro: key_lt_trans simp: key_lt_irrefl key_trichotomy compare_iff key_eq_dec_spec equivp_def)

end

interpretation BstZKeyValue: BstKeyValueSig "(<) :: int \<Rightarrow> int \<Rightarrow> bool"
  "\<lambda>x y. if x < y then order_lt else if x = y then order_eq else order_gt"
  "(=) :: int \<Rightarrow> int \<Rightarrow> bool" "(\<le>) :: int \<Rightarrow> int \<Rightarrow> bool"
  "(=) :: int \<Rightarrow> int \<Rightarrow> bool"
  by unfold_locales (auto split: if_splits)

end
