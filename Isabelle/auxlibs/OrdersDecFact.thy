theory OrdersDecFact
  imports Main
begin

datatype (plugins del: "quickcheck") order_decision = order_lt | order_gt | order_eq

locale OrderedTypeFullFacts_Sig =
  fixes equivalent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and less :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and compare :: "'a \<Rightarrow> 'a \<Rightarrow> order_decision"
    and eq_dec :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes equivalent_equiv: "equivp equivalent"
    and less_irrefl: "\<not> less x x"
    and less_trans: "less x y \<Longrightarrow> less y z \<Longrightarrow> less x z"
    and less_proper:
      "equivalent x x' \<Longrightarrow> equivalent y y' \<Longrightarrow>
       (less x y \<longleftrightarrow> less x' y')"
    and lt_total: "less x y \<or> equivalent x y \<or> less y x"
    and compare_spec:
      "(compare x y = order_lt \<longleftrightarrow> less x y) \<and>
       (compare x y = order_eq \<longleftrightarrow> equivalent x y) \<and>
       (compare x y = order_gt \<longleftrightarrow> less y x)"
    and eq_dec_spec: "eq_dec x y \<longleftrightarrow> equivalent x y"
begin

definition less_eq :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "less_eq x y \<longleftrightarrow> less x y \<or> equivalent x y"

lemma equivalent_refl [simp]: "equivalent x x"
  using equivalent_equiv by (auto simp: equivp_def reflp_def)

lemma equivalent_sym: "equivalent x y \<Longrightarrow> equivalent y x"
  using equivalent_equiv by (auto simp: equivp_def symp_def)

lemma less_not_equivalent: "less x y \<Longrightarrow> \<not> equivalent x y"
proof
  assume xy: "less x y" and eq: "equivalent x y"
  have "less x x" using less_proper[OF equivalent_refl equivalent_sym[OF eq]] xy by simp
  then show False using less_irrefl by blast
qed

end


locale OrderedTypeFullDecFacts = OrderedTypeFullFacts_Sig
begin

definition dec :: "'a \<Rightarrow> 'a \<Rightarrow> order_decision" where
  "dec x y = compare x y"

lemma dec_cases:
  "(dec x y = order_lt \<and> less x y) \<or>
   (dec x y = order_gt \<and> less y x) \<or>
   (dec x y = order_eq \<and> equivalent x y)"
  using compare_spec[of x y]
  by (cases "compare x y"; auto simp: dec_def)

definition lt_dec where "lt_dec x y \<longleftrightarrow> dec x y = order_lt"
definition le_dec where "le_dec x y \<longleftrightarrow> dec x y \<noteq> order_gt"
definition gt_dec where "gt_dec x y \<longleftrightarrow> dec x y = order_gt"
definition ge_dec where "ge_dec x y \<longleftrightarrow> dec x y \<noteq> order_lt"
definition lt_ge_dec where "lt_ge_dec x y \<longleftrightarrow> dec x y = order_lt"

definition lt_le_dec where "lt_le_dec x y \<longleftrightarrow> dec x y = order_lt"

lemma lt_le_dec_spec:
  "lt_le_dec x y \<longleftrightarrow> less x y"
  "\<not> lt_le_dec x y \<longleftrightarrow> less_eq y x"
  using compare_spec[of x y] compare_spec[of y x] lt_total[of x y]
    less_not_equivalent[of x y] less_trans[of x y x] less_irrefl[of x]
  by (auto simp: lt_le_dec_def dec_def less_eq_def equivalent_sym)

definition le_gt_dec where "le_gt_dec x y \<longleftrightarrow> dec x y \<noteq> order_gt"
definition gt_le_dec where "gt_le_dec x y \<longleftrightarrow> dec x y = order_gt"
definition ge_lt_dec where "ge_lt_dec x y \<longleftrightarrow> dec x y \<noteq> order_lt"

lemma lt_dec_spec [simp]: "lt_dec x y \<longleftrightarrow> less x y"
  using dec_cases[of x y] compare_spec[of x y]
  by (auto simp: lt_dec_def dec_def split: order_decision.splits)

lemma le_dec_spec [simp]: "le_dec x y \<longleftrightarrow> less_eq x y"
  using dec_cases[of x y] compare_spec[of x y]
  by (auto simp: le_dec_def less_eq_def dec_def split: order_decision.splits)

lemma gt_dec_spec [simp]: "gt_dec x y \<longleftrightarrow> less y x"
  using dec_cases[of x y] compare_spec[of x y]
  by (auto simp: gt_dec_def dec_def split: order_decision.splits)

lemma ge_dec_spec [simp]: "ge_dec x y \<longleftrightarrow> less_eq y x"
  using dec_cases[of x y] compare_spec[of x y]
  by (auto simp: ge_dec_def less_eq_def dec_def split: order_decision.splits
      dest: equivalent_sym)

end


definition linorder_compare :: "'a::linorder \<Rightarrow> 'a \<Rightarrow> order_decision" where
  "linorder_compare x y = (if x < y then order_lt else if x = y then order_eq else order_gt)"

interpretation HOL_OrderedTypeFull: OrderedTypeFullFacts_Sig "(=)" "(<)"
  linorder_compare "(=)"
  by standard (auto simp: equivp_def linorder_compare_def)

interpretation HOL_OrderedTypeFullDec: OrderedTypeFullDecFacts "(=)" "(<)"
  linorder_compare "(=)"
  by unfold_locales

abbreviation dec where "dec \<equiv> HOL_OrderedTypeFullDec.dec"
abbreviation lt_dec where "lt_dec \<equiv> HOL_OrderedTypeFullDec.lt_dec"
abbreviation le_dec where "le_dec \<equiv> HOL_OrderedTypeFullDec.le_dec"
abbreviation gt_dec where "gt_dec \<equiv> HOL_OrderedTypeFullDec.gt_dec"
abbreviation ge_dec where "ge_dec \<equiv> HOL_OrderedTypeFullDec.ge_dec"
abbreviation lt_ge_dec where "lt_ge_dec \<equiv> HOL_OrderedTypeFullDec.lt_ge_dec"
abbreviation le_gt_dec where "le_gt_dec \<equiv> HOL_OrderedTypeFullDec.le_gt_dec"
abbreviation gt_le_dec where "gt_le_dec \<equiv> HOL_OrderedTypeFullDec.gt_le_dec"
abbreviation ge_lt_dec where "ge_lt_dec \<equiv> HOL_OrderedTypeFullDec.ge_lt_dec"

end
