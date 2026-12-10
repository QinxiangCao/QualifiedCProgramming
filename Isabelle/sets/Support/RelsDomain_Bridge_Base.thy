theory RelsDomain_Bridge_Base
  imports "../SetProd"
begin

locale pre_rels_properties_core =
  fixes concat_aux :: "'r \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 't"
    and unionR :: "'r \<Rightarrow> 'r \<Rightarrow> 'r"
    and unionS :: "'s \<Rightarrow> 's \<Rightarrow> 's"
    and unionT :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equivT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and includedR :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and includedS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and includedT :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes Rels_concat_union_distr_r_aux:
      "equivT (concat_aux (unionR x1 x2) y a)
        (unionT (concat_aux x1 y a) (concat_aux x2 y a))"
    and Rels_concat_union_distr_l_aux:
      "equivT (concat_aux x (unionS y1 y2) a)
        (unionT (concat_aux x y1 a) (concat_aux x y2 a))"
    and Rels_concat_mono_aux:
      "includedR x x' \<Longrightarrow> includedS y y' \<Longrightarrow>
        includedT (concat_aux x y a) (concat_aux x' y' a)"

locale derived_rels_sets_core =
  fixes union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes Sets_equiv_Sets_included:
      "equiv x y \<longleftrightarrow> (included x y \<and> included y x)"
    and Sets_included_trans:
      "included x y \<Longrightarrow> included y z \<Longrightarrow> included x z"
    and Sets_included_union1: "included x (union x y)"
    and Sets_included_union2: "included y (union x y)"
    and Sets_union_included:
      "included x z \<Longrightarrow> included y z \<Longrightarrow> included (union x y) z"
    and Sets_union_mono:
      "included x x' \<Longrightarrow> included y y' \<Longrightarrow>
        included (union x y) (union x' y')"
    and Sets_included_indexed_union:
      "\<And>(F :: 'i \<Rightarrow> 't) i. included (F i) (indexed_union F)"
    and Sets_indexed_union_included:
      "\<And>(F :: 'i \<Rightarrow> 't) y.
        (\<And>i. included (F i) y) \<Longrightarrow> included (indexed_union F) y"
    and Sets_indexed_union_mono:
      "\<And>(F :: 'i \<Rightarrow> 't) (G :: 'i \<Rightarrow> 't).
        (\<And>i. included (F i) (G i)) \<Longrightarrow>
        included (indexed_union F) (indexed_union G)"

locale lift_rels_sets_core =
  fixes prop_inj :: "bool \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and indexed_union1 :: "('i1 \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union2 :: "('i2 \<Rightarrow> 't) \<Rightarrow> 't"
  assumes Sets_equiv_refl: "equiv x x"
    and Sets_equiv_trans:
      "equiv x y \<Longrightarrow> equiv y z \<Longrightarrow> equiv x z"
    and Sets_equiv_Sets_included:
      "equiv x y \<longleftrightarrow> (included x y \<and> included y x)"
    and Sets_included_refl: "included x x"
    and Sets_included_trans:
      "included x y \<Longrightarrow> included y z \<Longrightarrow> included x z"
    and Sets_included_union1: "included x (union x y)"
    and Sets_included_union2: "included y (union x y)"
    and Sets_union_included:
      "included x z \<Longrightarrow> included y z \<Longrightarrow> included (union x y) z"
    and Sets_union_mono:
      "included x x' \<Longrightarrow> included y y' \<Longrightarrow>
        included (union x y) (union x' y')"
    and Sets_intersect_mono:
      "included x x' \<Longrightarrow> included y y' \<Longrightarrow>
        included (intersect x y) (intersect x' y')"
    and Sets_intersect_congr:
      "equiv x x' \<Longrightarrow> equiv y y' \<Longrightarrow>
        equiv (intersect x y) (intersect x' y')"
    and Sets_intersect_union_distr_l:
      "equiv (intersect x (union y z))
        (union (intersect x y) (intersect x z))"
    and Sets_included_indexed_union1:
      "included (F1 i1) (indexed_union1 F1)"
    and Sets_indexed_union1_included:
      "(\<And>i1. included (F1 i1) y1) \<Longrightarrow> included (indexed_union1 F1) y1"
    and Sets_indexed_union1_mono:
      "(\<And>i1. included (F1 i1) (G1 i1)) \<Longrightarrow>
        included (indexed_union1 F1) (indexed_union1 G1)"
    and Sets_included_indexed_union2:
      "included (F2 i2) (indexed_union2 F2)"
    and Sets_indexed_union2_included:
      "(\<And>i2. included (F2 i2) y2) \<Longrightarrow> included (indexed_union2 F2) y2"
    and Sets_indexed_union2_mono:
      "(\<And>i2. included (F2 i2) (G2 i2)) \<Longrightarrow>
        included (indexed_union2 F2) (indexed_union2 G2)"
text \<open>Shared minimal interfaces used by the three lifted relation receipts.\<close>

end
