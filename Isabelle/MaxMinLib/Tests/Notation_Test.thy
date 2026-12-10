theory Notation_Test
  imports MaxMin_Test
begin

lemma standard_order_outside_source_context:
  "((\<le>) :: int \<Rightarrow> int \<Rightarrow> bool) = Orderings.less_eq"
  "((\<ge>) :: int \<Rightarrow> int \<Rightarrow> bool) = Orderings.greater_eq"
  by (rule refl)+

lemma standard_reverse_order_infix: "(1::int) \<ge> 0" by simp

context includes maxmin_predicate_syntax
begin

lemma predicate_set_syntax:
  "(x \<in> P) \<longleftrightarrow> P x"
  "(P \<union> Q) = Sets.lift_union (\<or>) P Q"
  "(\<emptyset> :: 'a \<Rightarrow> bool) = (\<lambda>_. False)"
  "(P \<approx> Q) \<longleftrightarrow> Sets.lift_equiv (=) P Q"
  "[a]\<^sub>p = (\<lambda>x. a = x)"
  by (rule refl)+

end

lemma native_HOL_sets_restored:
  "(1::int) \<in> ({1} \<union> {})" by simp

context
  includes maxmin_syntax
begin

lemma order_syntax:
  "(a \<le>[(\<le>)] b) \<longleftrightarrow> (a::int) \<le> b"
  "(a \<ge>[(\<le>)] b) \<longleftrightarrow> (b::int) \<le> a"
  by (rule refl)+

lemma max_binders:
  "(n is-the-max-of[(\<le>)] f x in-which x satisfies P x) \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>) P f n"
  "(n is-the-max-of[(\<le>)] f (x,y) in-which (x,y) satisfies P (x,y)) \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>) P f n"
  "(n is-the-max-of[(\<le>)] f x in-which x satisfies P x with-default d) \<longleftrightarrow>
    MaxMin.max_value_of_subset_with_default (\<le>) P f d n"
  "(n is-the-max-of[(\<le>)] f (x,y) in-which (x,y) satisfies P (x,y) with-default d) \<longleftrightarrow>
    MaxMin.max_value_of_subset_with_default (\<le>) P f d n"
  by (simp_all only: case_prod_eta)

lemma min_binders:
  "(n is-the-min-of[(\<le>)] f x in-which x satisfies P x) \<longleftrightarrow>
    MaxMin.min_value_of_subset (\<le>) P f n"
  "(n is-the-min-of[(\<le>)] f (x,y) in-which (x,y) satisfies P (x,y)) \<longleftrightarrow>
    MaxMin.min_value_of_subset (\<le>) P f n"
  "(n is-the-min-of[(\<le>)] f x in-which x satisfies P x with-default d) \<longleftrightarrow>
    MaxMin.min_value_of_subset_with_default (\<le>) P f d n"
  "(n is-the-min-of[(\<le>)] f (x,y) in-which (x,y) satisfies P (x,y) with-default d) \<longleftrightarrow>
    MaxMin.min_value_of_subset_with_default (\<le>) P f d n"
  by (simp_all only: case_prod_eta)

lemma predicate_binders:
  "(the-max-of[(\<le>)] f x in-which x satisfies P x) =
    MaxMin.max_value_of_subset (\<le>) P f"
  "(the-max-of[(\<le>)] f (x,y) in-which (x,y) satisfies P (x,y)) =
    MaxMin.max_value_of_subset (\<le>) P f"
  "(the-min-of[(\<le>)] f x in-which x satisfies P x) =
    MaxMin.min_value_of_subset (\<le>) P f"
  "(the-min-of[(\<le>)] f (x,y) in-which (x,y) satisfies P (x,y)) =
    MaxMin.min_value_of_subset (\<le>) P f"
  by (simp_all only: case_prod_eta)

lemma quoted_max_binders:
  "(n is-the-max-of[R] f (x,y) in-which ' (x,y) satisfies P (x,y)) \<longleftrightarrow>
    MaxMin.max_value_of_subset R P f n"
  "(n is-the-max-of[R] f (x,y) in-which ' (x,y) satisfies P (x,y) with-default d) \<longleftrightarrow>
    MaxMin.max_value_of_subset_with_default R P f d n"
  by (simp_all only: case_prod_eta)

lemma quoted_min_binders:
  "(n is-the-min-of[R] f (x,y) in-which ' (x,y) satisfies P (x,y)) \<longleftrightarrow>
    MaxMin.min_value_of_subset R P f n"
  "(n is-the-min-of[R] f (x,y) in-which ' (x,y) satisfies P (x,y) with-default d) \<longleftrightarrow>
    MaxMin.min_value_of_subset_with_default R P f d n"
  by (simp_all only: case_prod_eta)

lemma quoted_predicate_binders:
  "(the-max-of[R] f (x,y) in-which ' (x,y) satisfies P (x,y)) =
    MaxMin.max_value_of_subset R P f"
  "(the-min-of[R] f (x,y) in-which ' (x,y) satisfies P (x,y)) =
    MaxMin.min_value_of_subset R P f"
  by (simp_all only: case_prod_eta)

lemma nested_pattern:
  "(n is-the-max-of[R] f (x,(y,z)) in-which ' (x,(y,z)) satisfies P (x,(y,z))) \<longleftrightarrow>
    MaxMin.max_value_of_subset R P f n"
proof -
  have p: "(\<lambda>(x,(y,z)). P (x,(y,z))) = P"
    by (rule ext) (auto split: prod.splits)
  have f: "(\<lambda>(x,(y,z)). f (x,(y,z))) = f"
    by (rule ext) (auto split: prod.splits)
  show ?thesis using p f by simp
qed

lemma default_is_outside_pattern_scope:
  "(n is-the-min-of[(\<le>)] x in-which ' (x,y) satisfies x \<le> y with-default (x::int)) \<longleftrightarrow>
    MaxMin.min_value_of_subset_with_default (\<le>) (\<lambda>(u,v). u \<le> v) (\<lambda>(u,v). u) x n"
  by (rule refl)

lemma independent_relations:
  "(n is-the-max-of[R] f x in-which x satisfies P x) \<longleftrightarrow>
    MaxMin.max_value_of_subset R P f n"
  "(n is-the-max-of[S] f x in-which x satisfies P x) \<longleftrightarrow>
    MaxMin.max_value_of_subset S P f n"
  by (rule refl)+

end



end
