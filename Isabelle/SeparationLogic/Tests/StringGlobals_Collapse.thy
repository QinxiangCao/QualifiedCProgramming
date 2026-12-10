theory StringGlobals_Collapse imports "HOL-Library.Code_Target_Nat" begin

text \<open>Diagnostic only. Source contracts are explicit theorem premises, never production axioms.\<close>

definition AsciiToZ :: "char \<Rightarrow> int" where "AsciiToZ c = int (of_char c :: nat)"
definition valid_char :: "int \<Rightarrow> bool" where "valid_char z \<longleftrightarrow> 0<z \<and> z<256"
definition valid_string :: "int list \<Rightarrow> bool" where "valid_string s \<longleftrightarrow> list_all valid_char s"
definition StringLength :: "string \<Rightarrow> int" where "StringLength s = int (length s)"
fun StringToList_nat :: "string \<Rightarrow> nat \<Rightarrow> int list" where
  "StringToList_nat s 0 = []"
| "StringToList_nat [] (Suc n) = 0 # StringToList_nat [] n"
| "StringToList_nat (c#s) (Suc n) = AsciiToZ c # StringToList_nat s n"
definition StringToList :: "string \<Rightarrow> int \<Rightarrow> int list" where "StringToList s n = StringToList_nat s (nat n)"
definition valid_stringLit :: "string \<Rightarrow> bool" where "valid_stringLit s \<longleftrightarrow> valid_string (StringToList s (StringLength s))"
definition nul_literal :: string where "nul_literal = [char_of (0::nat)]"
lemma nul_literal_invalid: "\<not> valid_stringLit nul_literal"
  by (simp add: valid_stringLit_def valid_string_def StringToList_def StringLength_def nul_literal_def AsciiToZ_def valid_char_def)

definition source_sep :: "('m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> 'm set \<Rightarrow> 'm set \<Rightarrow> 'm set" where
  "source_sep J P Q = {w. \<exists>w1 w2. J w1 w2 w \<and> w1\<in>P \<and> w2\<in>Q}"
definition source_literal_store :: "(int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> 'm set) \<Rightarrow> int \<Rightarrow> string \<Rightarrow> 'm set" where
  "source_literal_store C p s = {w. valid_stringLit s \<and> w\<in>C p (StringLength s+1) (StringToList s (StringLength s+1))}"

theorem GlobalStrings_forced_empty:
  assumes source_split: "\<And>L s. G L \<subseteq> source_sep J (Missing L [s]) (source_literal_store C (L s) s)"
  shows "G L = {}"
  using source_split[of L nul_literal] nul_literal_invalid
  unfolding source_sep_def source_literal_store_def by blast

theorem GlobalStrings_missing_empty_forced_empty:
  assumes source_missing_split: "\<And>L l s. s \<notin> set l \<Longrightarrow>
    Missing L l \<subseteq> source_sep J (Missing L (s#l)) (source_literal_store C (L s) s)"
  shows "Missing L [] = {}"
  using source_missing_split[where L=L and l="[]" and s=nul_literal] nul_literal_invalid
  unfolding source_sep_def source_literal_store_def by auto

theorem empty_family_satisfies_all_five_source_schemas:
  "({} \<subseteq> source_sep J {} (source_literal_store C (L s) s)) \<and>
   (source_sep J {} (source_literal_store C (L s) s) \<subseteq> {}) \<and>
   (s \<notin> set l \<longrightarrow> {} \<subseteq> source_sep J {} (source_literal_store C (L s) s)) \<and>
   (source_sep J {} (source_literal_store C (L s) s) \<subseteq> {}) \<and>
   (source_sep J (source_literal_store C (L s) s) {} \<subseteq> source_sep J (source_literal_store C (L s) s) {})"
  unfolding source_sep_def by blast


end
