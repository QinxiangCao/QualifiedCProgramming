theory Countable_ext
  imports "./Bijection"
begin

(*
  Rocq: Rocq/unifysl/lib/Countable.v
  Rocq SHA-256: 3CFF80A5348A299ABE7582B367BEB00A7AFE7653A22AC02F8A9075180FA42B67
  Lean: Lean/unifysl/Unifysl/Lib/Countable.lean
  Lean SHA-256: F4973EBCB55FA4CF0FA17C38EE9557B275FB678518A474576E4833B3348F7350

  Countability witnesses remain relations.  Their record laws are carried by
  valid_Countable, matching the representation chosen in Bijection.thy.
  valid_Countable_on and nCountable_Countable retain the fiber carrier of the
  Rocq family; the UNIV theorem below recovers the former ordinary HOL case.
*)

type_synonym 'a Countable = "('a,nat) injection"

definition valid_Countable :: "'a Countable \<Rightarrow> bool" where
  "valid_Countable C \<longleftrightarrow> valid_injection C"

definition valid_Countable_on :: "'a soft_type \<Rightarrow> 'a Countable \<Rightarrow> bool" where
  "valid_Countable_on A C \<longleftrightarrow> valid_injection_on A UNIV C"

lemma valid_Countable_on_UNIV_iff [simp]:
  "valid_Countable_on UNIV C \<longleftrightarrow> valid_Countable C"
  unfolding valid_Countable_on_def valid_Countable_def by simp

definition injection_Countable ::
  "('a,'b) injection \<Rightarrow> 'b Countable \<Rightarrow> 'a Countable" where
  "injection_Countable R CB = injection_trans R CB"

lemma injection_Countable_valid:
  "valid_injection R \<Longrightarrow> valid_Countable CB \<Longrightarrow>
    valid_Countable (injection_Countable R CB)"
  unfolding valid_Countable_def injection_Countable_def
  by (rule injection_trans_valid)

definition bijection_Countable ::
  "('a,'b) bijection \<Rightarrow> 'b Countable \<Rightarrow> 'a Countable" where
  "bijection_Countable R CB = injection_Countable (bijection_injection R) CB"

lemma bijection_Countable_valid:
  "valid_bijection R \<Longrightarrow> valid_Countable CB \<Longrightarrow>
    valid_Countable (bijection_Countable R CB)"
  unfolding bijection_Countable_def
  by (auto intro: injection_Countable_valid bijection_injection_valid)

definition sum_Countable ::
  "'a Countable \<Rightarrow> 'b Countable \<Rightarrow> ('a + 'b) Countable" where
  "sum_Countable CA CB =
    injection_trans (sum_injection CA CB) (bijection_injection nat2_nat_bijection)"

lemma sum_Countable_valid:
  "valid_Countable CA \<Longrightarrow> valid_Countable CB \<Longrightarrow>
    valid_Countable (sum_Countable CA CB)"
  unfolding sum_Countable_def valid_Countable_def
  by (intro injection_trans_valid sum_injection_valid bijection_injection_valid
      nat2_nat_bijection_valid; assumption)

definition prod_Countable ::
  "'a Countable \<Rightarrow> 'b Countable \<Rightarrow> ('a \<times> 'b) Countable" where
  "prod_Countable CA CB =
    injection_trans (prod_injection CA CB) (bijection_injection natnat_nat_bijection)"

lemma prod_Countable_valid:
  "valid_Countable CA \<Longrightarrow> valid_Countable CB \<Longrightarrow>
    valid_Countable (prod_Countable CA CB)"
  unfolding prod_Countable_def valid_Countable_def
  by (intro injection_trans_valid prod_injection_valid bijection_injection_valid
      natnat_nat_bijection_valid; assumption)

definition nCountable_Countable ::
  "(nat, 'a) type_family \<Rightarrow> (nat \<Rightarrow> 'a Countable) \<Rightarrow>
    (nat \<times> 'a) Countable" where
  "nCountable_Countable A CA =
    injection_trans
      (sigT_injection UNIV A UNIV CA)
      (bijection_injection natnat_nat_bijection)"

lemma nCountable_Countable_valid:
  assumes valid: "\<And>n. valid_Countable_on (A n) (CA n)"
  shows "valid_Countable_on (soft_Sigma UNIV A) (nCountable_Countable A CA)"
  unfolding nCountable_Countable_def valid_Countable_on_def
proof (rule injection_trans_valid_on)
  show "valid_injection_on
      (soft_Sigma UNIV A) (soft_Sigma UNIV (\<lambda>_. UNIV))
      (sigT_injection UNIV A UNIV CA)"
    apply (rule sigT_injection_valid)
    using valid unfolding valid_Countable_on_def by simp
  show "valid_injection_on
      (soft_Sigma UNIV (\<lambda>_. UNIV)) UNIV
      (bijection_injection natnat_nat_bijection)"
    using bijection_injection_valid[OF natnat_nat_bijection_valid]
    by simp
qed

lemma nCountable_Countable_valid_UNIV:
  assumes valid: "\<And>n. valid_Countable (CA n)"
  shows "valid_Countable (nCountable_Countable (\<lambda>_. UNIV) CA)"
  using nCountable_Countable_valid[of "\<lambda>_. UNIV" CA] valid by simp

definition unit_Countable :: "unit Countable" where
  "unit_Countable = FBuild_injection (\<lambda>_. 0)"

lemma unit_Countable_valid:
  "valid_Countable unit_Countable"
proof -
  have "function_injective (\<lambda>_ :: unit. 0 :: nat)"
    unfolding function_injective_def inj_def by auto
  then show ?thesis
    unfolding valid_Countable_def unit_Countable_def
    by (rule FBuild_injection_valid)
qed

named_theorems countable_valid_intros

lemmas [countable_valid_intros] =
  sum_Countable_valid prod_Countable_valid nCountable_Countable_valid_UNIV
  unit_Countable_valid

method_setup solve_Countable = \<open>
  Scan.succeed (fn ctxt =>
    SIMPLE_METHOD' (REPEAT_ALL_NEW
      (resolve_tac ctxt (Named_Theorems.get ctxt
        @{named_theorems countable_valid_intros}))))
\<close>

end
