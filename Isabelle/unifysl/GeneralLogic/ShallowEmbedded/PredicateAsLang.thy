theory PredicateAsLang
  imports
    "../Base"
    "../../lib/Countable_ext"
begin

text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/ShallowEmbedded/PredicateAsLang.v
  Rocq SHA-256: 0515F5D0C480A3E7794331548560E2EF9662D6D55A74AB9C1382D1D3B619EFC1
  Lean: Lean/unifysl/Unifysl/GeneralLogic/ShallowEmbedded/PredicateAsLang.lean
  Lean SHA-256: 524106C05EE5D80C88E52C783A1A440BE2D0FF9C9E5020E26BF4BEC0DE7F3434
\<close>

type_synonym 'a Pred_L = "'a set"

definition Pred_strongGammaP :: "'a Pred_L \<Rightarrow> bool" where
  "Pred_strongGammaP x \<longleftrightarrow> (\<forall>a. a \<in> x)"

definition Pred_strongGammaD :: "'a Pred_L set \<Rightarrow> 'a Pred_L \<Rightarrow> bool" where
  "Pred_strongGammaD \<Phi> x \<longleftrightarrow>
    (\<forall>a. (\<forall>y \<in> \<Phi>. a \<in> y) \<longrightarrow> a \<in> x)"

definition Pred_SM :: "'a Pred_L \<Rightarrow> 'a \<Rightarrow> bool" where
  "Pred_SM x a \<longleftrightarrow> a \<in> x"

end
