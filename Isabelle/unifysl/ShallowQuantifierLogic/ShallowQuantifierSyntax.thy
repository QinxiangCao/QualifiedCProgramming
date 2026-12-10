theory ShallowQuantifierSyntax
  imports
    "../MinimumLogic/Syntax"
    "../PropositionalLogic/PropositionalSyntax"
begin

text \<open>
  Rocq: Rocq/unifysl/ShallowQuantifierLogic/Syntax.v
  Rocq SHA-256: 114985639513B1519ADCFEF359C024F9FD3ADD65235876A8E0B0D6380D545396
  Lean: Lean/unifysl/Unifysl/ShallowQuantifierLogic/Syntax.lean
  Lean SHA-256: 2A346264D2B29BFAEBC7C744D4576CF08EEDDD788AA1828201594B158B366309

  A locale instance is parameterized by one HOL binder type.  Concrete
  shallow quantifiers such as Model2Exp and Model2All remain genuinely
  polymorphic Isabelle constants; rules involving two binder types receive
  the two corresponding locale interpretations explicitly.
\<close>

locale ShallowExistsLanguage =
  fixes exp :: "('a \<Rightarrow> 'e) \<Rightarrow> 'e"

locale ShallowForallLanguage =
  fixes allp :: "('a \<Rightarrow> 'e) \<Rightarrow> 'e"

end
