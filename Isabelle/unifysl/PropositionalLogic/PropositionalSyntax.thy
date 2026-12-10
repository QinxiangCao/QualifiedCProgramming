theory PropositionalSyntax
  imports "../MinimumLogic/Syntax"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/Syntax.v
  Rocq SHA-256: 3D8D50F39E2C88F4CA4896BE90951DDE2E497AB1876A60802788DDC7EB9AC483
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/Syntax.lean
  Lean SHA-256: CCA7C85893A56D79D1778C13378CBC19F213B5E63F0D81D19F406B55764A3952

  The source basename Syntax collides with MinimumLogic/Syntax when both
  theories enter Intuitionistic's import context.  Only the Isabelle theory
  basename is therefore qualified; the source path and declarations remain
  unchanged.  The eight Rocq language classes remain independent locales.
\<close>

locale AndLanguage =
  fixes andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
begin
  notation andp (infixl "&&" 65)
end


locale OrLanguage =
  fixes orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
begin
  notation orp (infixl "||" 60)
end


locale FalseLanguage =
  fixes falsep :: 'e
begin
  notation falsep ("FF")
end


locale NegLanguage =
  fixes negp :: "'e \<Rightarrow> 'e"
begin
  notation negp ("~~ _" [70] 70)
end


locale IffLanguage =
  fixes iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
begin
  notation iffp (infix "<-->" 50)
end


locale TrueLanguage =
  fixes truep :: 'e
begin
  notation truep ("TT")
end


locale IterAndLanguage =
  fixes iter_andp :: "'e list \<Rightarrow> 'e"


locale IterOrLanguage =
  fixes iter_orp :: "'e list \<Rightarrow> 'e"

end
