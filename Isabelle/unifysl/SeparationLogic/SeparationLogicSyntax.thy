theory SeparationLogicSyntax
  imports "../GeneralLogic/Base"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/Syntax.v
  Rocq SHA-256: E9F6AF4A7E4364E5D2BF199ED5394D74850FEFDF58D03D97D9ECEC225735D20E
  Lean: Lean/unifysl/Unifysl/SeparationLogic/Syntax.lean
  Lean SHA-256: 6AEA0940B47919EC57CDEA27E27BD38A4FF3709636548AED4BAB49AA05874AA7

  The source basename Syntax is necessarily combined with the earlier Syntax
  theories by separation proof theory, so only the Isabelle theory basename
  is qualified.  All five source language classes stay independent locales.
\<close>

locale SepconLanguage =
  fixes sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
begin
  notation sepcon (infixl "\<star>\<^sub>p" 65)
end

locale WandLanguage =
  fixes wand :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
begin
  notation wand (infixr "-\<star>\<^sub>p" 55)
end

locale EmpLanguage =
  fixes emp :: 'e

locale IterSepconLanguage =
  fixes iter_sepcon :: "'e list \<Rightarrow> 'e"

locale IterWandLanguage =
  fixes iter_wand :: "'e list \<Rightarrow> 'e \<Rightarrow> 'e"

end
