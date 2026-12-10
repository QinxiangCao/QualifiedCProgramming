theory MetaLogicInjSyntax
  imports "../GeneralLogic/Base"
begin

text \<open>
  Rocq: Rocq/unifysl/MetaLogicInj/Syntax.v
  Rocq SHA-256: A78CDBF1A125FCA0AB78B07FCB71E83134E3B5C1CFFB27C704510A2D56795C86
  Lean: Lean/unifysl/Unifysl/MetaLogicInj/Syntax.lean
  Lean SHA-256: A8BECF03FAE03A12E79C6B2B9053DED7E214DF4E190FFC1B5F04AEF06E01A5EF

  The source basename Syntax enters contexts already containing Minimum and
  Propositional Syntax, so only the Isabelle theory basename is qualified.
  Rocq Prop is represented by HOL bool.
\<close>

locale CoqPropLanguage =
  fixes coq_prop :: "bool \<Rightarrow> 'e"
begin
  notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
end

end
