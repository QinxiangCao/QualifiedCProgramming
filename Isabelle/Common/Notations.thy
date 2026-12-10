theory Notations
  imports "HOL-Library.Monad_Syntax"
begin

text \<open>
  Rocq: Rocq/Common/Notations.v
  Rocq SHA-256: 1229a90bb72d6b87b7870fd80e153da35d8b9f07d918518459cc60beb3cf4f0f

  Isabelle's standard option-monad do notation already accepts ordinary and
  tuple patterns.  The source-specific check notation is confined to the
  explicit bundle below.
\<close>

abbreviation option_check :: "bool \<Rightarrow> 'a option \<Rightarrow> 'a option" where
  "option_check A B \<equiv> (if A then B else None)"

bundle option_monad_scope
begin

notation option_check ("'check' _ ; _" [100, 200] 200)

end

end
