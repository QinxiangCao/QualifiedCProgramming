theory Syntax
  imports "../GeneralLogic/Base"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/Syntax.v
  Rocq SHA-256: 0331DF82E843A9A0382AB965E0DF9BC018BF0EEACCA583D7330EFE76FBDF6698
  Lean: Lean/unifysl/Unifysl/MinimumLogic/Syntax.lean
  Lean SHA-256: 16E34B61B1D7C40559D81CC58F4C7432866BEE43A082F2A304730C128DFA4FF1
\<close>

locale MinimumLanguage =
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
begin
  notation impp (infixr "\<longrightarrow>\<^sub>p" 55)
end

end
