theory branch_join_private_condition_lib
  imports Main
begin

definition step :: "int \<Rightarrow> int" where
  "step x = (if even x then x div 2 else 3*x+1)"

end
