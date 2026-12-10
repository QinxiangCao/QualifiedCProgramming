theory SpecHelpers
  imports "SumLib.FiniteExtra" "SumLib.ZRange"
    "MaxMinLib.MaxMin_Interface" "AUXLib.MonotonicList" "HOL.Real"
begin

context Finite_Operations
begin

definition set_card :: "('a \<Rightarrow> bool) \<Rightarrow> int" where
  "set_card P = sum P (\<lambda>_. 1)"

end

definition sum_range :: "int \<Rightarrow> int \<Rightarrow> (int \<Rightarrow> int) \<Rightarrow> int" where
  "sum_range a b f = Finite_Operations.sum (finite_Z_range a (b+1))
    (\<lambda>i. a \<le> i \<and> i < b+1) f"

definition sum_range_R :: "int \<Rightarrow> int \<Rightarrow> (int \<Rightarrow> real) \<Rightarrow> real" where
  "sum_range_R a b f = foldr (+) (map f (Zrange a (b+1))) 0"

context Finite_Operations
begin

definition sum_set_R :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> real) \<Rightarrow> real" where
  "sum_set_R P f = foldr (+) (map f enum) 0"

notation (input) set_card ("# _" [90] 90)

end

end
