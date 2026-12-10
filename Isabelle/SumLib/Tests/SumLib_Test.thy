theory SumLib_Test
  imports SumLib.Sum
begin

interpretation forward: Finite "\<lambda>x::int. x = 1 \<or> x = 2" "[1,2]"
  by unfold_locales auto

interpretation reverse: Finite "\<lambda>x::int. x = 1 \<or> x = 2" "[2,1]"
  by unfold_locales auto

lemma dictionary_order_observable: "([1,2]::int list) \<noteq> [2,1]" by simp
lemma sums_agree:
  "forward.sum (\<lambda>x. x = 1 \<or> x = 2) id = 3"
  "reverse.sum (\<lambda>x. x = 1 \<or> x = 2) id = 3"
  by (simp_all add: Finite_Operations.sum_def)

ML \<open>
  val _ = if Thm.nprems_of @{thm Finite_Operations.sum_def} = 0 then ()
    else error "sum definition gained laws";
\<close>

end
