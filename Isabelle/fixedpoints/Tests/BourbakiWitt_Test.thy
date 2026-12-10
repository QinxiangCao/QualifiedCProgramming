theory BourbakiWitt_Test
  imports FP.BourbakiWitt
begin

lemma BW_constant_true:
  "OmegaFix_Operations.BW_fix oLub_Prop Bot_Prop (\<lambda>_. True) = True"
  unfolding OmegaFix_Operations.BW_fix_def oLub_Prop_def Bot_Prop_def
  by (simp; rule exI[of _ 1]; simp)

lemma prop_and_flip_are_distinct:
  "order_rel R_Prop False True" "\<not> order_rel R_Prop_flip False True"
  by (simp_all add: R_Prop_def R_Prop_flip_def)

lemma nat_iteration_direction:
  "((f ^^ Suc n) x) = f ((f ^^ n) x)"
  by simp

end
