theory Safety_Notation_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin
context includes safeexec_lib.safety_syntax
begin
lemma state_fixed_result_notation:
  "(P -@ c -~> Q # a) \<longleftrightarrow> safeexec_lib.hs_eval c P Q a"
  by (rule refl)
lemma state_existential_result_notation:
  "(P -@ c --> Q) \<longleftrightarrow> (\<exists>a. safeexec_lib.hs_eval c P Q a)"
  by (rule refl)
end
context includes monadesafe_lib.safety_syntax
begin
lemma error_fixed_result_notation:
  "(P -@ c -~> Q # a) \<longleftrightarrow> monadesafe_lib.hs_eval c P Q a"
  by (rule refl)
lemma error_existential_result_notation:
  "(P -@ c --> Q) \<longleftrightarrow> (\<exists>a. monadesafe_lib.hs_eval c P Q a)"
  by (rule refl)
end
end
