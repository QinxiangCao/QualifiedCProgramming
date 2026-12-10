theory Monad_Test
  imports MonadLib.Monad
begin

definition option_instance ::
  "('a, 'b, 'a option, 'b option) Monad" where
  "option_instance =
    \<lparr>bind = (\<lambda>m f. case m of None \<Rightarrow> None | Some a \<Rightarrow> f a),
     ret = Some\<rparr>"

definition blocked_instance ::
  "('a, 'b, 'a option, 'b option) Monad" where
  "blocked_instance = \<lparr>bind = (\<lambda>_ _. None), ret = Some\<rparr>"

lemma different_argument_result_types:
  "Monad.bind option_instance (Some (3::nat))
     (\<lambda>n. Some (n > 2)) = Some True"
  by (simp add: option_instance_def)

lemma same_carriers_distinct_dictionaries:
  "Monad.bind option_instance (Some (3::nat)) (\<lambda>_. Some True) \<noteq>
   Monad.bind blocked_instance (Some (3::nat)) (\<lambda>_. Some True)"
  by (simp add: option_instance_def blocked_instance_def)

lemma source_class_has_no_law_obligation:
  "Monad.bind blocked_instance (Monad.ret blocked_instance (3::nat))
     (\<lambda>_. Some True) = None"
  by (simp add: blocked_instance_def)

definition option_fmap ::
  "('a, 'b, 'a option, 'b option) FMap" where
  "option_fmap = \<lparr>fmap = map_option\<rparr>"

lemma independent_fmap:
  "Monad.fmap option_fmap (\<lambda>n::nat. n > 2) (Some 3) = Some True"
  by (simp add: option_fmap_def)

lemma continue_break_distinct:
  "(by_continue (3::nat) :: (nat, bool) CntOrBrk) \<noteq> by_break True"
  by simp

lemma constructor_case_order:
  "(case (by_continue (3::nat) :: (nat, bool) CntOrBrk) of
      by_continue n \<Rightarrow> n > 2 | by_break b \<Rightarrow> b)"
  by simp

end
