theory Dictionary_Notation_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

context includes Monad.MonadNotation
begin
lemma explicit_dictionary_bind:
  "(x <-[D] c;; f x) = Monad.bind D c f"
  by (rule refl)
lemma explicit_dictionary_tuple:
  "((x,y) <-[D] c;; f x y) = Monad.bind D c (\<lambda>(x,y). f x y)"
  by (rule refl)
lemma explicit_dictionary_return:
  "return[D] x = Monad.ret D x"
  by (rule refl)
lemma explicit_dictionary_fmap:
  "f <$>[D] c = FMap.fmap D f c"
  by (rule refl)
lemma source_operator_order:
  "BIND_OP[D] f c = Monad.bind D c f"
  by (rule refl)
lemma source_left_section_order:
  "BIND_LEFT[f][D] c = Monad.bind D c f"
  by (rule refl)
lemma source_right_section_order:
  "BIND_RIGHT[c][D] f = Monad.bind D c f"
  by (rule refl)
end

context includes StateRelBasic.monad_syntax
begin
lemma state_operator_order:
  "(>>=) f c = Monad.bind StateRelBasic.state_rel_monad c f"
  by (rule refl)
lemma state_left_section_order:
  "(f >>=.) c = Monad.bind StateRelBasic.state_rel_monad c f"
  by (rule refl)
lemma state_right_section_order:
  "(.>>= c) f = Monad.bind StateRelBasic.state_rel_monad c f"
  by (rule refl)
end

context includes MonadErrBasic.monad_syntax
begin
lemma error_operator_order:
  "(>>=) f c = Monad.bind MonadErrBasic.state_rel_monad c f"
  by (rule refl)
lemma error_bind_operator:
  "c >>= f = Monad.bind MonadErrBasic.state_rel_monad c f"
  by (rule refl)
end

end
