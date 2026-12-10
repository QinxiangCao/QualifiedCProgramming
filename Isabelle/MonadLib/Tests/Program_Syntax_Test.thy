theory Program_Syntax_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

context includes StateRelBasic.monad_syntax and StateRelBasic.prog_syntax
begin

lemma state_six_choices_keep_source_association:
  "CHOOSE { a | b | c | d | e | f } = StateRelBasic.choice a
    (StateRelBasic.choice b (StateRelBasic.choice c
      (StateRelBasic.choice d (StateRelBasic.choice e f))))"
  by (rule refl)

lemma state_repeat_pattern_expansion:
  fixes p :: "int \<times> int"
  shows "(REPEAT '(x,y) FROM p DO BREAK (x+y) END) =
    StateRelBasic.repeat_break (\<lambda>(x,y). StateRelBasic.break (x+y)) p"
  by (rule refl)

lemma state_nested_program_expansion:
  "(WHILE s, P s DO IF t, Q t THEN UPDATE u := f u ELSE UPDATE u := u FI END) =
    StateRelBasic.whileP P (StateRelBasic.if_else Q (StateRelBasic.update' f)
      (StateRelBasic.update' (\<lambda>u. u)))"
  by (rule refl)

lemma state_step_bind_then_return:
  "StateRelHoare.Hoare (\<lambda>(_::int). True)
    (x <- return (3::nat);; return (x+1)) (\<lambda>r _. r=4)"
  apply StateRelHoare.hoare_step
  apply StateRelHoare.hoare_step
  by simp

end

context includes MonadErrBasic.monad_syntax and MonadErrLoop.progerr_syntax
begin

lemma error_six_choices_keep_source_association:
  "CHOOSE { a | b | c | d | e | f } = MonadErrBasic.choice a
    (MonadErrBasic.choice b (MonadErrBasic.choice c
      (MonadErrBasic.choice d (MonadErrBasic.choice e f))))"
  by (rule refl)

lemma error_repeat_pattern_expansion:
  fixes p :: "int \<times> int"
  shows "(REPEAT '(x,y) FROM p DO BREAK (x+y) END) =
    MonadErrLoop.repeat_break (\<lambda>(x,y). MonadErrLoop.break (x+y)) p"
  by (rule refl)

lemma error_for_expansion_preserves_integer_index:
  fixes lo hi :: int and f :: "int \<Rightarrow> 's \<Rightarrow> 's"
  shows "(FOR i FROM lo TO hi DO UPDATE s := f i s END) =
    MonadErrLoop.range_iter lo hi (\<lambda>i _. MonadErrBasic.update' (f i)) ()"
  by (rule refl)

lemma error_loop_and_guard_expansion:
  "(LOOP WHEN s, P s THEN UPDATE t := t END;; BREAK a END) =
    MonadErrLoop.repeat_break_noin
      (Monad.bind MonadErrBasic.state_rel_monad
        (MonadErrBasic.If P (MonadErrBasic.update' (\<lambda>t. t))) (\<lambda>_. MonadErrLoop.break a))"
  by (rule refl)

end

end
