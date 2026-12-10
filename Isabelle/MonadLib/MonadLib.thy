theory MonadLib
  imports SetMonad StateRelMonad StateRelMonadErr OptionMonad ListMonad
begin

text \<open>The complete source umbrella loads the five Monad families.
  Generic bind/ret projections are unfolded explicitly through monad_unfold;
  choosing an umbrella does not choose a program-family dictionary.\<close>

end
