theory StateRelMonadErr
  imports "./MonadErrBasic" "./MonadErrHoare" "./MonadErrLoop" "./monadesafe_lib"
begin
bundle method_names
begin
declaration \<open>fn _ => Context.mapping I (Monad_Methods.select_method_branch "MonadErr")\<close>
end

end
