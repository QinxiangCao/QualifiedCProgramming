theory StateRelMonad
  imports "./StateRelBasic" "./StateRelHoare" "./FixpointLib" "./safeexec_lib"
begin
bundle method_names
begin
declaration \<open>fn _ => Context.mapping I (Monad_Methods.select_method_branch "StateRel")\<close>
end

end
