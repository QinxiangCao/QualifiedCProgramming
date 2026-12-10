theory SetMonad
  imports SetBasic SetHoare SetFixpointLib
begin

local_setup \<open>Monad_Methods.register_methods "Set"
  [("hoare_bind", "SetHoare.hoare_bind"), ("hoare_conj", "SetHoare.hoare_conj"),
   ("hoare_step", "SetHoare.hoare_step"), ("hoare_auto", "SetHoare.hoare_auto"),
   ("monad_law", "SetHoare.monad_law"), ("intro_bound", "SetHoare.intro_bound"),
   ("monad_equiv", "SetHoare.monad_equiv"), ("hoare_apply", "SetHoare.hoare_apply"),
   ("hoare_rec", "SetHoare.hoare_rec")]\<close>

bundle set_methods
begin
declaration \<open>fn _ => Context.mapping I (Monad_Methods.select_method_branch "Set")\<close>
end

end
