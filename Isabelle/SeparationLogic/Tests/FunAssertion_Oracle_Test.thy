theory FunAssertion_Oracle_Test
  imports FunAssertion_Test CoreCTypes_Test
begin

ML \<open>
  val thy = @{theory};
  val prefixes = ["CoreCTypes.", "FunAssertion."];
  val own = Global_Theory.all_thms_of thy false
    |> filter (fn ((name, _), _) => exists (fn prefix => String.isPrefix prefix name) prefixes);
  val _ = if null own then error "No function/type facts were inspected" else ();
  val _ = List.app (fn ((name, _), th) =>
    if null (Thm_Deps.all_oracles [th]) then ()
    else error ("Oracle in function/type fact: " ^ name)) own;
  val _ = List.app (fn th =>
    if Thm.nprems_of th = 0 then ()
    else error "A concrete function-model definition has extra premises")
    @{thms FunAssertion.SL.join_def FunAssertion.SL.is_unit_def
      FunAssertion.SL.mstore_def FunAssertion.SL.HoareExpr_raw_def
      FunAssertion.SL.HoareExpr_def FunAssertion.SL.HoareFun_def};
\<close>

end
