theory PDiv_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition Pos_Div :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "Pos_Div a b default =
    (if b = 0 then default
     else let c = zquot a b in if c < 0 then default else c)"

ML \<open>
  val th = @{thm Pos_Div_def};
  val _ = if Thm.nprems_of th = 0 andalso null (Thm_Deps.all_oracles [th])
    then () else error "Pos_Div must be an unconditional, oracle-free definition";
\<close>

end
