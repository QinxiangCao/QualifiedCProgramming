Require Export SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.

(* No new numerical definitions: the Boolean result contract is written as
   result = 0 \/ (result = 1 /\ exists X, gauss_success p n M0 X).
   For n = 0, any vector witnesses the vacuous equations, since p > 0.
   Storage and lifecycle declarations are owned by GeGmpArray, exported by
   ge_gmp_lib. Substitution mathematics belongs to check_solution_mod_gmp_lib. *)
