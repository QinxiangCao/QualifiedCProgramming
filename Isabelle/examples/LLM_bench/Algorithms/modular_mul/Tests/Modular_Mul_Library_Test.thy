theory Modular_Mul_Library_Test
  imports modular_mul_lib
begin

lemma modular_mul_examples:
  "ModularMul 3 (-2) 5 (-1)"
  "ModularMul 3 (-2) 5 4"
  "\<not> ModularMul 3 (-2) 5 (-5)"
  "\<not> ModularMul 3 (-2) 0 0"
  by (simp_all add: ModularMul_def)

lemma progress_sign_examples:
  "ModularMulProgress 3 (-2) 5 3 2 0 (-1)"
  "\<not> ModularMulProgress 3 (-2) 5 3 2 0 1"
  by (auto simp: ModularMulProgress_def) presburger

lemma division_distinction:
  "(-3::int) div 2 = -2"
  "zquot (-3) 2 = -1"
  "zrem (-5) 3 = -2"
  by (simp_all add: zquot_def zrem_def signed_divide_int_def signed_modulo_int_def)

ML \<open>
  val thy = @{theory};
  val facts = [@{thm ModularMul_def}, @{thm ModularMulProgress_def},
    @{thm modular_mul_progress_odd_step__odd_transition},
    @{thm modular_mul_progress_even_step__even_transition},
    @{thm z_rem_strict_bounds__even_transition},
    @{thm modular_mul_progress_finish__final_result}];
  val _ = if map Thm.nprems_of facts = [0,0,3,3,1,4] then ()
    else error "Source premise budget changed";
  val _ = if null (Thm_Deps.all_oracles facts) then () else error "Library oracle dependency";
  val names = [@{const_name ModularMul}, @{const_name ModularMulProgress}];
  fun node n attrs body = XML.Elem ((n,attrs),body);
  val body = node "case_library" [("oracle_count","0")]
    [node "constants" [] (map (fn name => node "constant" [("name",name)]
      (Term_XML.Encode.typ (Sign.the_const_type thy name))) names),
     node "theorems" [] (map_index (fn (i,th) => node "theorem"
       [("ordinal",string_of_int(i+1)),("premises",string_of_int(Thm.nprems_of th))]
       (Term_XML.Encode.term_raw (Thm.prop_of th))) facts)];
  val _ = Export.export thy (Path.binding0 (Path.explode "case_library/kernel.xml"))
    [XML.Text (XML.string_of body)];
\<close>
end
