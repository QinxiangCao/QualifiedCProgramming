theory STS_Carrier_Sets_Test imports STS_Carrier_Sets begin

interpretation ordinary: Carrier_Set_Representation "UNIV::nat set" id id
  by (rule full_carrier_representation)
interpretation absent: Carrier_Set_Representation "{}::bool set"
  "\<lambda>(_::unit). {}" "\<lambda>_. ()"
  by (rule empty_carrier_representation)
interpretation singleton: Carrier_Set_Representation "{False}"
  "\<lambda>b::bool. if b then {False} else {}" "\<lambda>X. False \<in> X"
proof unfold_locales
  fix b :: bool
  show "(if b then {False} else {}) \<subseteq> {False}"
    by (cases b) simp_all
next
  fix X :: "bool set"
  assume "X \<subseteq> {False}"
  then show "(if False \<in> X then {False} else {}) = X"
    by (auto split: if_splits)
next
  fix b :: bool
  show "(False \<in> (if b then {False} else {})) = b"
    by (cases b) simp_all
qed

lemma ordinary_complement:
  "ordinary.rep_complement {1,2} = - {1,2}"
  by (auto simp: ordinary.rep_complement_def)
lemma absent_full_empty:
  "absent.rep_full = absent.rep_empty"
  by (rule absent.empty_carrier_unique) simp
lemma absent_no_tokens:
  "\<not> (\<exists>x. x \<in> (\<lambda>(_::unit). {}) a)"
  by simp
lemma proper_carrier_complement:
  "singleton.rep_complement True = False"
  by (simp add: singleton.rep_complement_def)
lemma proper_carrier_excludes_host_value:
  "True \<notin> (if b then {False} else {})"
  by simp

ML \<open>
  val defs = [@{thm Carrier_Set_Operations.rep_empty_def},
    @{thm Carrier_Set_Operations.rep_full_def}, @{thm Carrier_Set_Operations.rep_union_def},
    @{thm Carrier_Set_Operations.rep_inter_def}, @{thm Carrier_Set_Operations.rep_complement_def}];
  val _ = List.app (fn th => if Thm.nprems_of th=0 then () else error "carrier operation gained law premise") defs;
  val _ = if null (Thm_Deps.all_oracles (defs @
    [@{thm full_carrier_representation}, @{thm empty_carrier_representation},
     @{thm absent_full_empty}, @{thm proper_carrier_complement}])) then () else error "carrier oracle";
\<close>
end
