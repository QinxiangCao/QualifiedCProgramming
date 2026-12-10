theory CommonAssertion_Rename_Test imports "Unifysl.Facade" begin

ML_file "CommonAssertion_Rename.ML"
method_setup Rename = \<open>Method.text_closure >> (fn callback => fn _ =>
  Method.CONTEXT_METHOD (fn facts =>
    Method.RUNTIME (CommonAssertion_Rename.invoke callback facts)))\<close>
method_setup rename_check = \<open>Scan.lift Parse.nat >> (fn n => fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,st) =>
    if length (CommonAssertion_Rename.Data.get ctxt) = n
    then Seq.single (Seq.Result (ctxt,st)) else error "Rename definition count")))\<close>

lemma refl: "DerivedNamesSig.derivable1 P P"
  unfolding DerivedNamesSig.derivable1_def by blast
lemma equivI: "DerivedNamesSig.derivable1 P Q \<Longrightarrow>
  DerivedNamesSig.derivable1 Q P \<Longrightarrow> DerivedNamesSig.logic_equiv P Q"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.logic_equiv_def by blast

lemma callback_closes: "DerivedNamesSig.derivable1 P P"
  by (Rename \<open>rename_check 2, rule refl\<close>)
lemma restore_branches:
  assumes left: "DerivedNamesSig.derivable1 P Q"
    and right: "DerivedNamesSig.derivable1 Q P"
  shows "DerivedNamesSig.logic_equiv P Q"
  apply (Rename \<open>rule equivI\<close>)
  apply (rename_check 0)
  apply (rule left)
  by (rule right)
lemma partial_callback:
  assumes left: "DerivedNamesSig.derivable1 P Q"
    and right: "DerivedNamesSig.derivable1 Q P"
  shows "DerivedNamesSig.logic_equiv P Q"
  apply (Rename \<open>rule equivI, rule left\<close>)
  apply (rename_check 0)
  by (rule right)
lemma rollback: "DerivedNamesSig.derivable1 P P"
  apply (Rename \<open>fail\<close>)
  apply (rename_check 0)
  by (rule refl)
lemma noop: "True" by (Rename \<open>fail\<close>, rule TrueI)

method_setup rename_types = \<open>Scan.succeed (fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,st) =>
    let val terms = map #2 (CommonAssertion_Rename.Data.get ctxt)
        val _ = if map fastype_of terms =
          [@{typ "bool \<Rightarrow> nat set"}, @{typ "nat \<Rightarrow> nat set"},
           @{typ "bool \<Rightarrow> nat set"}, @{typ "nat \<Rightarrow> nat set"}]
          then () else error "Rename family type/order mismatch"
        val _ = if exists (fn (_,T) => T = @{typ bool}) (Term.add_frees (hd terms) [])
          then () else error "Rename captured free variable"
    in Seq.single (Seq.Result (ctxt,st)) end)))\<close>

method_setup rename_hard_failure = \<open>Scan.succeed (fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn _ => error "rename-test-hard")))\<close>
method_setup rename_expect_hard = \<open>Method.text_closure >> (fn cb => fn _ =>
  Method.CONTEXT_METHOD (fn facts => Method.RUNTIME (fn state =>
    case Exn.capture (fn () => Seq.pull (CommonAssertion_Rename.invoke cb facts state)) () of
      Exn.Exn (ERROR "rename-test-hard") => Seq.single (Seq.Result state)
    | Exn.Exn exn => Exn.reraise exn
    | _ => error "Rename suppressed hard failure")))\<close>
lemma hard_failure: "DerivedNamesSig.derivable1 P P"
  apply (rename_expect_hard \<open>rename_hard_failure\<close>)
  by (rule refl)

lemma sibling: "DerivedNamesSig.derivable1 P P \<and> True"
  apply (rule conjI)
  apply (Rename \<open>rename_check 2\<close>)
  apply (rule refl)
  by (rule TrueI)

lemma mixed:
  fixes J :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
    and rename_v0 :: bool
  defines "P \<equiv> DerivedNamesSig.sepcon J
    (DerivedNamesSig.exp (\<lambda>b::bool. DerivedNamesSig.coq_prop (b=rename_v0)))
    (DerivedNamesSig.exp (\<lambda>n::nat. DerivedNamesSig.coq_prop (n=0)))"
  shows "DerivedNamesSig.derivable1 P P"
  unfolding P_def
  apply (Rename \<open>rename_check 4, rename_types\<close>)
  by (rule refl)

ML \<open>
  val facts = map (fn ((name,_),th) => (name,th)) (Global_Theory.all_thms_of @{theory} false);
  val own = filter (fn (name,_) => String.isPrefix "CommonAssertion_Rename_Test." name) facts;
  val _ = if null own then error "missing owned facts" else ();
  val _ = if null (Thm_Deps.all_oracles (map #2 own)) then ()
    else error "owned oracle dependency";
  val _ = writeln ("RENAME-OWNED-ORACLE-FREE: " ^ string_of_int (length own));
\<close>
end
