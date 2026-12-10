theory Monad
  imports SetsClass.SetsClass "HOL-Eisbach.Eisbach"
begin

text \<open>
  The source Monad dictionary quantifies over a type constructor and over
  all argument/result types.  This record is one explicit A/B instance of
  that dictionary.  No monad laws occur in the source Class, and none are
  imposed here.  The family of instances is a representation condition,
  not a first-class higher-kinded HOL value.
\<close>

record ('a, 'b, 'ma, 'mb) Monad =
  bind :: "'ma \<Rightarrow> ('a \<Rightarrow> 'mb) \<Rightarrow> 'mb"
  ret :: "'a \<Rightarrow> 'ma"

abbreviation Build_Monad where
  "Build_Monad b r \<equiv> \<lparr>Monad.bind=b, Monad.ret=r\<rparr>"

named_theorems monad_unfold
  "Transparent Monad dictionary projections and concrete operations"

lemma dictionary_bind [monad_unfold]:
  "Monad.bind (\<lparr>bind=b, ret=r\<rparr> :: ('a,'b,'ma,'mb) Monad) = b"
  by simp

lemma dictionary_ret [monad_unfold]:
  "Monad.ret (\<lparr>bind=b, ret=r\<rparr> :: ('a,'b,'ma,'mb) Monad) = r"
  by simp

ML_file "Support/Source_Context.ML"
ML_file "Support/Monad_Methods.ML"

method_setup source_auto = \<open>
  Scan.succeed (fn ctxt => Method.SIMPLE_METHOD' (Monad_Methods.source_auto_tac ctxt))
\<close> "Solve a source auto goal or retain it unchanged"


method_setup unfold_monad = \<open>
  Scan.optional (Scan.lift (Args.$$$ "in" |-- Args.name) >> SOME) NONE >>
    Monad_Methods.source_unfold
\<close> "Unfold registered Monad operations in the goal or one named fact"

method_setup unfold_monad_in = \<open>
  Scan.lift Args.name >> (fn name => Monad_Methods.source_unfold (SOME name))
\<close> "Unfold registered Monad operations in one named fact"

record ('a, 'b, 'ma, 'mb) FMap =
  fmap :: "('a \<Rightarrow> 'b) \<Rightarrow> 'ma \<Rightarrow> 'mb"

datatype (plugins del: "quickcheck") ('a, 'b) CntOrBrk =
    by_continue 'a
  | by_break 'b

text \<open>
  The generic notation makes each fixed-type operation dictionary explicit.
  Concrete-family bundles recover the implicit source dictionary notation.
\<close>

abbreviation source_bind_operator where
  "source_bind_operator D \<equiv> (\<lambda>m f. Monad.bind D f m)"
abbreviation source_bind_left where
  "source_bind_left D m \<equiv> (\<lambda>f. Monad.bind D f m)"

bundle MonadNotation
begin
syntax
  "_monad_dictionary_bind" :: "pttrn \<Rightarrow> 'd \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c"
    ("(_ <-[_] _;;/ _)" [0,0,61,60] 60)
  "_monad_dictionary_seq" :: "'a \<Rightarrow> 'd \<Rightarrow> 'b \<Rightarrow> 'c"
    ("(_ ;;[_]/ _)" [61,0,60] 60)
  "_monad_dictionary_return" :: "'d \<Rightarrow> 'a \<Rightarrow> 'b" ("return[_] _" [0,61] 61)
  "_monad_dictionary_fmap" :: "'a \<Rightarrow> 'd \<Rightarrow> 'b \<Rightarrow> 'c"
    ("(_ <$>[_] _)" [62,0,63] 62)
  "_monad_dictionary_operator" :: "'d \<Rightarrow> 'a" ("BIND'_OP[_]" [0] 1000)
  "_monad_dictionary_left_section" :: "'a \<Rightarrow> 'd \<Rightarrow> 'b" ("BIND'_LEFT[_][_]" [0,0] 1000)
  "_monad_dictionary_right_section" :: "'a \<Rightarrow> 'd \<Rightarrow> 'b" ("BIND'_RIGHT[_][_]" [0,0] 1000)
translations
  "x <-[D] c;; d" == "CONST Monad.bind D c (\<lambda>x. d)"
  "c ;;[D] d" == "CONST Monad.bind D c (\<lambda>_. d)"
  "return[D] x" == "CONST Monad.ret D x"
  "f <$>[D] x" == "CONST FMap.fmap D f x"
  "BIND_OP[D]" == "CONST Monad.source_bind_operator D"
  "BIND_LEFT[m][D]" == "CONST Monad.source_bind_left D m"
  "BIND_RIGHT[f][D]" == "CONST Monad.bind D f"
end


bundle state_rel_methods
begin
declaration \<open>fn _ => Context.mapping I (Monad_Methods.select_method_branch "StateRel")\<close>
end
bundle monad_err_methods
begin
declaration \<open>fn _ => Context.mapping I (Monad_Methods.select_method_branch "MonadErr")\<close>
end

end
