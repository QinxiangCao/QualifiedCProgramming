theory register_typeclass
  imports "./Unifysl_Coqlib"
begin

(*
  Rocq: Rocq/unifysl/lib/register_typeclass.v
  Rocq SHA-256: B27E72B89160192642113A12BCA3E65B1C8EAE1375C7596CBBF4B0AA428D61C5
  Lean: Lean/unifysl/Unifysl/Lib/register_typeclass.lean
  Lean SHA-256: BB7661A7F533F61A1CAB3D6A972907C4E0D019D4155BECE4D0A655DB9E014AC3

  Rocq stores heterogeneous values in type-class search.  Isabelle has no
  heterogeneous HOL container, so the logical marker remains polymorphic and
  registered marker facts are held in theory data by named_theorems.  The ML
  API below is the common implementation used by extension methods.
*)

definition RegisterClass :: "'kind \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> bool" where
  "RegisterClass Kind a n \<longleftrightarrow> True"

lemma RegisterClass_intro: "RegisterClass Kind a n"
  unfolding RegisterClass_def by simp

named_theorems register_class

ML \<open>
structure Register_Typeclass =
struct
  fun dest_entry thm =
    (case Thm.prop_of thm of
      Const (@{const_name Trueprop}, _) $
        (Const (@{const_name RegisterClass}, _) $ kind $ value $ index) =>
          SOME (kind, value, snd (HOLogic.dest_number index))
    | _ => NONE)
    handle TERM _ => NONE

  fun entries ctxt =
    map_filter (fn thm => Option.map (fn entry => (entry, thm)) (dest_entry thm))
      (Named_Theorems.get ctxt @{named_theorems register_class})

  fun get_nth ctxt kind n =
    get_first
      (fn ((kind', value, n'), thm) =>
        if n = n' andalso Term.aconv_untyped (kind, kind')
        then SOME (value, thm) else NONE)
      (entries ctxt)

  fun get_nth' ctxt kind n = get_nth ctxt kind n

  fun rec_from_n n f =
    (case f n of
      NONE => []
    | SOME x => x :: rec_from_n (n + 1) f)

  fun discharge ctxt facts rule =
    if Thm.nprems_of rule = 0 then Seq.single rule
    else Seq.maps (discharge ctxt facts)
      (Thm.biresolution (SOME ctxt) false (map (pair false) facts) 1 rule)

  fun pose_proof_instance_as ctxt facts rule =
    Option.map #1 (Seq.pull
      (discharge ctxt (filter (fn th => Thm.nprems_of th=0) facts) rule))
end
\<close>

end
