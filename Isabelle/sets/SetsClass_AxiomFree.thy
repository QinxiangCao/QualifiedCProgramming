theory SetsClass_AxiomFree
  imports "./SetElement" "./SetsDomain" "./SetElementProperties"
    "./SetProd" "./RelsDomain"
begin

text \<open>
  Rocq's @{text SetsNotation} module is a namespace and local parsing layer.
  The semantic operations are supplied by @{locale SETS}; client theories
  introduce notation in their own locale or bundle so that HOL syntax remains
  unpolluted.
\<close>

locale SetsNotation

text \<open>The module has a locale owner. Bundle declarations are global
  static syntax members and retain that owner's prefix.\<close>
setup \<open>Sign.add_path "SetsNotation"\<close>

bundle scope
begin
end

setup \<open>Sign.parent_path\<close>

end
