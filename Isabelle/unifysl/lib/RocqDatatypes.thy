theory RocqDatatypes
  imports Main
begin

text \<open>
  Shared representation of Rocq's standard three-way comparison result.
  CompCert's six-way comparison operation is a different source datatype and
  deliberately remains separate.
\<close>

datatype (plugins del: "quickcheck") comparison = Lt | Eq | Gt

end
