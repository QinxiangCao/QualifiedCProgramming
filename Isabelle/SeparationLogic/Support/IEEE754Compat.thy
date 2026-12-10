theory IEEE754Compat
  imports SimpleC_IEEE_Support.IEEE754Compat_Generic
begin

text \<open>
  Stable project entry point for the AFP IEEE-754 compatibility layer.
  The implementation is built in the internal support session so changes do
  not force unrelated SimpleC theories to be reprocessed during development.
\<close>

lemmas qcp_bits_of_float_bounds =
  IEEE754Compat_Core.qcp_bits_of_float_bounds

end
