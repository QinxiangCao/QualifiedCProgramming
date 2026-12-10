import SimpleC.stdlib.glibc.memmove_lib
namespace SimpleC.stdlib.glibc.memmove_contract_lib
def mm_forward_ok (s d n : Int) := d ≤ s ∨ s + n ≤ d
end SimpleC.stdlib.glibc.memmove_contract_lib
