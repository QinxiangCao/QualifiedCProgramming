import SimpleC.stdlib.glibc.horspool_memmem_lib
import MonadLib.MonadErr.monadesafe_lib

namespace SimpleC.stdlib.glibc.horspool_memmem_rel_lib
open AUXLib MonadLib SimpleC.stdlib.glibc.horspool_memmem_lib
open scoped MonadLib.MonadNotation

def hp_valid_skip (bytes : List Int)
    (hayoff haylen needleoff needlelen position next : Int) : Prop :=
  position < next ∧ ∀ candidate, position ≤ candidate ∧ candidate < next →
    ¬ hp_match_at bytes hayoff haylen needleoff needlelen candidate
def hp_search_body (bytes : List Int)
    (hayoff haylen needleoff needlelen position : Int)
    : program Unit (CntOrBrk Int (Option Int)) :=
  choice
    (testPure (haylen < position + needlelen) ;; MonadErr.ret (.by_break none))
    (choice
      (testPure (hp_match_at bytes hayoff haylen needleoff needlelen position) ;;
       MonadErr.ret (.by_break (some position)))
      (testPure (position + needlelen ≤ haylen) ;;
       next <- any Int ;;
       testPure (hp_valid_skip bytes hayoff haylen needleoff needlelen position next) ;;
       MonadErr.ret (.by_continue next)))
noncomputable def hp_search_from (bytes : List Int)
    (hayoff haylen needleoff needlelen position : Int) : program Unit (Option Int) :=
  repeat_break (hp_search_body bytes hayoff haylen needleoff needlelen) position
def hp_ptr_result (base result : Int) : Option Int :=
  if result = 0 then none else some (result - base)

end SimpleC.stdlib.glibc.horspool_memmem_rel_lib
