import SimpleC.stdlib.musl.monad.two_way_rel_lib

namespace SimpleC.stdlib.musl.monad.search_cursor_refinement
open AUXLib MonadLib SimpleC.stdlib.musl.monad.two_way_rel_lib

noncomputable def cursor_program (periodic : Bool) (text patn : List Int) (cut q pos memory : Int) :=
  if periodic then generic_match_periodic_from text patn cut q pos memory
  else generic_match_from text patn cut q pos
noncomputable def right_program (periodic : Bool) (text patn : List Int) (cut q pos memory k : Int) :=
  if periodic then generic_match_periodic_from_right text patn cut q pos memory k
  else generic_match_from_right text patn cut q pos k
noncomputable def left_program (periodic : Bool) (text patn : List Int) (cut q pos memory k : Int) :=
  if periodic then generic_match_periodic_from_left text patn cut q pos memory (k - 1)
  else generic_match_from_left text patn cut q pos 0 (k - 1)
def cursor_config (periodic : Bool) (patn : List Int) (p q memory remembered : Int) :=
  if periodic then q = p ∧ remembered = Zlength patn - p
  else memory = 0 ∧ remembered = 0

/- Only the concrete Option Int refinement needed by these goals is inlined.
   The source's generic higher-universe `refines` API is not exported here:
   the existing Lean MonadErr dependency currently restricts results to Type 0. -/
private def refinesSearch (before after : program Unit (Option Int)) : Prop :=
  ∀ X, safeExec ATrue before X → safeExec ATrue after X

noncomputable def search_cursor (text patn : List Int) (cut p remembered pos memory : Int) :=
  ∃ periodic q, cursor_config periodic patn p q memory remembered ∧
    refinesSearch (two_way_generic_prog text patn) (cursor_program periodic text patn cut q pos memory)
noncomputable def search_right_cursor (text patn : List Int) (cut p remembered pos memory k : Int) :=
  ∃ periodic q, cursor_config periodic patn p q memory remembered ∧
    refinesSearch (two_way_generic_prog text patn) (cursor_program periodic text patn cut q pos memory) ∧
    refinesSearch (two_way_generic_prog text patn) (right_program periodic text patn cut q pos memory k)
noncomputable def search_left_cursor (text patn : List Int) (cut p remembered pos memory k : Int) :=
  ∃ periodic q, cursor_config periodic patn p q memory remembered ∧
    refinesSearch (two_way_generic_prog text patn) (cursor_program periodic text patn cut q pos memory) ∧
    refinesSearch (two_way_generic_prog text patn) (left_program periodic text patn cut q pos memory k)

end SimpleC.stdlib.musl.monad.search_cursor_refinement
