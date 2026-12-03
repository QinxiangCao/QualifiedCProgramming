import AUXLib.ListLib

namespace SimpleC.EE.LLM_bench.Codeforces.Array2
open AUXLib

def some_rows (rows : List (List Int)) : List (List (Option Int)) :=
  rows.map (List.map Option.some)

def mixed_cell (row : List (Option Int)) (j v : Int) : Prop :=
  Znth j row none = some v

def mixed_val (row : List (Option Int)) (j : Int) : Int :=
  (Znth j row none).getD 0

def mixed_def (row : List (Option Int)) (j : Int) : Prop :=
  ∃ v, Znth j row none = some v

def replace_mixed_row (i : Int) (row : List (Option Int))
    (rows : List (List (Option Int))) : List (List (Option Int)) :=
  replace_Znth i row rows

def replace_row (i : Int) (row : List Int) (rows : List (List Int)) : List (List Int) :=
  replace_Znth i row rows

end SimpleC.EE.LLM_bench.Codeforces.Array2
