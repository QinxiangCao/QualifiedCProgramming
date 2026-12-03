import SimpleC.EE.LLM_bench.Algorithms.Floyd.concrete_graphs
namespace FloydAdjacencyMatrix2Darray
open MaxMinLib
set_option maxHeartbeats 1000000
def abstract_distance_nonnegative : Option Int→Prop | some z=>0≤z | none=>True
def distance_as_observed_cell : Option Int→Int
  | some z=>if z<FloydGraph.infinity then z else FloydGraph.infinity
  | none=>FloydGraph.infinity
theorem observed_bounds (d:Option Int) (h:abstract_distance_nonnegative d):
    0≤distance_as_observed_cell d ∧ distance_as_observed_cell d≤FloydGraph.infinity:=by
  cases d with
  | none=>change 0≤1000000000 ∧ (1000000000:Int)≤1000000000;omega
  | some z=>
    change 0≤z at h
    simp only[distance_as_observed_cell]
    (try split_ifs) <;> unfold FloydGraph.infinity at * <;> omega
theorem relax_nonnegative (a b c:Option Int) (ha:abstract_distance_nonnegative a)
    (hb:abstract_distance_nonnegative b) (hc:abstract_distance_nonnegative c):
    abstract_distance_nonnegative (Z_op_min a (Z_op_plus b c)):=by
  cases a <;> cases b <;> cases c <;>
    simp only[abstract_distance_nonnegative,Z_op_min,Z_op_plus,min_def] at * <;>
    (try split_ifs) <;> omega
theorem observed_relax (a b c:Option Int) (ha:abstract_distance_nonnegative a)
    (hb:abstract_distance_nonnegative b) (hc:abstract_distance_nonnegative c):
    distance_as_observed_cell (Z_op_min a (Z_op_plus b c))=
      min (distance_as_observed_cell a) (min FloydGraph.infinity (distance_as_observed_cell b+distance_as_observed_cell c)):=by
  cases a <;> cases b <;> cases c <;>
    simp only[abstract_distance_nonnegative,Z_op_min,Z_op_plus,distance_as_observed_cell,min_def] at * <;>
    (try split_ifs) <;> unfold FloydGraph.infinity at * <;> omega
theorem observed_update (a b c:Option Int) (ha:abstract_distance_nonnegative a)
    (hb:abstract_distance_nonnegative b) (hc:abstract_distance_nonnegative c)
    (hi:distance_as_observed_cell b+distance_as_observed_cell c<distance_as_observed_cell a):
    distance_as_observed_cell (Z_op_min a (Z_op_plus b c))=distance_as_observed_cell b+distance_as_observed_cell c:=by
  rw[observed_relax a b c ha hb hc]
  have hh:=observed_bounds a ha
  rw[min_eq_right (by omega),min_eq_right (by omega)]
theorem observed_no_update (a b c:Option Int) (ha:abstract_distance_nonnegative a)
    (hb:abstract_distance_nonnegative b) (hc:abstract_distance_nonnegative c)
    (h:distance_as_observed_cell c≥FloydGraph.infinity ∨ distance_as_observed_cell b≥FloydGraph.infinity ∨ distance_as_observed_cell b+distance_as_observed_cell c≥distance_as_observed_cell a):
    distance_as_observed_cell (Z_op_min a (Z_op_plus b c))=distance_as_observed_cell a:=by
  rw[observed_relax a b c ha hb hc]
  have h1:=observed_bounds a ha
  have h2:=observed_bounds b hb
  have h3:=observed_bounds c hc
  rw[min_eq_left (by rcases h with h|h|h <;> exact le_min h1.2 (by omega))]
end FloydAdjacencyMatrix2Darray
