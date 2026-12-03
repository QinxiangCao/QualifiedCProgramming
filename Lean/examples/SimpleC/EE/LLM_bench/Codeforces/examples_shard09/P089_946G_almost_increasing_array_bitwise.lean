import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib
import SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_lib

namespace CF09P089
open AUXLib
open SimpleC.EE.LLM_bench.Data_structures.binary_indexed_tree.binary_indexed_tree_lib

theorem lowbit_bounds {x : Int} (hx : 0 < x) : 1 ≤ MaxBitLowbit x ∧ MaxBitLowbit x ≤ x :=
  FenwickLowbit_bounds x hx
theorem nodelo_bounds {x : Int} (hx : 0 < x) : 1 ≤ MaxBitNodeLo x ∧ MaxBitNodeLo x ≤ x :=
  FenwickNodeLo_bounds x hx
theorem covers_self {x : Int} (hx : 0 < x) : MaxBitCovers x x := FenwickCovers_self x hx
theorem successor_covers {cursor target : Int} (hc : 0 < cursor) (h : MaxBitCovers cursor target) :
    MaxBitCovers (cursor+MaxBitLowbit cursor) target :=
  Fenwick_add_successor_covers__add_progress_bitwise cursor target hc h
theorem successor_gap {cursor node : Int} (hc : 0 < cursor)
    (hg : cursor < node ∧ node < cursor+MaxBitLowbit cursor) : cursor < MaxBitNodeLo node :=
  Fenwick_add_successor_gap__add_progress_bitwise cursor node hc hg
theorem query_decreases {x : Int} (hx : 0 < x) : 0 ≤ x-MaxBitLowbit x ∧ x-MaxBitLowbit x < x :=
  Fenwick_query_index_decreases x hx
theorem update_increases {x : Int} (hx : 0 < x) : x < x+MaxBitLowbit x ∧ x+MaxBitLowbit x ≤ 2*x :=
  Fenwick_add_index_increases x hx

end CF09P089
