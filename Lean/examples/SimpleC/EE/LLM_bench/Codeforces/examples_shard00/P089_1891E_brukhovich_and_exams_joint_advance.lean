import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_blocks_append

namespace CF00P089
open AUXLib
noncomputable section

theorem joint_advance {a lengths : List Int} {lo hi base pairs : Int}
    (hj : JointPairBlockPrefix a lo base pairs lengths) (hle : lo ≤ hi)
    (hp : InteriorOneRunPrefix a hi lengths) : JointPairBlockPrefix a hi base pairs lengths := by
  rcases hj with ⟨hpair,hold,hpos,hpositive,hbound,centres,starts,hcentre,hcount,hlen,hinc,hblocks,hdisjoint⟩
  refine ⟨hpair,hp,hpos,hpositive,hbound,centres,starts,hcentre,hcount,hlen,hinc,?_,hdisjoint⟩
  intro q hq
  have hh := hblocks q hq
  exact ⟨hh.1,by have := hh.2; omega⟩

end
end CF00P089
