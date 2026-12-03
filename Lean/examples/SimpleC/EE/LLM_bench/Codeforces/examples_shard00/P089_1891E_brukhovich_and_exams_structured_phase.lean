import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_structured_choice

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

theorem structured_phase_attainable {a : List Int} {centres : Int → Prop} {blocks : List (Int × Int)} {base use : Int}
    (hn : ∀ j, 0 ≤ j ∧ j < Zlength a → 0 ≤ Znth j a 0) (hs : ExamSadness a base)
    (hp : PairCenterSelection a (Zlength a) centres) (hc : (Set.ncard {i : Int | centres i} : Int)=use)
    (hb : ∀ b ∈ blocks, InteriorOneBlock a b.1 b.2) (hnd : (blocks.map Prod.fst).Nodup) :
    ∃ result, SimplifiedExams a (use+ListLib.sum (blocks.map (fun b => b.2-b.1))) result ∧
      ExamSadness result (base-2*use-ListLib.sum (blocks.map (fun b => b.2-b.1+1))) := by
  let chosen := StructuredChoice centres blocks
  have hbounded : ∀ i, chosen i → 0 ≤ i ∧ i < Zlength a := by
    intro i hi
    rcases hi with hp' | ⟨b,hb',hr⟩
    · have hh := (hp.1 i hp').1
      omega
    · have hv := hb b hb'
      have hh := hv.1
      have hn := hv.2.1
      omega
  have hcount := structured_choice_count hp hb hnd
  have hremoved := structured_removed_count hn hp hb hnd
  obtain ⟨result,hl,hv⟩ := materialize_choice a chosen
  refine ⟨result,⟨chosen,hbounded,?_,hl,hv⟩,?_⟩
  · have he : {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i}={i : Int | chosen i} := by
      ext i
      exact ⟨fun h => h.2,fun h => ⟨hbounded i h,h⟩⟩
    rw [he]
    change (Set.ncard {i : Int | chosen i} : Int)=_ at hcount
    omega
  · have hpart := sadness_partition (chosen:=chosen) hn hs
    change (Set.ncard {i : Int | RemovedEdge a chosen i} : Int)=_ at hremoved
    apply (materialize_sadness hl hv).mpr
    omega

end
end CF00P089
