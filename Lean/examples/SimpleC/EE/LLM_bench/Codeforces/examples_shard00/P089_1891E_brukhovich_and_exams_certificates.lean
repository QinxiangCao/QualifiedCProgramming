import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_lib

namespace CF00P089
open AUXLib MaxMinLib
noncomputable section

theorem evidence_spec {a : List Int} {k out : Int}
    (h : ExamOptimalityEvidence a k out) : Spec k a out := by
  rcases h with ⟨result, hf, hs, hl⟩
  exact ⟨(result,out), ⟨⟨hf,hs⟩, fun other ho => hl other.1 other.2 ho.1 ho.2⟩, rfl⟩

theorem certificate_projects {a blocks : List Int} {base pairs : Int}
    (hs : ExamSadness a base) (hp : PairSavingsPrefix a (Zlength a) pairs)
    (hb : InteriorOneRunPrefix a (Zlength a) blocks)
    (hc : ExamJointOptimizationCertificate a base pairs blocks) :
    OptimizationSafetyBounds base pairs blocks ∧ ExamOptimizationSummary a base pairs blocks := by
  refine ⟨⟨hc.1.2.2.1,hc.1.2.2.2.1,hc.1.2.2.2.2.1⟩,hs,hp,hb,?_⟩
  intro k sorted use next remaining sadness out hk hperm hinc hu hg hstop hf
  exact evidence_spec (hc.2 k sorted use next remaining sadness out hk hperm hinc hu hg hstop hf)

theorem simplified_full_restricted {a result : List Int} {k : Int}
    (h : SimplifiedExams a k result) : RestrictedSimplifiedExams a (Zlength a) k result := by
  rcases h with ⟨chosen,hr,hc,hl,hv⟩
  refine ⟨chosen,hr,hc,hl,hv,?_⟩
  intro lo hi hb hlate
  have := hb.2.1
  omega

theorem charging_full {a blocks : List Int} {base pairs : Int}
    (hj : JointPairBlockPrefix a (Zlength a) base pairs blocks)
    (hc : ExamCompetitorChargingPrefix a (Zlength a) base pairs blocks) :
    ExamJointOptimizationCertificate a base pairs blocks := by
  refine ⟨hj,?_⟩
  intro k sorted use next remaining sadness out hk hperm hinc hu hg hstop hf
  rcases hc k sorted use next remaining sadness out hk hperm hinc hu hg hstop hf with ⟨result,hr,hs,hl⟩
  exact ⟨result,hr,hs,fun other sad ho hso => hl other sad (simplified_full_restricted ho) hso⟩

theorem collection_append {a collected : List Int} {base pairs len : Int}
    (hc : ExamBlockCollectionCertificate a base pairs collected) :
    ExamBlockCollectionCertificate a base pairs (collected++[len]) := by
  intro future hp
  simpa only [List.append_assoc,List.singleton_append] using
    hc (len::future) (by simpa only [List.append_assoc,List.singleton_append] using hp)

theorem collection_full {a collected : List Int} {base pairs : Int}
    (hp : InteriorOneRunPrefix a (Zlength a) collected)
    (hc : ExamBlockCollectionCertificate a base pairs collected) :
    ExamJointOptimizationCertificate a base pairs collected := by
  simpa only [List.append_nil] using hc [] (by simpa only [List.append_nil] using hp)

theorem canonical_collection_append {a collected : List Int} {base pairs len : Int}
    (hc : CanonicalExamBlockCollectionCertificate a base pairs collected) :
    CanonicalExamBlockCollectionCertificate a base pairs (collected++[len]) := by
  intro future hp
  simpa only [List.append_assoc,List.singleton_append] using
    hc (len::future) (by simpa only [List.append_assoc,List.singleton_append] using hp)

theorem canonical_collection_full {a collected : List Int} {base pairs : Int}
    (hp : CanonicalInteriorOneRunPrefix a (Zlength a) collected)
    (hc : CanonicalExamBlockCollectionCertificate a base pairs collected) :
    ExamJointOptimizationCertificate a base pairs collected := by
  simpa only [List.append_nil] using hc [] (by simpa only [List.append_nil] using hp)

theorem simplified_prefix_full {a result : List Int} {k : Int}
    (h : SimplifiedExams a k result) : PrefixSimplifiedExams a (Zlength a) k result := by
  rcases h with ⟨chosen,hr,hc,hl,hv⟩
  exact ⟨chosen,hr,fun i hi => (hr i hi).2,hc,hl,hv⟩

theorem prefix_lower_zero (a blocks : List Int) (base pairs : Int) :
    ExamPrefixLowerBound a 0 base pairs blocks := Or.inl rfl

theorem prefix_completion {a blocks : List Int} {base pairs : Int}
    (hn : 0 < Zlength a)
    (hj : JointPairBlockPrefix a (Zlength a) base pairs blocks)
    (hl : ExamPrefixLowerBound a (Zlength a) base pairs blocks)
    (hu : ExamGreedyAttainability a base pairs blocks) :
    ExamJointOptimizationCertificate a base pairs blocks := by
  rcases hl with hz | hl
  · omega
  refine ⟨hj,?_⟩
  intro k sorted use next remaining sadness out hk hperm hinc huse hg hstop hf
  rcases hu k sorted use next remaining sadness out hk hperm hinc huse hg hstop hf with ⟨result,hr,hs⟩
  refine ⟨result,hr,hs,?_⟩
  intro other sad ho hso
  exact hl k sorted use next remaining sadness out hk hperm hinc huse hg hstop hf
    other sad (simplified_prefix_full ho) hso

end
end CF00P089
