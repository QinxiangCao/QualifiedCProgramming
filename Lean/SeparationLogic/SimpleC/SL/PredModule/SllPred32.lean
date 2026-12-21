import SimpleC.SL.PredModule.SllCell

namespace SimpleC.SL.PredModule.SllPred32Sig

open AUXLib
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.StoreAux.StoreLibSig

variable (Rules : CStoreRules32Sig) (Fields : SllFieldAddrSig)

-- Only this specialization assumes two 32-bit words per node. The generic
-- list predicates and arbitrary-data cells do not inherit this restriction.
theorem sll_length (x : Int) (l : List Int) :
    Rules.derivable1
      (SllPredSig.sll (SllIntPtrCell Arch32 BigEndian Rules Fields) x l)
      (store_align4_n Arch32 Rules (Zlength l * 2)) := by
  induction l generalizing x with
  | nil =>
      intro state h
      exact ⟨[], ⟨rfl, interval_list_nil⟩, h.2⟩
  | cons a l ih =>
      intro state h
      rcases h with ⟨_, y, stores, tail, hstoresTail, hstores, htail⟩
      rcases hstores with ⟨intState, ptrState, hintPtr, hint, hptr⟩
      have halignInt := store_int_align4 (Arch := Arch32) (Endian := BigEndian)
        Rules (Fields.data_addr x) a intState hint
      have halignPtr := CStoreRules32Sig.store_ptr_align4_32 Rules
        (Fields.next_addr x) y ptrState hptr
      have halignTail := ih y tail htail
      have halignTwo := store_align4_merge (Arch := Arch32) Rules 1 1 stores
        ⟨intState, ptrState, hintPtr, halignInt, halignPtr⟩
      have halignAll := store_align4_merge (Arch := Arch32) Rules
        (1 + 1) (Zlength l * 2) state
        ⟨stores, tail, hstoresTail, halignTwo, halignTail⟩
      have hlen : 1 + 1 + Zlength l * 2 = Zlength (a :: l) * 2 := by
        rw [Zlength_cons]
        omega
      rw [← hlen]
      exact halignAll

theorem sll_length_max (x : Int) (l : List Int) :
    Rules.derivable1
      (SllPredSig.sll (SllIntPtrCell Arch32 BigEndian Rules Fields) x l)
      (Rules.coq_prop (Zlength l * 2 ≤ _root_.Int.max_unsigned / 4 + 1)) := by
  intro state h
  exact store_align4_n_valid (Arch := Arch32) Rules (Zlength l * 2) state
    (sll_length Rules Fields x l state h)

end SimpleC.SL.PredModule.SllPred32Sig
