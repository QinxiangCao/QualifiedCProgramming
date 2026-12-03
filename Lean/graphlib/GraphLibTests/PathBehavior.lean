import GraphLib.reachable.path

namespace GraphLibTests.PathBehavior

open GraphLib

noncomputable section

universe r

instance graph : Graph Unit Unit Int where
  vvalid _ _ := True
  evalid _ _ := True
  step_aux _ _ _ _ := True

instance valid : GValid Unit where
  gvalid _ := True

instance paths : Path Unit Unit Int (List Int) where
  path_valid _ _ := True
  vertex_in_path es := List.replicate (es.length + 1) ()
  head _ := ()
  head_valid _ es _ := by
    change some () = (List.replicate (es.length + 1) ()).head?
    rw [List.replicate_succ]
    rfl
  tail _ := ()
  tail_valid _ es _ := by
    change some () = ListLib.tl_error (List.replicate (es.length + 1) ())
    rw [List.replicate_succ', ListLib.tl_error_last]
  edge_in_path es := es
  vpath_iff_epath _ es _ := ⟨by simp, fun _ _ _ _ _ _ _ _ => trivial⟩

instance empties : EmptyPath Unit Unit Int (List Int) paths where
  empty_path _ := []
  empty_path_valid _ _ := trivial
  empty_path_vertex _ := rfl

instance singles : SinglePath Unit Unit Int (List Int) paths where
  single_path _ _ e := [e]
  single_path_valid _ _ _ _ _ := trivial
  single_path_vertex _ _ _ := rfl
  single_path_edge _ _ _ := rfl

instance concats : ConcatPath Unit Unit Int (List Int) paths where
  concat_path := List.append
  concat_path_valid _ _ _ _ _ _ := trivial
  concat_path_vertex a b := by
    change List.replicate ((a ++ b).length + 1) () =
      List.replicate (a.length + 1) () ++ (List.replicate (b.length + 1) ()).tail
    rw [List.replicate_succ (n := b.length), List.tail_cons,
      List.replicate_append_replicate, List.length_append, Nat.add_right_comm]
  concat_path_edge _ _ := rfl

instance extensional : PathExtensionality Unit Unit Int (List Int) paths where
  path_ext _ _ _ _ _ _ he := he

def consInd : PathInd1n.{0,0,0,0,r} Unit Unit Int (List Int) paths empties singles concats where
  path_ind1n _ _ h0 hs a _ :=
    List.rec (h0 ()) (fun e es ih => hs () () e es trivial trivial rfl ih) a

def snocInd : PathIndn1.{0,0,0,0,r} Unit Unit Int (List Int) paths empties singles concats where
  path_indn1 _ X h0 hs a _ := by
    let f : ∀ es : List Int, X es.reverse := fun es =>
      List.rec (h0 ()) (fun e es ih => by
        simpa only [List.reverse_cons] using hs () () e es.reverse trivial trivial rfl ih) es
    simpa only [List.reverse_reverse] using f a.reverse

def consView : Destruct1nPath Unit Unit Int (List Int) paths empties singles concats where
  destruct_1n_path _ a _ := match a with
    | [] => DestructBase1n ()
    | e :: es => DestructStep1n es () () e
  destruct_1n_spec _ a _ := by
    cases a with
    | nil => rfl
    | cons e es => exact ⟨trivial, rfl, trivial, rfl⟩

def snocView : Destructn1Path Unit Unit Int (List Int) paths empties singles concats := by
  letI := snocInd.{0}
  exact {
    destruct_n1_path g a h := (build_n1path_via_indn1 g a h).val
    destruct_n1_spec g a h := (build_n1path_via_indn1 g a h).property }

section TransparentCons

local instance : PathInd1n.{0,0,0,0,0} Unit Unit Int (List Int) paths empties singles concats := consInd

example : (build_1npath_via_ind1n () ([] : List Int) trivial).val = DestructBase1n () := rfl
example : (build_1npath_via_ind1n () ([7] : List Int) trivial).val = DestructStep1n [] () () 7 := rfl
example : (build_1npath_via_ind1n () ([7, 8, 9] : List Int) trivial).val = DestructStep1n [8, 9] () () 7 := rfl
example : (build_n1path_via_ind1n () ([] : List Int) trivial).val = DestructBasen1 () := rfl
example : (build_n1path_via_ind1n () ([7] : List Int) trivial).val = DestructStepn1 [] () () 7 := rfl
example : (build_n1path_via_ind1n () ([7, 8, 9] : List Int) trivial).val = DestructStepn1 [7, 8] () () 9 := rfl

end TransparentCons

section TransparentSnoc

local instance : PathIndn1.{0,0,0,0,0} Unit Unit Int (List Int) paths empties singles concats := snocInd

example : (build_n1path_via_indn1 () ([] : List Int) trivial).val = DestructBasen1 () := rfl
example : (build_n1path_via_indn1 () ([7] : List Int) trivial).val = DestructStepn1 [] () () 7 := rfl
example : (build_n1path_via_indn1 () ([7, 8, 9] : List Int) trivial).val = DestructStepn1 [7, 8] () () 9 := rfl
example : (build_1npath_via_indn1 () ([] : List Int) trivial).val = DestructBase1n () := rfl
example : (build_1npath_via_indn1 () ([7] : List Int) trivial).val = DestructStep1n [] () () 7 := rfl
example : (build_1npath_via_indn1 () ([7, 8, 9] : List Int) trivial).val = DestructStep1n [8, 9] () () 7 := rfl

end TransparentSnoc

-- Lifting into a larger data universe does not change the returned view.
section Lifted

local instance : PathInd1n.{0,0,0,0,2} Unit Unit Int (List Int) paths empties singles concats := consInd
example : (build_n1path_via_ind1n.{0,0,0,0,2} () ([7, 8, 9] : List Int) trivial).val =
    DestructStepn1 [7, 8] () () 9 := rfl
example : path_ind1n () (fun _ : List Int => ULift.{2} Nat)
    (fun _ => ⟨0⟩) (fun _ _ _ _ _ _ _ ih => ⟨ih.down + 1⟩)
    [7, 8, 9] trivial = ⟨3⟩ := rfl

end Lifted

noncomputable section OpaqueConversions

local instance : Destruct1nPath Unit Unit Int (List Int) paths empties singles concats := consView

example : PathInd1n.{0,0,0,0,2} Unit Unit Int (List Int) paths empties singles concats := inferInstance
example : PathIndn1.{0,0,0,0,0} Unit Unit Int (List Int) paths empties singles concats := inferInstance
example : Destructn1Path Unit Unit Int (List Int) paths empties singles concats := inferInstance

example (a : List Int) : ∃ d : @PathSnocView (List Int) Int Unit, path_snoc_spec () a d :=
  ⟨destruct_n1_path () a trivial, destruct_n1_spec () a trivial⟩

-- Exercise data-valued length induction, then use its result in a theorem.
example (a : List Int) : Nonempty (ULift.{2} Nat) := by
  exact ⟨path_ind1n () (fun _ : List Int => ULift.{2} Nat)
    (fun _ => ⟨0⟩) (fun _ _ _ _ _ _ _ ih => ⟨ih.down + 1⟩) a trivial⟩

end OpaqueConversions

noncomputable section ReverseConversions

local instance : Destructn1Path Unit Unit Int (List Int) paths empties singles concats := snocView
example : PathInd1n.{0,0,0,0,0} Unit Unit Int (List Int) paths empties singles concats := inferInstance
example : Destruct1nPath Unit Unit Int (List Int) paths empties singles concats := inferInstance
example (a : List Int) : ∃ d : @PathConsView (List Int) Int Unit, path_cons_spec () a d :=
  ⟨destruct_1n_path () a trivial, destruct_1n_spec () a trivial⟩

end ReverseConversions

example : (empty_path () : List Int) = [] := rfl
example : edge_in_path (concat_path ([7] : List Int) [8, 9]) = [7, 8, 9] := rfl
example : vertex_in_path ([7, 8] : List Int) = [(), (), ()] := rfl
example : head (concat_path ([7] : List Int) [8]) = () := path_concat_head_elim () _ _ trivial trivial rfl
example : tail (concat_path ([7] : List Int) [8]) = () := path_concat_tail_elim () _ _ trivial trivial rfl
example : concat_path (concat_path ([7] : List Int) [8]) [9] = concat_path [7] (concat_path [8] [9]) :=
  path_concat_assoc () _ _ _ trivial trivial trivial rfl rfl
example : concat_path (empty_path ()) ([7] : List Int) = [7] := path_concat_id_l () _ trivial
example : concat_path ([7] : List Int) (empty_path ()) = [7] := path_concat_id_r () _ trivial

end

end GraphLibTests.PathBehavior
