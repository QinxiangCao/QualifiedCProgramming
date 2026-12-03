import GraphLib.reachable.reachable_basic
import GraphLib.reachable.path
import ListLib.General.NoDup

namespace GraphLib

universe u v w p

variable {G : Type u} {V : Type v} {E : Type w}
  [pg : Graph G V E] [gv : GValid G] {P : Type p} [path : Path G V E P]

def valid_vpath (g : G) (x : V) (vs : List V) (y : V) : Prop :=
  ∃ a : P, path_valid g a ∧ vertex_in_path a = vs ∧ head a = x ∧ tail a = y

local notation "VP" => valid_vpath (P := P)

theorem valid_vpath_not_nil (g : G) (x : V) (vs : List V) (y : V)
    (h : VP g x vs y) : vs ≠ [] := by
  rcases h with ⟨a, ha, rfl, _, _⟩
  exact path_valid_vertex_not_nil g a ha

variable [emptypath : EmptyPath G V E P path]

theorem valid_vpath_empty (g : G) (x : V) : VP g x [x] x := by
  have ha := empty_path_valid g x (P := P)
  refine ⟨empty_path x, ha, empty_path_vertex x, ?_, ?_⟩
  · have h := head_valid g (empty_path x : P) ha
    rw [empty_path_vertex] at h
    exact Option.some.inj h
  · have h := tail_valid g (empty_path x : P) ha
    rw [empty_path_vertex] at h
    exact Option.some.inj h

omit emptypath in
theorem valid_vpath_empty_inv (g : G) (x z y : V) (h : VP g x [z] y) :
    x = z ∧ y = z := by
  rcases h with ⟨a, ha, hv, hh, ht⟩
  have h1 := head_valid g a ha
  have h2 := tail_valid g a ha
  rw [hv, hh] at h1
  rw [hv, ht] at h2
  exact ⟨Option.some.inj h1, Option.some.inj h2⟩

variable [singlepath : SinglePath G V E P path]

omit emptypath in
theorem single_vpath_valid (g : G) (x y : V) (h : step g x y) : VP g x [x, y] y := by
  rcases h with ⟨e, he⟩
  have ha := single_path_valid g x y e he (P := P)
  refine ⟨single_path x y e, ha, single_path_vertex x y e, ?_, ?_⟩
  · have hh := head_valid g (single_path x y e : P) ha
    rw [single_path_vertex] at hh
    exact Option.some.inj hh
  · have ht := tail_valid g (single_path x y e : P) ha
    rw [single_path_vertex] at ht
    exact Option.some.inj ht

omit emptypath singlepath in
theorem valid_vpath_single_inv (g : G) (x a b y : V) (h : VP g x [a, b] y) :
    x = a ∧ y = b ∧ step g a b := by
  rcases h with ⟨q, hq, hv, hh, ht⟩
  have h1 := head_valid g q hq
  have h2 := tail_valid g q hq
  rw [hv, hh] at h1
  rw [hv, ht] at h2
  refine ⟨Option.some.inj h1, Option.some.inj h2, ?_⟩
  have hs := vpath_iff_epath g q hq
  have hl := hs.vpath_iff_epath_length
  cases he : edge_in_path q with
  | nil => simp [hv, he] at hl
  | cons e es =>
      refine ⟨e, hs.vpath_iff_epath_step 0 a b e ⟨Nat.zero_le _, ?_⟩ ?_ ?_ ?_⟩
      · simp [he]
      · simp [he]
      · simp [hv]
      · simp [hv]

variable [concatpath : ConcatPath G V E P path]

omit emptypath singlepath in
theorem valid_vpath_app (g : G) (x : V) (vs : List V) (y : V) (ws : List V) (z : V)
    (h1 : VP g x vs y) (h2 : VP g y ws z) : VP g x (vs ++ ws.tail) z := by
  rcases h1 with ⟨a, ha, rfl, hah, hat⟩
  rcases h2 with ⟨b, hb, rfl, hbh, hbt⟩
  have hc := hat.trans hbh.symm
  exact ⟨concat_path a b, concat_path_valid g a b ha hb hc, concat_path_vertex a b,
    (path_concat_head_elim g a b ha hb hc).trans hah,
    (path_concat_tail_elim g a b ha hb hc).trans hbt⟩

variable [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]

theorem valid_vpath_inv_1n (g : G) (x : V) (vs : List V) (y : V) (h : VP g x vs y) :
    (x = y ∧ vs = [x]) ∨ (∃ z rest, vs = x :: rest ∧ step g x z ∧ VP g z rest y) := by
  rcases h with ⟨a, ha, hav, hah, hat⟩
  have hs := destruct_1n_spec g a ha
  change path_cons_spec g a (destruct_1n_path g a ha) at hs
  cases hd : destruct_1n_path g a ha with
  | DestructBase1n z =>
      rw [hd] at hs
      change a = empty_path z at hs
      subst a
      have hh := head_valid g (empty_path z : P) ha
      have ht := tail_valid g (empty_path z : P) ha
      rw [empty_path_vertex] at hh ht hav
      have hh' : head (empty_path z : P) = z := Option.some.inj hh
      have ht' : tail (empty_path z : P) = z := Option.some.inj ht
      exact Or.inl ⟨hah.symm.trans (hh'.trans (ht'.symm.trans hat)),
        hav.symm.trans (congrArg (fun z => [z]) (hh'.symm.trans hah))⟩
  | DestructStep1n b x' y' e =>
      rw [hd] at hs
      change path_valid g b ∧ head b = y' ∧ step_aux g e x' y' ∧
        a = concat_path (single_path x' y' e) b at hs
      rcases hs with ⟨hb, hbh, he, heq⟩
      have hsv := single_path_valid g x' y' e he (P := P)
      have hsh := head_valid g (single_path x' y' e : P) hsv
      have hst := tail_valid g (single_path x' y' e : P) hsv
      rw [single_path_vertex] at hsh hst
      have hsh' : head (single_path x' y' e : P) = x' := Option.some.inj hsh
      have hst' : tail (single_path x' y' e : P) = y' := Option.some.inj hst
      have hconn := hst'.trans hbh.symm
      subst a
      have hx : x' = x := hsh'.symm.trans ((path_concat_head_elim g _ _ hsv hb hconn).symm.trans hah)
      have hy : tail b = y := (path_concat_tail_elim g _ _ hsv hb hconn).symm.trans hat
      have hv : vertex_in_path b = y' :: (vertex_in_path b).tail := by
        have hh := head_valid g b hb
        rw [hbh] at hh
        cases hvb : vertex_in_path b with
        | nil => exact False.elim (path_valid_vertex_not_nil g b hb hvb)
        | cons q qs =>
            rw [hvb] at hh
            exact congrArg (fun q => q :: qs) (Option.some.inj hh).symm
      refine Or.inr ⟨y', vertex_in_path b, ?_, ?_, b, hb, rfl, hbh, hy⟩
      · rw [concat_path_vertex, single_path_vertex] at hav
        rw [← hav, hx, hv]
        rfl
      · exact ⟨e, hx ▸ he⟩

theorem valid_vpath_cons_inv (g : G) (x : V) (vs : List V) (y : V)
    (h : VP g x (x :: vs) y) : (vs = [] ∧ x = y) ∨ ∃ z, step g x z ∧ VP g z vs y := by
  rcases valid_vpath_inv_1n g x (x :: vs) y h with ⟨hxy, heq⟩ | ⟨z, rest, heq, hs, hr⟩
  · exact Or.inl ⟨List.cons.inj heq |>.2, hxy⟩
  · cases (List.cons.inj heq).2
    exact Or.inr ⟨z, hs, hr⟩

theorem valid_vpath_start (g : G) (x : V) (vs : List V) (y : V) (h : VP g x vs y) :
    ∃ rest, vs = x :: rest := by
  rcases valid_vpath_inv_1n g x vs y h with ⟨_, heq⟩ | ⟨_, rest, heq, _⟩
  · exact ⟨[], heq⟩
  · exact ⟨rest, heq⟩

theorem valid_vpath_cons (g : G) (x y : V) (vs : List V) (z : V)
    (hs : step g x y) (h : VP g y vs z) : VP g x (x :: vs) z := by
  rcases valid_vpath_start g y vs z h with ⟨rest, rfl⟩
  exact valid_vpath_app g x [x, y] y (y :: rest) z (single_vpath_valid g x y hs) h

theorem valid_vpath_app_inv (g : G) (x : V) (vs : List V) (y : V) (ws : List V) (z : V)
    (h : VP g x (vs ++ y :: ws) z) : VP g x (vs ++ [y]) y ∧ VP g y (y :: ws) z := by
  induction vs generalizing x with
  | nil =>
      rcases valid_vpath_start g x (y :: ws) z h with ⟨rest, heq⟩
      have hxy := (List.cons.inj heq).1
      subst x
      exact ⟨valid_vpath_empty g y, h⟩
  | cons a vs ih =>
      rcases valid_vpath_inv_1n g x ((a :: vs) ++ y :: ws) z h with
        ⟨_, heq⟩ | ⟨b, rest, heq, hs, hr⟩
      · have := congrArg List.length heq
        simp at this
      · have heq' := List.cons.inj heq
        rcases heq' with ⟨rfl, rfl⟩
        rcases ih b hr with ⟨hpre, hpost⟩
        exact ⟨valid_vpath_cons g a b (vs ++ [y]) y hs hpre, hpost⟩

theorem valid_vpath_ind_1n (g : G) (X : V -> List V -> V -> Prop)
    (hbase : ∀ y, X y [y] y)
    (hind : ∀ x y vs z, step g x y -> VP g y vs z -> X y vs z -> X x (x :: vs) z)
    (x : V) (vs : List V) (y : V) (h : VP g x vs y) : X x vs y := by
  induction vs generalizing x y with
  | nil => exact (valid_vpath_not_nil g x [] y h rfl).elim
  | cons a vs ih =>
      rcases valid_vpath_inv_1n g x (a :: vs) y h with
        ⟨hxy, heq⟩ | ⟨b, rest, heq, hs, hr⟩
      · rw [heq, hxy]
        exact hbase y
      · rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact hind a b vs y hs hr (ih b y hr)

theorem valid_vpath_ind_n1 (g : G) (X : V -> List V -> V -> Prop)
    (hbase : ∀ y, X y [y] y)
    (hind : ∀ x vs y z, VP g x vs y -> X x vs y -> step g y z -> X x (vs ++ [z]) z)
    (x : V) (vs : List V) (y : V) (h : VP g x vs y) : X x vs y := by
  have aux : ∀ b ws c, VP g b ws c ->
      ∀ a qs, VP g a qs b -> X a qs b -> X a (qs ++ ws.tail) c := by
    apply valid_vpath_ind_1n g
    · intro b a qs _ hq
      simpa using hq
    · intro b c ws d hs hw ih a qs hq hx
      rcases valid_vpath_start g c ws d hw with ⟨rest, rfl⟩
      have hq' : VP g a (qs ++ [c]) c :=
        valid_vpath_app g a qs b [b, c] c hq (single_vpath_valid g b c hs)
      simpa [List.append_assoc] using ih a (qs ++ [c]) hq' (hind a qs b c hq hx hs)
  rcases valid_vpath_start g x vs y h with ⟨rest, rfl⟩
  exact aux x (x :: rest) y h x [x] (valid_vpath_empty g x) (hbase x)

theorem valid_vpath_inv_n1 (g : G) (x : V) (vs : List V) (y : V) (h : VP g x vs y) :
    (x = y ∧ vs = [x]) ∨ ∃ rest z, vs = rest ++ [y] ∧ VP g x rest z ∧ step g z y := by
  apply valid_vpath_ind_n1 g _ (fun _ => Or.inl ⟨rfl, rfl⟩) _ x vs y h
  intro a qs b c hq _ hs
  exact Or.inr ⟨qs, b, rfl, hq, hs⟩

theorem valid_vpath_end (g : G) (x : V) (vs : List V) (y : V) (h : VP g x vs y) :
    ∃ rest, vs = rest ++ [y] := by
  rcases valid_vpath_inv_n1 g x vs y h with ⟨rfl, rfl⟩ | ⟨rest, _, heq, _⟩
  · exact ⟨[], rfl⟩
  · exact ⟨rest, heq⟩

theorem valid_vpath_snoc (g : G) (x : V) (vs : List V) (y z : V)
    (h : VP g x vs y) (hs : step g y z) : VP g x (vs ++ [z]) z := by
  rcases valid_vpath_end g x vs y h with ⟨rest, rfl⟩
  exact valid_vpath_app g x (rest ++ [y]) y [y, z] z h (single_vpath_valid g y z hs)

theorem valid_vpath_snoc_inv (g : G) (x : V) (vs : List V) (z y : V)
    (h : VP g x (vs ++ [z, y]) y) : VP g x (vs ++ [z]) z ∧ step g z y := by
  rcases valid_vpath_app_inv g x vs z [y] y h with ⟨hp, hs⟩
  exact ⟨hp, (valid_vpath_single_inv g z z y y hs).2.2⟩

theorem valid_vpath_reachable (g : G) (x : V) (vs : List V) (y : V)
    (h : VP g x vs y) : reachable g x y := by
  apply valid_vpath_ind_1n g (fun a _ b => reachable g a b) _ _ x vs y h
  · intro a
    exact ⟨0, rfl⟩
  · intro a b _ c hs _ hr
    exact step_reachable_reachable a b c hs hr

theorem reachable_valid_vpath (g : G) (x y : V) (h : reachable g x y) :
    ∃ vs, VP g x vs y := by
  change clos_refl_trans (step g) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨[a], valid_vpath_empty g a⟩
  | hstep a b c hs _ ih =>
      rcases ih with ⟨vs, hv⟩
      exact ⟨a :: vs, valid_vpath_cons g a b vs c hs hv⟩

def is_simple_vpath (g : G) (x : V) (vs : List V) (y : V) : Prop :=
  VP g x vs y ∧ vs.Nodup

theorem valid_vpath_remove_cycle (g : G) (x y : V) (l1 : List V) (z : V) (l2 l3 : List V)
    (h : VP g x (l1 ++ (z :: (l2 ++ z :: l3))) y) : VP g x (l1 ++ z :: l3) y := by
  have h : VP g x ((l1 ++ z :: l2) ++ z :: l3) y := by
    simpa only [List.append_assoc, List.cons_append] using h
  have hsplit := valid_vpath_app_inv g x (l1 ++ z :: l2) z l3 y h
  have hp := (valid_vpath_app_inv g x l1 z (l2 ++ [z]) z (by
    simpa only [List.append_assoc, List.cons_append] using hsplit.1)).1
  simpa only [List.tail_cons, List.append_assoc, List.cons_append, List.nil_append] using
    valid_vpath_app g x (l1 ++ [z]) z (z :: l3) y hp hsplit.2

theorem valid_vpath_simple (g : G) (x : V) (vs : List V) (y : V) (h : VP g x vs y) :
    ∃ qs, is_simple_vpath (P := P) g x qs y := by
  classical
  have aux : ∀ n, ∀ xs : List V, xs.length = n -> VP g x xs y ->
      ∃ qs, is_simple_vpath (P := P) g x qs y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro xs hn hx
        by_cases hd : xs.Nodup
        · exact ⟨xs, hx, hd⟩
        · rcases ListLib.Nodup_exists_repetition xs hd with ⟨z, l1, l2, l3, rfl⟩
          refine ih (l1 ++ z :: l3).length ?_ (l1 ++ z :: l3) rfl ?_
          · simp only [List.length_append, List.length_cons] at hn ⊢
            omega
          · exact valid_vpath_remove_cycle g x y l1 z l2 l3 (by
              simpa only [List.append_assoc, List.cons_append] using hx)
  exact aux vs.length vs rfl h

def is_vpath_through_exactly_vset (g : G) (x : V) (vs : List V) (y : V) (vset : V -> Prop) : Prop :=
  VP g x vs y ∧ ∀ z, vset z ↔ ∃ p1 p2,
    VP g x (x :: p1 ++ [z]) z ∧ VP g z (z :: p2 ++ [y]) y ∧
      (x :: p1) ++ z :: (p2 ++ [y]) = vs

theorem is_vpath_through_exactly_vset_correct (g : G) (x : V) (vs : List V) (y : V)
    (h : VP g x vs y) :
    is_vpath_through_exactly_vset (P := P) g x vs y (fun z => z ∈ vs.tail.dropLast) := by
  refine ⟨h, ?_⟩
  intro z
  constructor
  · intro hz
    rcases valid_vpath_start g x vs y h with ⟨rest, rfl⟩
    rcases ListLib.list_snoc_destruct rest with rfl | ⟨last, mid, rfl⟩
    · simp at hz
    · have hy : last = y := by
        rcases valid_vpath_end g x (x :: (mid ++ [last])) y h with ⟨pre, heq⟩
        have heq' : (x :: mid) ++ [last] = pre ++ [y] := heq
        exact List.singleton_inj.mp (List.append_inj_right' heq' rfl)
      subst last
      have hz' : z ∈ mid := by simpa using hz
      rcases List.mem_iff_append.mp hz' with ⟨p1, p2, rfl⟩
      have hsplit := valid_vpath_app_inv g x (x :: p1) z (p2 ++ [y]) y (by
        simpa [List.append_assoc] using h)
      exact ⟨p1, p2, hsplit.1, hsplit.2, by simp [List.append_assoc]⟩
  · rintro ⟨p1, p2, _, _, rfl⟩
    change z ∈ (p1 ++ z :: (p2 ++ [y])).dropLast
    rw [← List.cons_append, ← List.append_assoc, List.dropLast_concat]
    exact List.mem_append_right _ List.mem_cons_self

end GraphLib
