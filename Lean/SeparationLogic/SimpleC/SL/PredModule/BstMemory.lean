import SimpleC.SL.PredModule.BstPure
import SimpleC.SL.PredModule.BstNodeStore

/-!
The memory part of Coq `BstPredWithStoreSig`. Key and value ownership, field
addresses, architecture and endian are parameters. Paths run from the hole
towards the root; `store_ptb` owns parent pointer slots, whereas `store_pt`
owns the links from parent nodes to the hole.
-/
namespace SimpleC.SL.PredModule.BstPredWithStoreSig

open SimpleC.SL.Mem SimpleC.SL.CArch SimpleC.SL.CommonAssertion

variable (Arch : CArchSig) (Endian : CEndianSig)
variable (R : CStoreRulesSig Arch Endian) (KV : BstKeyValueSig.{0, 0})
variable (S : BstNodeStoreSig Arch Endian R KV)

def store_tree (p : addr) : tree KV → R.expr
  | .empty => R.andp (R.coq_prop (p = 0)) R.emp
  | .make_tree l k v r =>
    R.andp (R.coq_prop (p ≠ 0)) (R.andp (R.coq_prop (S.valid_key k))
      (R.exp addr fun pl => R.exp addr fun pr =>
        R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
          (S.store_key p k) (S.store_value p v)) (S.store_left p pl))
          (S.store_right p pr)) (store_tree pl l)) (store_tree pr r)))

def store_ptb (p2 p2_root : addr) : partial_tree KV → R.expr
  | [] => R.andp (R.coq_prop (p2 = p2_root)) R.emp
  | .LH k v tr :: rest =>
    R.exp addr fun fa => R.exp addr fun p2_fa => R.exp addr fun bro =>
      R.andp (R.coq_prop (fa ≠ 0)) (R.andp (R.coq_prop (S.valid_key k))
        (R.andp (R.coq_prop (S.left_addr fa = p2))
          (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
            (DerivedPredSig.store_ptr Arch Endian R p2_fa fa)
            (S.store_key fa k)) (S.store_value fa v)) (S.store_right fa bro))
            (store_tree Arch Endian R KV S bro tr)) (store_ptb p2_fa p2_root rest))))
  | .RH k v tr :: rest =>
    R.exp addr fun fa => R.exp addr fun p2_fa => R.exp addr fun bro =>
      R.andp (R.coq_prop (fa ≠ 0)) (R.andp (R.coq_prop (S.valid_key k))
        (R.andp (R.coq_prop (S.right_addr fa = p2))
          (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
            (DerivedPredSig.store_ptr Arch Endian R p2_fa fa)
            (S.store_key fa k)) (S.store_value fa v)) (S.store_left fa bro))
            (store_tree Arch Endian R KV S bro tr)) (store_ptb p2_fa p2_root rest))))

def store_pt (p p_root : addr) : partial_tree KV → R.expr
  | [] => R.andp (R.coq_prop (p = p_root)) R.emp
  | .LH k v tr :: rest =>
    R.exp addr fun fa => R.exp addr fun bro =>
      R.andp (R.coq_prop (fa ≠ 0)) (R.andp (R.coq_prop (S.valid_key k))
        (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
          (S.store_left fa p) (S.store_key fa k)) (S.store_value fa v))
          (S.store_right fa bro)) (store_tree Arch Endian R KV S bro tr))
          (store_pt fa p_root rest)))
  | .RH k v tr :: rest =>
    R.exp addr fun fa => R.exp addr fun bro =>
      R.andp (R.coq_prop (fa ≠ 0)) (R.andp (R.coq_prop (S.valid_key k))
        (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
          (S.store_right fa p) (S.store_key fa k)) (S.store_value fa v))
          (S.store_left fa bro)) (store_tree Arch Endian R KV S bro tr))
          (store_pt fa p_root rest)))

namespace Bst

def store_map (p : addr) (m : mapping KV) : R.expr :=
  R.exp (tree KV) fun tr => R.andp (R.coq_prop (SearchTree KV tr))
    (R.andp (R.coq_prop (Abs KV tr m)) (store_tree Arch Endian R KV S p tr))

end Bst

local notation "ST" => store_tree Arch Endian R KV S
local notation "SP" => store_pt Arch Endian R KV S
local notation "SPB" => store_ptb Arch Endian R KV S

theorem store_tree_zero (p : addr) (tr : tree KV) (hp : p = 0) :
    R.derivable1 (ST p tr) (R.andp (R.coq_prop (tr = .empty)) R.emp) := by
  cases tr with
  | empty => intro state hs; exact ⟨rfl, hs.2⟩
  | make_tree l k v r => intro state hs; exact False.elim (hs.1 hp)

theorem store_tree_not_zero (p : addr) (tr : tree KV) (hp : p ≠ 0) :
    R.derivable1 (ST p tr)
      (R.exp (tree KV) fun l => R.exp KV.key fun k => R.exp KV.value fun v =>
        R.exp (tree KV) fun r => R.exp addr fun pl => R.exp addr fun pr =>
          R.andp (R.coq_prop (tr = .make_tree l k v r))
            (R.andp (R.coq_prop (S.valid_key k))
              (R.andp (R.coq_prop (p ≠ 0)) (R.andp (R.coq_prop (S.valid_key k))
                (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
                  (S.store_key p k) (S.store_value p v)) (S.store_left p pl))
                  (S.store_right p pr)) (ST pl l)) (ST pr r)))))) := by
  cases tr with
  | empty => intro state hs; exact False.elim (hp hs.1)
  | make_tree l k v r =>
    intro state hs
    rcases hs with ⟨hp', hk, pl, pr, hbody⟩
    exact ⟨l, k, v, r, pl, pr, rfl, hk, hp', hk, hbody⟩

theorem store_tree_make_tree (p : addr) (k : KV.key) (v : KV.value)
    (pl pr : addr) (l r : tree KV) (hp : p ≠ 0) (hk : S.valid_key k) :
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
        (S.store_key p k) (S.store_value p v)) (S.store_left p pl))
        (S.store_right p pr)) (ST pl l)) (ST pr r))
      (ST p (.make_tree l k v r)) := by
  intro state hs
  exact ⟨hp, hk, pl, pr, hs⟩

theorem store_tree_size_1 (p : addr) (k : KV.key) (v : KV.value)
    (hp : p ≠ 0) (hk : S.valid_key k) :
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (S.store_key p k) (S.store_value p v))
        (S.store_left p 0)) (S.store_right p 0))
      (ST p (.make_tree .empty k v .empty)) := by
  intro state hs
  rcases R.derivable1_sepcon_emp_r _ state hs with ⟨node, right, hj, hn, hr⟩
  rcases R.derivable1_sepcon_emp_r _ node hn with ⟨fields, left, hj', hf, hl⟩
  exact ⟨hp, hk, 0, 0, node, right, hj,
    ⟨fields, left, hj', hf, ⟨rfl, hl⟩⟩, ⟨rfl, hr⟩⟩

theorem store_ptb_LH (p2_fa fa bro : addr) (k : KV.key) (v : KV.value)
    (tr : tree KV) (hfa : fa ≠ 0) (hk : S.valid_key k) :
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon
        (DerivedPredSig.store_ptr Arch Endian R p2_fa fa) (S.store_key fa k))
        (S.store_value fa v)) (S.store_right fa bro)) (ST bro tr))
      (SPB (S.left_addr fa) p2_fa [.LH k v tr]) := by
  intro state hs
  rcases R.derivable1_sepcon_emp_r _ state hs with ⟨head, tail, hj, hh, ht⟩
  exact ⟨fa, p2_fa, bro, hfa, hk, rfl, head, tail, hj, hh, ⟨rfl, ht⟩⟩

theorem store_ptb_RH (p2_fa fa bro : addr) (k : KV.key) (v : KV.value)
    (tr : tree KV) (hfa : fa ≠ 0) (hk : S.valid_key k) :
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon
        (DerivedPredSig.store_ptr Arch Endian R p2_fa fa) (S.store_key fa k))
        (S.store_value fa v)) (S.store_left fa bro)) (ST bro tr))
      (SPB (S.right_addr fa) p2_fa [.RH k v tr]) := by
  intro state hs
  rcases R.derivable1_sepcon_emp_r _ state hs with ⟨head, tail, hj, hh, ht⟩
  exact ⟨fa, p2_fa, bro, hfa, hk, rfl, head, tail, hj, hh, ⟨rfl, ht⟩⟩

-- Local separation algebra: move a field to the front without changing the
-- left-associated public predicates or adding consumer-side automation.
private theorem memory_move_third (A B C : R.expr) :
    R.derivable1 (R.sepcon (R.sepcon A B) C) (R.sepcon (R.sepcon C A) B) :=
  R.derivable1_trans _ _ _ (R.derivable1_sepcon_comm _ _)
    (R.derivable1_sepcon_assoc1 _ _ _)

theorem store_pt_LH (p fa bro : addr) (k : KV.key) (v : KV.value)
    (tr : tree KV) (hfa : fa ≠ 0) (hk : S.valid_key k) :
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon (S.store_key fa k)
        (S.store_value fa v)) (S.store_left fa p)) (S.store_right fa bro)) (ST bro tr))
      (SP p fa [.LH k v tr]) := by
  intro state hs
  have hbody := R.derivable1_sepcon_mono _ _ _ _
    (R.derivable1_sepcon_mono _ _ _ _ (memory_move_third Arch Endian R _ _ _)
      (R.derivable1_refl _)) (R.derivable1_refl _) state hs
  rcases R.derivable1_sepcon_emp_r _ state hbody with ⟨head, tail, hj, hh, ht⟩
  exact ⟨fa, bro, hfa, hk, head, tail, hj, hh, ⟨rfl, ht⟩⟩

theorem store_pt_RH (p fa bro : addr) (k : KV.key) (v : KV.value)
    (tr : tree KV) (hfa : fa ≠ 0) (hk : S.valid_key k) :
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon (S.store_key fa k)
        (S.store_value fa v)) (S.store_right fa p)) (S.store_left fa bro)) (ST bro tr))
      (SP p fa [.RH k v tr]) := by
  intro state hs
  have hbody := R.derivable1_sepcon_mono _ _ _ _
    (R.derivable1_sepcon_mono _ _ _ _ (memory_move_third Arch Endian R _ _ _)
      (R.derivable1_refl _)) (R.derivable1_refl _) state hs
  rcases R.derivable1_sepcon_emp_r _ state hbody with ⟨head, tail, hj, hh, ht⟩
  exact ⟨fa, bro, hfa, hk, head, tail, hj, hh, ⟨rfl, ht⟩⟩

theorem store_ptb_app (p2 mid root : addr) (pt1 pt2 : partial_tree KV) :
    R.derivable1 (R.sepcon (SPB p2 mid pt1) (SPB mid root pt2))
      (SPB p2 root (pt1 ++ pt2)) := by
  induction pt1 generalizing p2 with
  | nil =>
    intro state hs
    rcases hs with ⟨left, right, hj, ⟨heq, he⟩, hr⟩
    subst p2
    exact R.derivable1_sepcon_emp_l _ state
      (R.derivable1_sepcon_comm _ _ state ⟨left, right, hj, he, hr⟩)
  | cons h rest ih =>
    cases h with
    | LH k v tr =>
      intro state hs
      rcases hs with ⟨left, right, hj, ⟨fa, p2_fa, bro, hf, hk, ha, head, tail, hht, hh, ht⟩, hr⟩
      rcases R.join_assoc head tail right left state hht hj with ⟨tailRight, htr, hresult⟩
      exact ⟨fa, p2_fa, bro, hf, hk, ha, head, tailRight, hresult, hh,
        ih p2_fa tailRight ⟨tail, right, htr, ht, hr⟩⟩
    | RH k v tr =>
      intro state hs
      rcases hs with ⟨left, right, hj, ⟨fa, p2_fa, bro, hf, hk, ha, head, tail, hht, hh, ht⟩, hr⟩
      rcases R.join_assoc head tail right left state hht hj with ⟨tailRight, htr, hresult⟩
      exact ⟨fa, p2_fa, bro, hf, hk, ha, head, tailRight, hresult, hh,
        ih p2_fa tailRight ⟨tail, right, htr, ht, hr⟩⟩

theorem store_pt_app (p mid root : addr) (pt1 pt2 : partial_tree KV) :
    R.derivable1 (R.sepcon (SP p mid pt1) (SP mid root pt2))
      (SP p root (pt1 ++ pt2)) := by
  induction pt1 generalizing p with
  | nil =>
    intro state hs
    rcases hs with ⟨left, right, hj, ⟨heq, he⟩, hr⟩
    subst p
    exact R.derivable1_sepcon_emp_l _ state
      (R.derivable1_sepcon_comm _ _ state ⟨left, right, hj, he, hr⟩)
  | cons h rest ih =>
    cases h with
    | LH k v tr =>
      intro state hs
      rcases hs with ⟨left, right, hj, ⟨fa, bro, hf, hk, head, tail, hht, hh, ht⟩, hr⟩
      rcases R.join_assoc head tail right left state hht hj with ⟨tailRight, htr, hresult⟩
      exact ⟨fa, bro, hf, hk, head, tailRight, hresult, hh,
        ih fa tailRight ⟨tail, right, htr, ht, hr⟩⟩
    | RH k v tr =>
      intro state hs
      rcases hs with ⟨left, right, hj, ⟨fa, bro, hf, hk, head, tail, hht, hh, ht⟩, hr⟩
      rcases R.join_assoc head tail right left state hht hj with ⟨tailRight, htr, hresult⟩
      exact ⟨fa, bro, hf, hk, head, tailRight, hresult, hh,
        ih fa tailRight ⟨tail, right, htr, ht, hr⟩⟩

private theorem memory_sep_comm (A B : R.expr) : R.sepcon A B = R.sepcon B A := by
  funext state
  exact propext ⟨R.derivable1_sepcon_comm A B state,
    R.derivable1_sepcon_comm B A state⟩

private theorem memory_sep_assoc (A B C : R.expr) :
    R.sepcon (R.sepcon A B) C = R.sepcon A (R.sepcon B C) := by
  funext state
  apply propext
  constructor
  · rintro ⟨ab, c, hj, ⟨a, b, hab, ha, hb⟩, hc⟩
    rcases R.join_assoc a b c ab state hab hj with ⟨bc, hbc, hj'⟩
    exact ⟨a, bc, hj', ha, ⟨b, c, hbc, hb, hc⟩⟩
  · exact R.derivable1_sepcon_assoc1 A B C state

private theorem memory_sep_swap (A B C : R.expr) :
    R.sepcon A (R.sepcon B C) = R.sepcon B (R.sepcon A C) := by
  rw [← memory_sep_assoc Arch Endian R, memory_sep_comm Arch Endian R A B,
    memory_sep_assoc Arch Endian R]

private theorem memory_attach_left (K V L P T B X : R.expr) :
    R.sepcon T (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon L K) V) P) B) X) =
    R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon K V) L) P) T) B) X := by
  simp only [memory_sep_assoc Arch Endian R]
  rw [memory_sep_swap Arch Endian R T L,
    memory_sep_swap Arch Endian R T K, memory_sep_swap Arch Endian R T V,
    memory_sep_swap Arch Endian R T P, memory_sep_swap Arch Endian R L K,
    memory_sep_swap Arch Endian R L V]

private theorem memory_attach_right (K V L P T B X : R.expr) :
    R.sepcon T (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon P K) V) L) B) X) =
    R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon K V) L) P) B) T) X := by
  simp only [memory_sep_assoc Arch Endian R]
  rw [memory_sep_swap Arch Endian R T P,
    memory_sep_swap Arch Endian R T K, memory_sep_swap Arch Endian R T V,
    memory_sep_swap Arch Endian R T L, memory_sep_swap Arch Endian R T B,
    memory_sep_swap Arch Endian R P K, memory_sep_swap Arch Endian R P V,
    memory_sep_swap Arch Endian R P L]

theorem store_combine (root p : addr) (pt : partial_tree KV) (tr : tree KV) :
    R.derivable1 (R.sepcon (ST p tr) (SP p root pt))
      (ST root (combine_tree KV pt tr)) := by
  induction pt generalizing p tr with
  | nil =>
    intro state hs
    rcases hs with ⟨left, right, hj, ht, ⟨heq, he⟩⟩
    subst p
    exact R.derivable1_sepcon_emp_l _ state ⟨left, right, hj, ht, he⟩
  | cons h rest ih =>
    cases h with
    | LH k v broTree =>
      intro state hs
      rcases hs with ⟨treeState, pathState, hj, ht, ⟨fa, bro, hf, hk, hpath⟩⟩
      have hinput : (R.sepcon (ST p tr)
          (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
            (S.store_left fa p) (S.store_key fa k)) (S.store_value fa v))
            (S.store_right fa bro)) (ST bro broTree)) (SP fa root rest))) state :=
        ⟨treeState, pathState, hj, ht, hpath⟩
      rw [memory_attach_left Arch Endian R] at hinput
      rcases hinput with ⟨node, tail, hnt, hn, htail⟩
      exact ih fa (.make_tree tr k v broTree) state
        ⟨node, tail, hnt,
          store_tree_make_tree Arch Endian R KV S fa k v p bro tr broTree hf hk node hn,
          htail⟩
    | RH k v broTree =>
      intro state hs
      rcases hs with ⟨treeState, pathState, hj, ht, ⟨fa, bro, hf, hk, hpath⟩⟩
      have hinput : (R.sepcon (ST p tr)
          (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
            (S.store_right fa p) (S.store_key fa k)) (S.store_value fa v))
            (S.store_left fa bro)) (ST bro broTree)) (SP fa root rest))) state :=
        ⟨treeState, pathState, hj, ht, hpath⟩
      rw [memory_attach_right Arch Endian R] at hinput
      rcases hinput with ⟨node, tail, hnt, hn, htail⟩
      exact ih fa (.make_tree broTree k v tr) state
        ⟨node, tail, hnt,
          store_tree_make_tree Arch Endian R KV S fa k v bro p broTree tr hf hk node hn,
          htail⟩

private theorem memory_attach_slot_left (F K V P B X H T : R.expr) :
    R.sepcon (R.sepcon
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon F K) V) P) B) X) H) T =
    R.sepcon (R.sepcon X F)
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon K V) H) P) T) B) := by
  simp only [memory_sep_assoc Arch Endian R]
  rw [memory_sep_swap Arch Endian R B X,
    memory_sep_swap Arch Endian R P X, memory_sep_swap Arch Endian R V X,
    memory_sep_swap Arch Endian R K X, memory_sep_swap Arch Endian R F X,
    memory_sep_swap Arch Endian R B H, memory_sep_swap Arch Endian R P H,
    memory_sep_comm Arch Endian R B T]

private theorem memory_attach_slot_right (F K V P B X H T : R.expr) :
    R.sepcon (R.sepcon
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon F K) V) P) B) X) H) T =
    R.sepcon (R.sepcon X F)
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon K V) P) H) B) T) := by
  simp only [memory_sep_assoc Arch Endian R]
  rw [memory_sep_swap Arch Endian R B X,
    memory_sep_swap Arch Endian R P X, memory_sep_swap Arch Endian R V X,
    memory_sep_swap Arch Endian R K X, memory_sep_swap Arch Endian R F X,
    memory_sep_swap Arch Endian R B H]

theorem store_ptb_store_tree (root p2 p : addr) (pt : partial_tree KV) (tr : tree KV) :
    R.derivable1
      (R.sepcon (R.sepcon (SPB p2 root pt)
        (DerivedPredSig.store_ptr Arch Endian R p2 p)) (ST p tr))
      (R.exp addr fun p_root => R.sepcon
        (DerivedPredSig.store_ptr Arch Endian R root p_root)
        (ST p_root (combine_tree KV pt tr))) := by
  induction pt generalizing p2 p tr with
  | nil =>
    intro state hs
    rcases hs with ⟨pathPtr, treeState, hj, ⟨pathState, ptrState, hj', ⟨heq, he⟩, hptr⟩, ht⟩
    subst p2
    have hptr' := R.derivable1_sepcon_emp_l _ pathPtr
      (R.derivable1_sepcon_comm _ _ pathPtr ⟨pathState, ptrState, hj', he, hptr⟩)
    exact ⟨p, pathPtr, treeState, hj, hptr', ht⟩
  | cons h rest ih =>
    cases h with
    | LH k v broTree =>
      intro state hs
      rcases hs with ⟨pathPtr, treeState, hj, ⟨pathState, ptrState, hj',
        ⟨fa, p2_fa, bro, hf, hk, haddr, hpath⟩, hptr⟩, ht⟩
      have hlink : S.store_left fa p ptrState := by
        rw [S.store_left_eq fa p, haddr]
        exact hptr
      have hinput : (R.sepcon (R.sepcon
          (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
            (DerivedPredSig.store_ptr Arch Endian R p2_fa fa) (S.store_key fa k))
            (S.store_value fa v)) (S.store_right fa bro)) (ST bro broTree))
            (SPB p2_fa root rest)) (S.store_left fa p)) (ST p tr)) state :=
        ⟨pathPtr, treeState, hj, ⟨pathState, ptrState, hj', hpath, hlink⟩, ht⟩
      rw [memory_attach_slot_left Arch Endian R] at hinput
      rcases hinput with ⟨pathRoot, node, hpn, hpRoot, hn⟩
      exact ih p2_fa fa (.make_tree tr k v broTree) state
        ⟨pathRoot, node, hpn, hpRoot,
          store_tree_make_tree Arch Endian R KV S fa k v p bro tr broTree hf hk node hn⟩
    | RH k v broTree =>
      intro state hs
      rcases hs with ⟨pathPtr, treeState, hj, ⟨pathState, ptrState, hj',
        ⟨fa, p2_fa, bro, hf, hk, haddr, hpath⟩, hptr⟩, ht⟩
      have hlink : S.store_right fa p ptrState := by
        rw [S.store_right_eq fa p, haddr]
        exact hptr
      have hinput : (R.sepcon (R.sepcon
          (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
            (DerivedPredSig.store_ptr Arch Endian R p2_fa fa) (S.store_key fa k))
            (S.store_value fa v)) (S.store_left fa bro)) (ST bro broTree))
            (SPB p2_fa root rest)) (S.store_right fa p)) (ST p tr)) state :=
        ⟨pathPtr, treeState, hj, ⟨pathState, ptrState, hj', hpath, hlink⟩, ht⟩
      rw [memory_attach_slot_right Arch Endian R] at hinput
      rcases hinput with ⟨pathRoot, node, hpn, hpRoot, hn⟩
      exact ih p2_fa fa (.make_tree broTree k v tr) state
        ⟨pathRoot, node, hpn, hpRoot,
          store_tree_make_tree Arch Endian R KV S fa k v bro p broTree tr hf hk node hn⟩

end SimpleC.SL.PredModule.BstPredWithStoreSig
