import AUXLib.BinaryTree.Key
import Lean

open Lean Meta Elab Command Term AUXLib AUXLib.BinaryTree KEY_NOTAIION_SIG
universe u v

private partial def keyBinders (actual expected : Expr) : MetaM Unit := do
  match actual.consumeMData, expected.consumeMData with
  | .forallE n a b bi, .forallE _ c d di =>
      unless bi == di do throwError "binder kind mismatch at {n}"
      keyBinders a c
      withLocalDecl n bi a fun x => keyBinders (b.instantiate1 x) (d.instantiate1 x)
  | .app f a, .app g b => keyBinders f g; keyBinders a b
  | _, _ => pure ()

elab "check_key_type " decl:ident " : " expected:term : command => do
  liftTermElabM do
    let actual ← inferType (← elabTerm (← `(@$decl)) none)
    let expected ← elabType expected
    unless ← isDefEq actual expected do throwError "type mismatch at {decl}"
    keyBinders (← instantiateMVars actual) (← instantiateMVars expected)
  elabCommand (← `(example : $expected := @$decl))

check_key_type KEY_SIG.of_node : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N), N.t → K.t
check_key_type KEY_SIG.eq : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N), K.t → K.t → Prop
check_key_type KEY_SIG.lt_total : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (x y : K.t), K.lt x y ∨ K.eq x y ∨ K.lt y x
check_key_type KEY_SIG.eq_dec : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (x y : K.t), Decidable (K.eq x y)
check_key_type KEY_SIG.le_lteq : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (x y : K.t), K.le x y ↔ K.lt x y ∨ K.eq x y
check_key_type KEY_SIG.compare_spec : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (x y : K.t),
  CoqOrders.CompareSpec (K.eq x y) (K.lt x y) (K.lt y x) (K.compare x y)

check_key_type Sets_singleton_setoid : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N), K.t → K.t → Prop
check_key_type key_keys_lt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N), K.t → (K.t → Prop) → Prop
check_key_type keys_key_lt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N), (K.t → Prop) → K.t → Prop
check_key_type keys_keys_lt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N), (K.t → Prop) → (K.t → Prop) → Prop
check_key_type keys_union : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N), List (K.t → Prop) → K.t → Prop
check_key_type keys_list_lt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N), List (K.t → Prop) → Prop
check_key_type Sets_singleton_setoid_congr : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N),
  Proper (K.eq ==> SetEquiv K) (Sets_singleton_setoid K)
check_key_type keys_keys_lt_congr : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N),
  Proper (SetEquiv K ==> SetEquiv K ==> Iff) (keys_keys_lt K)
check_key_type key_keys_lt_congr : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N),
  Proper (K.eq ==> SetEquiv K ==> Iff) (key_keys_lt K)
check_key_type keys_key_lt_congr : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N),
  Proper (SetEquiv K ==> K.eq ==> Iff) (keys_key_lt K)
check_key_type empty_set_keys_keys_lt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s : K.t → Prop), keys_keys_lt K (Empty K) s
check_key_type keys_keys_lt_empty_set : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s : K.t → Prop), keys_keys_lt K s (Empty K)
check_key_type keys_keys_lt_union : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s t r : K.t → Prop),
  keys_keys_lt K s (Union K t r) ↔ keys_keys_lt K s t ∧ keys_keys_lt K s r
check_key_type union_keys_keys_lt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s t r : K.t → Prop),
  keys_keys_lt K (Union K s t) r ↔ keys_keys_lt K s r ∧ keys_keys_lt K t r
check_key_type keys_keys_lt_intersect : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s t r : K.t → Prop),
  (keys_keys_lt K s t ∨ keys_keys_lt K s r) → keys_keys_lt K s (Intersect K t r)
check_key_type intersect_keys_keys_lt_l : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s t r : K.t → Prop),
  keys_keys_lt K s r → keys_keys_lt K (Intersect K s t) r
check_key_type intersect_keys_keys_lt_r : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s t r : K.t → Prop),
  keys_keys_lt K t r → keys_keys_lt K (Intersect K s t) r
check_key_type keys_union_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (ss : List (K.t → Prop)) (k : K.t),
  keys_union K ss k ↔ ∃ s, AUXLib.In s ss ∧ s k
check_key_type key_key_lt_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (x y : K.t),
  K.lt x y ↔ keys_keys_lt K (Sets_singleton_setoid K x) (Sets_singleton_setoid K y)
check_key_type keys_key_lt_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s : K.t → Prop) (k : K.t),
  keys_key_lt K s k ↔ keys_keys_lt K s (Sets_singleton_setoid K k)
check_key_type key_keys_lt_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (k : K.t) (s : K.t → Prop),
  key_keys_lt K k s ↔ keys_keys_lt K (Sets_singleton_setoid K k) s
check_key_type keys_key_keys_lt_trans : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s : K.t → Prop) (k : K.t) (t : K.t → Prop),
  keys_key_lt K s k → key_keys_lt K k t → keys_keys_lt K s t
check_key_type key_key_keys_lt_trans : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (x y : K.t) (s : K.t → Prop),
  K.lt x y → key_keys_lt K y s → key_keys_lt K x s
check_key_type keys_union_app : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (ss tt : List (K.t → Prop)),
  SetEquiv K (keys_union K (ss ++ tt)) (Union K (keys_union K ss) (keys_union K tt))
check_key_type keys_list_lt_app_iff : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (ss tt : List (K.t → Prop)),
  keys_list_lt K (ss ++ tt) ↔ keys_list_lt K ss ∧ keys_list_lt K tt ∧ keys_keys_lt K (keys_union K ss) (keys_union K tt)
check_key_type keys_sublist_lt : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (ss tt rr : List (K.t → Prop)),
  keys_list_lt K (ss ++ (tt ++ rr)) → keys_list_lt K tt
check_key_type keys_list_lt_replace_sublist : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (ss tt tt' rr : List (K.t → Prop)),
  (keys_list_lt K tt → keys_list_lt K tt' ∧ SetEquiv K (keys_union K tt) (keys_union K tt')) →
  keys_list_lt K (ss ++ (tt ++ rr)) → keys_list_lt K (ss ++ (tt' ++ rr))
check_key_type keys_list_lt_replace_1 : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (ss : List (K.t → Prop)) (t t' : K.t → Prop)
  (rr : List (K.t → Prop)), SetEquiv K t t' → keys_list_lt K (ss ++ (t :: rr)) → keys_list_lt K (ss ++ (t' :: rr))
check_key_type keys_list_lt_len_2 : ∀ {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (s t : K.t → Prop),
  keys_list_lt K [s,t] ↔ keys_keys_lt K s t

section IncludedCalls
variable {N : NODE_SIG.{u}} (K : KEY_SIG.{u,v} N) (x y : K.t)
example : K.compare x y = .eq ↔ K.eq x y := K.compare_eq_iff x y
example (h : K.compare x y = .eq) : K.eq x y := K.compare_eq h
example : K.compare x y = .lt ↔ K.lt x y := K.compare_lt_iff x y
example : K.compare x y = .gt ↔ K.lt y x := K.compare_gt_iff x y
example : K.compare x y ≠ .lt ↔ ¬K.lt x y := K.compare_nlt_iff x y
example : K.compare x y ≠ .gt ↔ ¬K.lt y x := K.compare_ngt_iff x y
example : K.compare x x = .eq := K.compare_refl x
example : K.compare y x = CoqOrders.CompOpp (K.compare x y) := K.compare_antisym x y
example : K.le x y ↔ ¬K.lt y x := K.le_not_gt_iff x y
example : K.lt x y ↔ ¬K.le y x := K.lt_not_ge_iff x y
example : K.le x y ∨ K.lt y x := K.le_or_gt x y
example : K.lt x y ∨ K.le y x := K.lt_or_ge x y
example : K.eq x y ↔ K.le x y ∧ K.le y x := K.eq_is_le_ge x y
example : K.compare x y ≠ .gt ↔ K.le x y := K.compare_le_iff x y
example : K.compare x y ≠ .lt ↔ K.le y x := K.compare_ge_iff x y
example : AUXLib.Equivalence K.eq := inferInstance
example : CoqOrders.StrictOrder K.lt := inferInstance
example : Proper (K.eq ==> K.eq ==> Iff) K.lt := inferInstance
example : Proper (K.eq ==> K.eq ==> Iff) K.le := inferInstance
example : Proper (K.eq ==> K.eq ==> Eq) K.compare := inferInstance
example : CoqOrders.PreOrder K.le := inferInstance
example : CoqOrders.PartialOrder K.eq K.le := inferInstance
example : CoqOrders.Antisymmetric K.t K.eq K.le := inferInstance
example : sumor (Sumbool (K.lt x y) (K.lt y x)) (K.eq x y) := K.dec x y
example : Decidable (K.lt x y) := K.lt_dec x y
example : Decidable (K.le x y) := K.le_dec x y
example : Decidable (K.lt y x) := K.gt_dec x y
example : Decidable (K.le y x) := K.ge_dec x y
example : Sumbool (K.lt x y) (K.le y x) := K.lt_ge_dec x y
example : Sumbool (K.lt x y) (K.le y x) := K.lt_le_dec x y
example : Sumbool (K.le x y) (K.lt y x) := K.le_gt_dec x y
example : Sumbool (K.lt y x) (K.le x y) := K.gt_le_dec x y
example : Sumbool (K.le y x) (K.lt x y) := K.ge_lt_dec x y
end IncludedCalls
