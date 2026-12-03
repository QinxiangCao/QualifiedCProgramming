import Std

namespace SimpleC.ASRT.PolyExpr_eq_rect

abbrev var_name := String
inductive type where
  | TUnit
  | TConst (name : String)
  | TVar (name : String)
  | TArrow (arg result : type)
  | TCtor (name : String) (args : List type)
  deriving Repr
export type (TUnit TConst TVar TArrow TCtor)

mutual
private def typeDec : (a b : type) → Decidable (a = b)
  | TUnit, b => by cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
  | TConst i, b | TVar i, b => by
    cases b <;> try (apply isFalse; intro h; solve | cases h)
    rename_i j
    exact decidable_of_iff (i = j) (by simp)
  | TArrow a b, t => by
    cases t <;> try (apply isFalse; intro h; solve | cases h)
    case TArrow c d =>
      letI := typeDec a c
      letI := typeDec b d
      exact decidable_of_iff (a = c ∧ b = d) (by simp)
  | TCtor i xs, t => by
    cases t <;> try (apply isFalse; intro h; solve | cases h)
    case TCtor j ys =>
      letI := typesDec xs ys
      exact decidable_of_iff (i = j ∧ xs = ys) (by simp)
private def typesDec : (a b : List type) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
  | x :: xs, y :: ys =>
    letI := typeDec x y
    letI := typesDec xs ys
    decidable_of_iff (x = y ∧ xs = ys) (by simp)
end
instance : DecidableEq type := typeDec

universe u

structure type_asgn where
  Build_type_asgn ::
  tcr : String → List (Type u) → Type u
  tc : String → Type u
  tv : String → Type u

export type_asgn (Build_type_asgn)
abbrev get_tcr_of_type_asgn := @type_asgn.tcr
abbrev get_tc_of_type_asgn := @type_asgn.tc
abbrev get_tv_of_type_asgn := @type_asgn.tv

mutual
def teval (J : type_asgn.{u}) : type → Type u
  | TUnit => PUnit.{u+1}
  | TConst i => J.tc i
  | TVar i => J.tv i
  | TArrow a b => teval J a → teval J b
  | TCtor i ts => J.tcr i (teval_list J ts)

def teval_list (J : type_asgn.{u}) : List type → List (Type u)
  | [] => []
  | t :: ts => teval J t :: teval_list J ts
end

private theorem teval_list_map (J : type_asgn.{u}) (ts : List type) :
    teval_list J ts = ts.map (teval J) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [teval_list, ih]

def lookup {A : Type u} (fallback : String → A) (xs : List (String × A)) (i : String) : A :=
  match xs with
  | [] => fallback i
  | (k,v) :: tl => if k = i then v else lookup fallback tl i

mutual
def type_subst (xs : List (String × type)) : type → type
  | TUnit => TUnit
  | TConst i => TConst i
  | TVar i => lookup TVar xs i
  | TArrow a b => TArrow (type_subst xs a) (type_subst xs b)
  | TCtor i ts => TCtor i (type_subst_list xs ts)

def type_subst_list (xs : List (String × type)) : List type → List type
  | [] => []
  | t :: ts => type_subst xs t :: type_subst_list xs ts
end

private theorem type_subst_list_map (xs : List (String × type)) (ts : List type) :
    type_subst_list xs ts = ts.map (type_subst xs) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [type_subst_list, ih]

def update_tJ2 (J : type_asgn.{u}) (names : List String) (args : List (Type u)) : type_asgn.{u} :=
  { J with tv := lookup J.tv (names.zip args) }

private theorem teval_lookup (J : type_asgn.{u}) (xs : List (String × type)) (i : String) :
    lookup J.tv ((xs.map Prod.fst).zip (xs.map fun x => teval J x.2)) i = teval J (lookup TVar xs i) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k,v⟩
    simp only [List.map_cons, List.zip_cons_cons, lookup]
    split <;> simp_all

theorem type_subst_sound (J : type_asgn.{u}) (xs : List (String × type)) (t : type) :
    teval (update_tJ2 J (xs.map Prod.fst) (xs.map fun x => teval J x.2)) t =
      teval J (type_subst xs t) := by
  induction t using type.rec (motive_2 := fun ts =>
    ts.map (teval (update_tJ2 J (xs.map Prod.fst) (xs.map fun x => teval J x.2))) =
      (ts.map (type_subst xs)).map (teval J)) with
  | TUnit | TConst _ => rfl
  | TVar i => exact teval_lookup J xs i
  | TArrow a b ha hb => simp only [type_subst, teval, ha, hb]
  | TCtor i ts hs => simp only [type_subst, teval, type_subst_list_map, teval_list_map]; exact congrArg (J.tcr i) hs
  | nil => rfl
  | cons t ts ht hs => simp only [List.map_cons, ht, hs]

inductive expr : type → Type where
  | EVar (name : String) (t : type) : expr t
  | EConst (name : String) (ts : List (String × type)) (t : type) : expr (type_subst ts t)
  | EApp {a b : type} (f : expr (TArrow a b)) (x : expr a) : expr b
export expr (EVar EConst EApp)

private inductive ExprCode where
  | var (name : String) (t : type)
  | const (name : String) (ts : List (String × type)) (t : type)
  | app (a b : type) (f x : ExprCode)
  deriving DecidableEq

private def exprCode {t : type} : expr t → ExprCode
  | EVar i ty => .var i ty
  | EConst i ts ty => .const i ts ty
  | @EApp a b f x => .app a b (exprCode f) (exprCode x)

private theorem exprCode_inj {t u : type} (e : expr t) (e' : expr u)
    (h : exprCode e = exprCode e') : HEq e e' := by
  induction e generalizing u with
  | EVar i t =>
    cases e' <;> simp [exprCode] at h
    case EVar j u => obtain ⟨rfl,rfl⟩ := h; rfl
  | EConst i ts t =>
    cases e' <;> simp [exprCode] at h
    case EConst j us u => obtain ⟨rfl,rfl,rfl⟩ := h; rfl
  | EApp f x ihf ihx =>
    cases e' <;> simp [exprCode] at h
    case EApp g y =>
      obtain ⟨rfl,rfl,hf,hx⟩ := h
      cases eq_of_heq (ihf _ hf); cases eq_of_heq (ihx _ hx); rfl

instance {t : type} : DecidableEq (expr t) := fun x y =>
  decidable_of_iff (exprCode x = exprCode y)
    ⟨fun h => eq_of_heq (exprCode_inj _ _ h), congrArg exprCode⟩

abbrev var_asgn (J : type_asgn.{u}) := (p : String × type) → Option (teval J p.2)
abbrev ConstKey := (String × List String) × type
abbrev ConstValue (J : type_asgn.{u}) (p : ConstKey) :=
  (args : List (Type u)) → Option (teval (update_tJ2 J p.1.2 args) p.2)
abbrev const_asgn (J : type_asgn.{u}) := (p : ConstKey) → ConstValue J p

def make_cJ_list_item (J : type_asgn.{u}) (i : String) (params : List String) (ty : type)
    (f : (args : List (Type u)) → Option (teval (update_tJ2 J params args) ty)) :
    (p : ConstKey) × ConstValue J p := ⟨((i, params), ty), f⟩

structure asgn (J : type_asgn.{u}) where
  Build_asgn ::
  vJ : var_asgn J
  cJ : const_asgn J

abbrev get_vJ_of_asgn {J : type_asgn.{u}} (s : asgn J) := s.vJ
abbrev get_cJ_of_asgn {J : type_asgn.{u}} (s : asgn J) := s.cJ

/-- The Rocq constructor takes its type interpretation explicitly. -/
@[match_pattern] abbrev Build_asgn (J : type_asgn.{u}) := @asgn.Build_asgn J

def eeval {T : type_asgn.{u}} (J : asgn T) {t : type} : expr t → Option (teval T t)
  | EVar i ty => J.vJ (i, ty)
  | EConst i ts ty => (type_subst_sound T ts ty) ▸ J.cJ ((i, ts.map Prod.fst), ty) (ts.map fun x => teval T x.2)
  | EApp f x => do return (← eeval J f) (← eeval J x)

end SimpleC.ASRT.PolyExpr_eq_rect
