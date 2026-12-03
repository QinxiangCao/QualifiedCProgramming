import SimpleC.SL.LeanPrinterPrelude
import MonadLib.MonadErr.monadesafe_lib
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib
open MonadLib MonadLib.MonadErr
open scoped MonadNotation

def maketuple {A B : Type} (a : A) (b : B) : A × B := (a,b)
abbrev MretTy := List Int × Int
inductive early_result (S Ret : Type) where
  | Continue : S → early_result S Ret
  | ReturnNow : Ret → early_result S Ret

def list_tail_M_loop_M1 (a : List Int × List Int) : MONAD MretTy :=
  match a.2 with
  | [] => MonadErr.bind (any Int) (fun v => MonadErr.ret (a.1,v))
  | v :: _ => MonadErr.ret (a.1,v)
def list_tail_M_loop_M2 (a : List Int × List Int) : MONAD (List Int × List Int) :=
  match a.2 with
  | [] => MonadErr.ret (a.1,[])
  | v :: xs => MonadErr.ret (a.1 ++ [v],xs)
def list_tail_guardP (a : List Int × List Int) : Prop := a.2.tail ≠ []
def list_tail_M_loop_end (r : MretTy) : MONAD MretTy := MonadErr.ret r
def list_tail_M_loop_body (a : List Int × List Int) :
    MONAD (CntOrBrk (List Int × List Int) MretTy) :=
  choice (MonadErr.bind (testPure (¬list_tail_guardP a)) (fun _ =>
    MonadErr.bind (list_tail_M_loop_M1 a) (fun r => «break» r)))
    (MonadErr.bind (testPure (list_tail_guardP a)) (fun _ =>
      MonadErr.bind (list_tail_M_loop_M2 a) (fun r => «continue» r)))
noncomputable def list_tail_M_loop_aux := repeat_break list_tail_M_loop_body
noncomputable def list_tail_M_loop (l1 l2 : List Int) : MONAD MretTy := list_tail_M_loop_aux (l1,l2)
def list_tail_M_loop_before (l : List Int) : MONAD (early_result (List Int × List Int) MretTy) :=
  MonadErr.bind (testPure (l ≠ [])) (fun _ => MonadErr.ret (.Continue ([],l)))
noncomputable def list_tail_M (l : List Int) : MONAD MretTy :=
  MonadErr.bind (list_tail_M_loop_before l) (fun e => match e with
    | .Continue s => MonadErr.bind (list_tail_M_loop_aux s) list_tail_M_loop_end
    | .ReturnNow r => MonadErr.ret r)

theorem list_tail_M_loop_aux_Hoare (pref rest target : List Int) :
    Hoare (fun _ : Unit => pref ++ rest = target ∧ rest ≠ [])
      (list_tail_M_loop_aux (pref,rest))
      (fun r _ => target = r.1 ++ [r.2]) := by
  refine Hoare_repeat_break list_tail_M_loop_body
    (fun a _ => a.1 ++ a.2 = target ∧ a.2 ≠ [])
    (fun r _ => target = r.1 ++ [r.2]) ?_ (pref,rest)
  intro a
  rcases a with ⟨pre,remaining⟩
  cases remaining with
  | nil =>
    constructor
    · intro _ _ _ hp; exact False.elim (hp.2 rfl)
    · intro _ hp; exact False.elim (hp.2 rfl)
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [Hoare,list_tail_M_loop_body,list_tail_guardP,list_tail_M_loop_M1,
        list_tail_M_loop_M2,List.tail_cons,choice,testPure,MonadErr.bind,
        MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»]
      aesop
    | cons y ys =>
      simp only [Hoare,list_tail_M_loop_body,list_tail_guardP,list_tail_M_loop_M1,
        list_tail_M_loop_M2,List.tail_cons,choice,testPure,MonadErr.bind,
        MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»]
      constructor
      · rintro r s1 s2 hp (hn | hn)
        · rcases hn with ⟨_,_,⟨_,hfalse⟩,_⟩
          exact False.elim (hfalse (by simp only [ne_eq,List.cons_ne_nil,not_false_eq_true]))
        · rcases hn with ⟨_,_,_,_,_,⟨rfl,_⟩,rfl,_⟩
          exact ⟨by simpa only [List.append_assoc,List.singleton_append] using hp.1, List.cons_ne_nil _ _⟩
      · aesop

theorem list_tail_M_Hoare (l : List Int) (hne : l ≠ []) :
    Hoare (fun _ : Unit => True) (list_tail_M l) (fun r _ => l = r.1 ++ [r.2]) := by
  have hl := list_tail_M_loop_aux_Hoare [] l l
  have hp : Hoare (fun _ : Unit => True) (list_tail_M_loop_aux ([],l))
      (fun r _ => l = r.1 ++ [r.2]) := by
    exact ⟨fun r s1 s2 _ hn => hl.1 r s1 s2 ⟨rfl,hne⟩ hn,
      fun s _ he => hl.2 s ⟨rfl,hne⟩ he⟩
  constructor
  · intro r s1 s2 _ hn
    rcases hn with ⟨e,s0,⟨_,_,_,⟨rfl,_⟩⟩,hn⟩
    rcases hn with ⟨r0,sm,hr,⟨rfl,_⟩⟩
    exact hp.1 r s0 sm trivial hr
  · intro s _ he
    rcases he with (hf | ⟨_,_,_,hf⟩) | ⟨e,s0,⟨_,_,_,⟨rfl,_⟩⟩,he⟩
    · exact hf
    · exact hf
    · rcases he with he | ⟨_,_,_,hf⟩
      · exact hp.2 s0 trivial he
      · exact hf

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.list_tail_rel_lib
