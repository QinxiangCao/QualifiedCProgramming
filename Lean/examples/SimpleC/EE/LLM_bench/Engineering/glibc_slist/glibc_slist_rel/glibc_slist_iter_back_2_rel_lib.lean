import SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_rel_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_lib
open MonadLib MonadLib.MonadErr
abbrev range := glibc_slist_iter_rel_lib.range
abbrev list_sum := glibc_slist_iter_rel_lib.list_sum
abbrev MretTy := List Int × Int
def maketuple {A B : Type} (a : A) (b : B) : A × B := (a,b)
def glibc_slist_clean_iter_back_2_prev_case (p : Int) (lpre : List Int) (node x : Int) : Prop := p = 0 → lpre = [] ∧ node = x
def glibc_slist_clean_iter_back_2_M_loop2_M1 (a : MretTy) : MONAD MretTy :=
  match a.1 with
  | [] => MonadErr.ret a
  | v::_ => MonadErr.bind (MonadLib.assert (-2147483648 ≤ a.2+v ∧ a.2+v ≤ 2147483647)) (fun _ => MonadErr.ret a)
def glibc_slist_clean_iter_back_2_M_loop2_M2 (a : MretTy) : MONAD MretTy := MonadErr.ret (a.1.tail,a.2)
def glibc_slist_clean_iter_back_2_loop2_guardP (a : MretTy) : Prop :=
  match a.1 with
  | _::_::_ => True
  | _ => False
def glibc_slist_clean_iter_back_2_M_loop2_body (a : MretTy) : MONAD (CntOrBrk MretTy MretTy) :=
  choice (MonadErr.bind (testPure (¬glibc_slist_clean_iter_back_2_loop2_guardP a)) (fun _ =>
    MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop2_M1 a) (fun r => «break» r)))
    (MonadErr.bind (testPure (glibc_slist_clean_iter_back_2_loop2_guardP a)) (fun _ =>
      MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop2_M2 a) (fun r => «continue» r)))
noncomputable def glibc_slist_clean_iter_back_2_M_loop2_aux := repeat_break glibc_slist_clean_iter_back_2_M_loop2_body
noncomputable def glibc_slist_clean_iter_back_2_M_loop2 (l : List Int) (s : Int) := glibc_slist_clean_iter_back_2_M_loop2_aux (l,s)
def front_and_last : List Int → List Int × Int
  | [] => ([],0)
  | [v] => ([],v)
  | v::w::xs => let r := front_and_last (w::xs); (v::r.1,r.2)
def glibc_slist_clean_iter_back_2_M_loop1_M1 (a : MretTy) : MONAD MretTy := MonadErr.ret a
def glibc_slist_clean_iter_back_2_M_loop1_to_inner_2 (a : MretTy) : MONAD MretTy := MonadErr.ret a
def glibc_slist_clean_iter_back_2_M_loop1_after_inner_2 (a r : MretTy) : MONAD MretTy :=
  let fl := front_and_last a.1
  let v := match r.1 with | [] => fl.2 | v::_ => v
  MonadErr.bind (MonadLib.assert (-2147483648 ≤ a.2+v ∧ a.2+v ≤ 2147483647)) (fun _ => MonadErr.ret (fl.1,a.2+v))
noncomputable def glibc_slist_clean_iter_back_2_M_loop1_M2 (a : MretTy) : MONAD MretTy :=
  MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1_to_inner_2 a) (fun s =>
    MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop2_aux s) (glibc_slist_clean_iter_back_2_M_loop1_after_inner_2 a))
def glibc_slist_clean_iter_back_2_loop1_guardP (a : MretTy) : Prop := a.1 ≠ []
noncomputable def glibc_slist_clean_iter_back_2_M_loop1_body (a : MretTy) : MONAD (CntOrBrk MretTy MretTy) :=
  choice (MonadErr.bind (testPure (¬glibc_slist_clean_iter_back_2_loop1_guardP a)) (fun _ =>
    MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1_M1 a) (fun r => «break» r)))
    (MonadErr.bind (testPure (glibc_slist_clean_iter_back_2_loop1_guardP a)) (fun _ =>
      MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1_M2 a) (fun r => «continue» r)))
noncomputable def glibc_slist_clean_iter_back_2_M_loop1_aux := repeat_break glibc_slist_clean_iter_back_2_M_loop1_body
noncomputable def glibc_slist_clean_iter_back_2_M_loop1 (l : List Int) (s : Int) := glibc_slist_clean_iter_back_2_M_loop1_aux (l,s)
def glibc_slist_clean_iter_back_2_M_loop1_before (l : List Int) : MONAD MretTy := MonadErr.ret (l,0)
def glibc_slist_clean_iter_back_2_M_loop1_end (orig : List Int) (r : MretTy) : MONAD MretTy := MonadErr.ret (orig,r.2)
noncomputable def glibc_slist_clean_iter_back_2_M_loop2_cont (orig l : List Int) (s : Int) (r : MretTy) : MONAD MretTy :=
  MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1_after_inner_2 (l,s) r) (fun a =>
    MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1_aux a) (glibc_slist_clean_iter_back_2_M_loop1_end orig))
noncomputable def glibc_slist_clean_iter_back_2_M (l : List Int) : MONAD MretTy :=
  MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1_before l) (fun a =>
    MonadErr.bind (glibc_slist_clean_iter_back_2_M_loop1_aux a) (glibc_slist_clean_iter_back_2_M_loop1_end l))

theorem front_and_last_app_singleton (pref : List Int) (last : Int) : front_and_last (pref++[last]) = (pref,last) := by
  induction pref with
  | nil => rfl
  | cons v pref ih =>
    cases pref with
    | nil => rfl
    | cons w rest => simp only [List.cons_append,front_and_last] at ih ⊢; rw [ih]

theorem nonempty_last_decomp (l : List Int) (hn : l ≠ []) : ∃ pref last, l = pref++[last] := by
  induction l with
  | nil => exact False.elim (hn rfl)
  | cons v xs ih =>
    cases xs with
    | nil => exact ⟨[],v,rfl⟩
    | cons w rest =>
      rcases ih (List.cons_ne_nil _ _) with ⟨pref,last,he⟩
      exact ⟨v::pref,last,congrArg (List.cons v) he⟩

theorem glibc_slist_clean_iter_back_2_M_loop2_aux_last_Hoare (pref : List Int) (last s : Int)
    (hs : -10000 ≤ s ∧ s ≤ 10000) (hl : -100 ≤ last ∧ last ≤ 100) :
    Hoare ATrue (glibc_slist_clean_iter_back_2_M_loop2_aux (pref++[last],s)) (fun r _ => r = ([last],s)) := by
  let inv : MretTy → Unit → Prop := fun a _ => a.2=s ∧ ∃ pre, a.1=pre++[last]
  have hb : ∀ a, Hoare (inv a) (glibc_slist_clean_iter_back_2_M_loop2_body a)
      (fun r u => match r with | .by_continue a => inv a u | .by_break r => r=([last],s)) := by
    rintro ⟨cur,s0⟩
    apply Hoare_unit_pre
    rintro ⟨hs0,pre,hcur⟩
    dsimp only at hs0 hcur
    subst s0 cur
    have hbound : -2147483648 ≤ s+last ∧ s+last ≤ 2147483647 := by omega
    cases pre with
    | nil =>
      simp only [Hoare,glibc_slist_clean_iter_back_2_M_loop2_body,glibc_slist_clean_iter_back_2_loop2_guardP,
        glibc_slist_clean_iter_back_2_M_loop2_M1,glibc_slist_clean_iter_back_2_M_loop2_M2,List.nil_append,
        choice,testPure,MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,MonadLib.assert,«break»,«continue»,inv]
      aesop
    | cons v pre =>
      have hn : pre++[last] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      cases he : pre++[last] with
      | nil => exact False.elim (hn he)
      | cons w rest =>
        have hi : ∃ pre, w::rest = pre++[last] := ⟨pre,he.symm⟩
        simp only [Hoare,glibc_slist_clean_iter_back_2_M_loop2_body,glibc_slist_clean_iter_back_2_loop2_guardP,
          glibc_slist_clean_iter_back_2_M_loop2_M1,glibc_slist_clean_iter_back_2_M_loop2_M2,List.cons_append,he,List.tail_cons,
          choice,testPure,MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,MonadLib.assert,«break»,«continue»,inv]
        aesop
  have ht := Hoare_repeat_break glibc_slist_clean_iter_back_2_M_loop2_body inv (fun r _ => r=([last],s)) (by
    intro a
    constructor
    · intro r s1 s2 hi hr
      have hp := (hb a).1 r s1 s2 hi hr
      cases r <;> exact hp
    · exact (hb a).2) (pref++[last],s)
  exact ⟨fun r s1 s2 _ hr => ht.1 r s1 s2 ⟨rfl,pref,rfl⟩ hr, fun s0 _ he => ht.2 s0 ⟨rfl,pref,rfl⟩ he⟩
theorem sum_suffix_bound (pref done target : List Int) (he : pref++done=target) (hr : range target) :
    -10000 ≤ list_sum done ∧ list_sum done ≤ 10000 := by
  subst target
  rcases hr with ⟨hl,ha⟩
  have hd := glibc_slist_iter_rel_lib.list_sum_range_bound done (fun x hx => ha x (List.mem_append_right pref hx))
  change -100 * (done.length : Int) ≤ list_sum done ∧ list_sum done ≤ 100 * (done.length : Int) at hd
  simp only [List.length_append,Int.natCast_add] at hl
  omega
private def outer_inv (target : List Int) (a : MretTy) : Prop :=
  ∃ done, a.1++done=target ∧ a.2=list_sum done ∧ range target

theorem glibc_slist_clean_iter_back_2_M_loop1_M2_Hoare (rest : List Int) (s : Int) (target done : List Int)
    (hn : rest ≠ []) (he : rest++done=target) (hs : s=list_sum done) (hr : range target) :
    Hoare ATrue (glibc_slist_clean_iter_back_2_M_loop1_M2 (rest,s)) (fun a _ => outer_inv target a) := by
  rcases nonempty_last_decomp rest hn with ⟨front,last,hrest⟩
  subst rest
  have hsum : -10000 ≤ s ∧ s ≤ 10000 := hs ▸ sum_suffix_bound (front++[last]) done target he hr
  have hlast : -100 ≤ last ∧ last ≤ 100 := by
    apply hr.2 last
    rw [← he]
    exact List.mem_append_left done (List.mem_append_right front (List.mem_cons_self ..))
  have hb : -2147483648 ≤ s+last ∧ s+last ≤ 2147483647 := by omega
  have hi : outer_inv target (front,s+last) := by
    refine ⟨last::done,?_,?_,hr⟩
    · simpa only [List.append_assoc,List.singleton_append] using he
    · simp only [list_sum,glibc_slist_iter_rel_lib.list_sum,List.sum_cons] at hs ⊢
      omega
  have hinner := glibc_slist_clean_iter_back_2_M_loop2_aux_last_Hoare front last s hsum hlast
  have hafter : Hoare ATrue (glibc_slist_clean_iter_back_2_M_loop1_after_inner_2 (front++[last],s) ([last],s))
      (fun a _ => outer_inv target a) := by
    simp only [Hoare,glibc_slist_clean_iter_back_2_M_loop1_after_inner_2,front_and_last_app_singleton,
      MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadLib.assert,MonadErr.ret]
    aesop
  constructor
  · rintro r s1 s2 _ ⟨a,sa,⟨rfl,_⟩,node,sn,hnode,ha⟩
    have hnodeval := hinner.1 node sa sn trivial hnode
    subst node
    exact hafter.1 r sn s2 trivial ha
  · rintro s0 _ (hf | ⟨a,sa,⟨rfl,_⟩,he⟩)
    · exact hf
    · rcases he with he | ⟨node,sn,hnode,he⟩
      · exact hinner.2 sa trivial he
      · have hnodeval := hinner.1 node sa sn trivial hnode
        subst node
        exact hafter.2 sn trivial he

theorem glibc_slist_clean_iter_back_2_M_loop1_aux_Hoare (rest : List Int) (s : Int) (target : List Int) :
    Hoare (fun _ : Unit => outer_inv target (rest,s)) (glibc_slist_clean_iter_back_2_M_loop1_aux (rest,s))
      (fun r _ => r = ([],list_sum target)) := by
  refine Hoare_repeat_break glibc_slist_clean_iter_back_2_M_loop1_body (fun a _ => outer_inv target a)
    (fun r _ => r = ([],list_sum target)) ?_ (rest,s)
  rintro ⟨remaining,acc⟩
  apply Hoare_unit_pre
  rintro ⟨done,he,hs,hr⟩
  dsimp only at he hs
  cases remaining with
  | nil =>
    have hout : ([],acc) = (([] : List Int),list_sum target) := by
      simp only [List.nil_append] at he
      subst target
      exact congrArg (fun n => (([] : List Int),n)) hs
    simp only [Hoare,glibc_slist_clean_iter_back_2_M_loop1_body,glibc_slist_clean_iter_back_2_loop1_guardP,
      glibc_slist_clean_iter_back_2_M_loop1_M1,choice,testPure,
      MonadErr.bind,MonadErr.nrm_nrm,MonadErr.nrm_err,MonadErr.ret,«break»,«continue»]
    aesop
  | cons v remaining =>
    have ht := glibc_slist_clean_iter_back_2_M_loop1_M2_Hoare (v::remaining) acc target done (List.cons_ne_nil _ _) he hs hr
    constructor
    · rintro r s1 s2 _ (hstop | hstep)
      · rcases hstop with ⟨_,_,⟨_,hn⟩,_⟩
        exact False.elim (hn (List.cons_ne_nil _ _))
      · rcases hstep with ⟨_,_,⟨rfl,_⟩,a,sa,ha,⟨rfl,_⟩⟩
        exact ht.1 a s1 sa trivial ha
    · rintro s0 _ (he | he)
      · rcases he with he | ⟨_,_,_,he | ⟨_,_,_,he⟩⟩ <;> exact he
      · rcases he with he | ⟨_,_,⟨rfl,_⟩,he⟩
        · exact he
        · rcases he with he | ⟨_,_,_,hf⟩
          · exact ht.2 s0 trivial he
          · exact hf

theorem glibc_slist_clean_iter_back_2_M_Hoare (l : List Int) :
    Hoare (fun _ : Unit => range l) (glibc_slist_clean_iter_back_2_M l) (fun r _ => r=(l,list_sum l)) := by
  have ht := glibc_slist_clean_iter_back_2_M_loop1_aux_Hoare l 0 l
  have hi (hr : range l) : outer_inv l (l,0) := ⟨[],List.append_nil _,rfl,hr⟩
  constructor
  · rintro r s1 s2 hr ⟨a,sa,⟨rfl,_⟩,re,sr,hre,⟨rfl,_⟩⟩
    have he := ht.1 re sa sr (hi hr) hre
    subst re
    rfl
  · rintro s0 hr (hf | ⟨a,sa,⟨rfl,_⟩,he⟩)
    · exact hf
    · rcases he with he | ⟨_,_,_,hf⟩
      · exact ht.2 sa (hi hr) he
      · exact hf

end SimpleC.EE.LLM_bench.Engineering.glibc_slist.glibc_slist_rel.glibc_slist_iter_back_2_rel_lib
