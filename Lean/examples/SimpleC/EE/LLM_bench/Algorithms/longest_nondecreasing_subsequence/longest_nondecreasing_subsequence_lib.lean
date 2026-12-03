import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.Interface
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib
open AUXLib MaxMinLib
def NondecreasingValues (l idxs:List Int) : Prop := ∀p q,0≤p ∧ p<q ∧ q<Zlength idxs→Znth (Znth p idxs 0) l 0≤Znth (Znth q idxs 0) l 0
def ValidNondecreasingSubsequence (l:List Int) (limit:Int) (idxs:List Int) : Prop :=
  0≤limit ∧ limit≤Zlength l ∧ Forall (fun idx=>0≤idx ∧ idx<limit) idxs ∧ mono_inc idxs ∧ NondecreasingValues l idxs
def ValidNondecreasingSubsequenceEndingAt (l:List Int) (i:Int) (idxs:List Int) : Prop :=
  (0≤i ∧ i<Zlength l) ∧ ValidNondecreasingSubsequence l (i+1) idxs ∧ ∃pre,idxs=pre++[i]
def LNDSLengthPrefix (l:List Int) (limit ans:Int) : Prop := max_value_of_subset (·≤·) (ValidNondecreasingSubsequence l limit) Zlength ans
def LNDSLength (l:List Int) (ans:Int) : Prop := LNDSLengthPrefix l (Zlength l) ans
def LastValueOf (l idxs:List Int) (v:Int) : Prop := 0<Zlength idxs ∧ v=Znth (Znth (Zlength idxs-1) idxs 0) l 0
def LNDTailsRepresentationFacts (tails:List Int) (len:Int) : Prop := Zlength tails=len ∧ increasing tails
def LNDTailsRealizability (l:List Int) (i:Int) (tails:List Int) (len:Int) : Prop :=
  ∀k,0≤k ∧ k<len→∃idxs,ValidNondecreasingSubsequence l i idxs ∧ Zlength idxs=k+1 ∧ LastValueOf l idxs (Znth k tails 0)
def LNDSOptimalLength (l:List Int) (i len:Int) : Prop := LNDSLengthPrefix l i len
def LNDTailsLowerBounds (l:List Int) (i:Int) (tails:List Int) (len:Int) : Prop :=
  ∀idxs k v,ValidNondecreasingSubsequence l i idxs→Zlength idxs=k+1→0≤k ∧ k<len→LastValueOf l idxs v→Znth k tails 0≤v
def LNDTailsRepresentation (tails:List Int) (_len:Int) : Prop := increasing tails
def LNDTailsMinimality (l:List Int) (i:Int) (tails:List Int) (len:Int) : Prop :=
  ∀k,0≤k ∧ k<len→min_value_of_subset (·≤·)
    (fun v=>∃idxs,ValidNondecreasingSubsequence l i idxs ∧ Zlength idxs=k+1 ∧ LastValueOf l idxs v) id (Znth k tails 0)
def UpperBoundPartitionIndexed (tails:List Int) (len x left right:Int) : Prop :=
  (∀k,0≤k ∧ k<left→Znth k tails 0≤x) ∧ (∀k,right≤k ∧ k<len→x<Znth k tails 0)
def UpperBoundPartition (tails:List Int) (len x left right:Int) : Prop :=
  Forall (fun v=>v≤x) (sublist 0 left tails) ∧ Forall (fun v=>x<v) (sublist right len tails)
structure Frontier (l:List Int) (i:Int) (tails:List Int) (len:Int) : Prop where
  shape : Zlength tails=len
  ordered : increasing tails
  real : LNDTailsRealizability l i tails len
  lower : LNDTailsLowerBounds l i tails len
  optimal : LNDSLengthPrefix l i len

theorem snoc_length (xs : List Int) (x : Int) : Zlength (xs++[x])=Zlength xs+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega

theorem snoc_old (xs : List Int) (x i : Int) (hi:0≤i ∧ i<Zlength xs) : Znth i (xs++[x]) 0=Znth i xs 0 := ListLib.app_Znth1 0 xs [x] i hi

theorem snoc_last (xs : List Int) (x : Int) : Znth (Zlength xs) (xs++[x]) 0=x := by
  rw[AUXLib.app_Znth2 0 xs [x] (Zlength xs) (by omega)]
  simp only[Int.sub_self,Znth0_cons]

theorem valid_single (l : List Int) (i : Int) (hi:0≤i ∧ i<Zlength l) : ValidNondecreasingSubsequenceEndingAt l i [i] := by
  refine ⟨hi,⟨by omega,by omega,Forall.cons ⟨hi.1,by omega⟩ Forall.nil,mono_inc_single i,?_⟩,[],rfl⟩
  intro p q hp
  have hl : Zlength ([i] : List Int) = 1 := rfl
  omega

theorem valid_extend (l xs : List Int) (k i : Int) (hx:ValidNondecreasingSubsequenceEndingAt l k xs) (hi:0≤i ∧ i<Zlength l) (hki:k<i) (hval:Znth k l 0≤Znth i l 0) : ValidNondecreasingSubsequenceEndingAt l i (xs++[i]) := by
  rcases hx with ⟨hk,hv,pre,hpre⟩
  have hn:0<Zlength xs := by rw[hpre,snoc_length];have hh:=Zlength_nonneg pre;omega
  have hlast:Znth (Zlength xs-1) xs 0=k := by
    rw[hpre,snoc_length]
    have he:Zlength pre+1-1=Zlength pre := by omega
    rw[he,snoc_last]
  refine ⟨hi,⟨by omega,by omega,?_,?_,?_⟩,xs,rfl⟩
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · have hb:=hv.2.2.1.mem hx;omega
    · have he:=List.mem_singleton.mp hx;subst x;omega
  · intro p q hp hpq hq
    rw[snoc_length] at hq
    by_cases hqo:q<Zlength xs
    · rw[snoc_old xs i p ⟨hp,by omega⟩,snoc_old xs i q ⟨by omega,hqo⟩]
      exact hv.2.2.2.1 p q hp hpq hqo
    · have he:q=Zlength xs := by omega
      rw[he,snoc_last,snoc_old xs i p ⟨hp,by omega⟩]
      have hb:0≤Znth p xs 0 ∧ Znth p xs 0<k+1 := (Forall_Znth _ 0 xs).mp hv.2.2.1 p ⟨hp,by omega⟩
      omega
  · intro p q hp
    have hq:=hp.2.2
    rw[snoc_length] at hq
    by_cases hqo:q<Zlength xs
    · rw[snoc_old xs i p ⟨hp.1,by omega⟩,snoc_old xs i q ⟨by omega,hqo⟩]
      exact hv.2.2.2.2 p q ⟨hp.1,hp.2.1,hqo⟩
    · have he:q=Zlength xs := by omega
      rw[he,snoc_last,snoc_old xs i p ⟨hp.1,by omega⟩]
      by_cases he:p=Zlength xs-1
      · rw[he,hlast];exact hval
      · have hh:=hv.2.2.2.2 p (Zlength xs-1) ⟨hp.1,by omega,by omega⟩
        rw[hlast] at hh;omega


theorem list_last (xs : List Int) : xs=[] ∨ ∃ ys x,xs=ys++[x] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih with rfl|⟨ys,y,he⟩
    · exact Or.inr ⟨[],x,rfl⟩
    · exact Or.inr ⟨x::ys,y,congrArg (List.cons x) he⟩

theorem valid_prefix (l xs : List Int) (i lim : Int) (h:ValidNondecreasingSubsequence l lim (xs++[i])) : ValidNondecreasingSubsequence l lim xs := by
  refine ⟨h.1,h.2.1,?_,?_,?_⟩
  · exact Forall.iff_forall_mem.mpr (fun x hx=>h.2.2.1.mem (List.mem_append_left [i] hx))
  · intro p q hp hpq hq
    have hh:=h.2.2.2.1 p q hp hpq (by rw[snoc_length];omega)
    rw[snoc_old xs i p ⟨hp,by omega⟩,snoc_old xs i q ⟨by omega,hq⟩] at hh
    exact hh
  · intro p q hp
    have hh:=h.2.2.2.2 p q ⟨hp.1,hp.2.1,by rw[snoc_length];omega⟩
    rw[snoc_old xs i p ⟨hp.1,by omega⟩,snoc_old xs i q ⟨by omega,hp.2.2⟩] at hh
    exact hh

theorem valid_end (l xs : List Int) (k lim : Int) (h:ValidNondecreasingSubsequence l lim (xs++[k])) : ValidNondecreasingSubsequenceEndingAt l k (xs++[k]) := by
  have hn:=Zlength_nonneg xs
  have hk:0≤k ∧ k<lim := h.2.2.1.mem (List.mem_append_right xs (List.mem_cons_self))
  have hlim:=h.2.1
  refine ⟨⟨hk.1,by omega⟩,⟨by omega,by omega,?_,h.2.2.2⟩,xs,rfl⟩
  apply (Forall_Znth _ 0 (xs++[k])).mpr
  intro p hp
  have hb:0≤Znth p (xs++[k]) 0 ∧ Znth p (xs++[k]) 0<lim := (Forall_Znth _ 0 _).mp h.2.2.1 p hp
  rw[snoc_length] at hp
  by_cases he:p=Zlength xs
  · rw[he,snoc_last];omega
  · have hh:=h.2.2.2.1 p (Zlength xs) hp.1 (by omega) (by rw[snoc_length];omega)
    rw[snoc_last] at hh
    omega

theorem valid_split (l xs : List Int) (i : Int) (h:ValidNondecreasingSubsequenceEndingAt l i xs) : xs=[i] ∨ ∃ ys k,xs=ys++[i] ∧ ValidNondecreasingSubsequenceEndingAt l k ys ∧ k<i ∧ Znth k l 0≤Znth i l 0 := by
  rcases h with ⟨hi,hv,ys,rfl⟩
  rcases list_last ys with rfl|⟨zs,k,rfl⟩
  · exact Or.inl rfl
  · have hn:=Zlength_nonneg zs
    have hp:=valid_end l zs k (i+1) (valid_prefix l (zs++[k]) i (i+1) hv)
    have hm:=hv.2.2.2.1 (Zlength zs) (Zlength zs+1) hn (by omega) (by rw[snoc_length,snoc_length];omega)
    have hval:=hv.2.2.2.2 (Zlength zs) (Zlength zs+1) ⟨hn,by omega,by rw[snoc_length,snoc_length];omega⟩
    have h1:Znth (Zlength zs) ((zs++[k])++[i]) 0=k := by rw[snoc_old (zs++[k]) i _ ⟨hn,by rw[snoc_length];omega⟩,snoc_last]
    have h2:Znth (Zlength zs+1) ((zs++[k])++[i]) 0=i := by rw[←snoc_length zs k,snoc_last]
    rw[h1,h2] at hm hval
    exact Or.inr ⟨zs++[k],k,rfl,hp,hm,hval⟩


theorem valid_limit (l xs : List Int) (i j : Int) (h:ValidNondecreasingSubsequence l i xs) (hij:i≤j) (hj:j≤Zlength l) : ValidNondecreasingSubsequence l j xs := by
  refine ⟨by have hh:=h.1;omega,hj,?_,h.2.2.2⟩
  exact Forall.iff_forall_mem.mpr (fun x hx=>by have hb:=h.2.2.1.mem hx;omega)

theorem valid_step_cases (l xs : List Int) (i : Int) (hi:0≤i) (h:ValidNondecreasingSubsequence l (i+1) xs) : ValidNondecreasingSubsequence l i xs ∨ ValidNondecreasingSubsequenceEndingAt l i xs := by
  rcases list_last xs with rfl|⟨ys,k,rfl⟩
  · exact Or.inl ⟨hi,by have hh:=h.2.1;omega,Forall.nil,mono_inc_nil,h.2.2.2.2⟩
  · have hk:0≤k ∧ k<i+1 := h.2.2.1.mem (List.mem_append_right ys (List.mem_cons_self))
    have he:=valid_end l ys k (i+1) h
    by_cases hki:k=i
    · subst k;exact Or.inr he
    · exact Or.inl (valid_limit l _ (k+1) i he.2.1 (by omega) (by have hh:=h.2.1;omega))

theorem prefix_empty (l : List Int) : LNDSLengthPrefix l 0 0 := by
  refine ⟨[],⟨⟨by omega,Zlength_nonneg l,Forall.nil,mono_inc_nil,?_⟩,?_⟩,rfl⟩
  · intro p q hp;rw[Zlength_nil] at hp;omega
  · intro xs hx
    cases xs with
    | nil => exact le_refl _
    | cons x xs => have hh:=hx.2.2.1.mem (List.mem_cons_self);omega


theorem optimal_bound (l xs:List Int) (i len:Int) (h:LNDSLengthPrefix l i len)
    (hx:ValidNondecreasingSubsequence l i xs) : Zlength xs≤len := by
  rcases h with ⟨best,⟨hb,hu⟩,he⟩
  have hh:=hu xs hx
  change Zlength best=len at he
  omega

theorem valid_empty (l:List Int) (i:Int) (hi:0≤i ∧ i≤Zlength l) : ValidNondecreasingSubsequence l i [] := by
  refine ⟨hi.1,hi.2,Forall.nil,mono_inc_nil,?_⟩
  intro p q h;have hz:Zlength ([]:List Int)=0 := rfl;omega

theorem last_snoc (l xs:List Int) (i:Int) : LastValueOf l (xs++[i]) (Znth i l 0) := by
  refine ⟨by rw[snoc_length];have :=Zlength_nonneg xs;omega,?_⟩
  rw[snoc_length,Int.add_sub_cancel,snoc_last]

theorem last_exists (l xs:List Int) (hn:0<Zlength xs) : ∃v,LastValueOf l xs v := ⟨_,hn,rfl⟩

theorem end_parts (l xs:List Int) (i:Int) (h:ValidNondecreasingSubsequenceEndingAt l i xs) :
    ∃pre,xs=pre++[i] ∧ ValidNondecreasingSubsequence l i pre ∧
      ∀v,LastValueOf l pre v→v≤Znth i l 0 := by
  rcases h with ⟨hi,hv,pre,rfl⟩
  have hp:=valid_prefix l pre i (i+1) hv
  refine ⟨pre,rfl,⟨hi.1,by omega,?_,hp.2.2.2⟩,?_⟩
  · apply (Forall_Znth _ 0 pre).mpr
    intro p hb
    have ho:0≤Znth p pre 0 ∧ Znth p pre 0<i+1 := (Forall_Znth _ 0 pre).mp hp.2.2.1 p hb
    have hh:=hv.2.2.2.1 p (Zlength pre) hb.1 hb.2 (by rw[snoc_length];omega)
    rw[snoc_old pre i p hb,snoc_last] at hh
    exact ⟨ho.1,hh⟩
  · intro v hlast
    have hh:=hv.2.2.2.2 (Zlength pre-1) (Zlength pre) ⟨by have :=hlast.1;omega,by omega,by rw[snoc_length];omega⟩
    rw[snoc_old pre i (Zlength pre-1) ⟨by have :=hlast.1;omega,by omega⟩,snoc_last] at hh
    rw[hlast.2];exact hh

theorem extend_last (l xs:List Int) (i v:Int) (hi:0≤i ∧ i<Zlength l)
    (hv:ValidNondecreasingSubsequence l i xs) (hl:LastValueOf l xs v) (hle:v≤Znth i l 0) :
    ValidNondecreasingSubsequence l (i+1) (xs++[i]) := by
  rcases list_last xs with rfl|⟨pre,k,rfl⟩
  · have :=hl.1;have hz:Zlength ([]:List Int)=0 := rfl;omega
  · have he:=valid_end l pre k i hv
    have hk:0≤k ∧ k<i := hv.2.2.1.mem (List.mem_append_right pre List.mem_cons_self)
    have hvk:v=Znth k l 0 := by
      have hh:=hl.2
      rw[snoc_length,Int.add_sub_cancel,snoc_last] at hh
      exact hh
    exact (valid_extend l (pre++[k]) k i he hi hk.2 (by omega)).2.1

theorem extend_at (l tails:List Int) (i len k:Int) (h:Frontier l i tails len)
    (hi:0≤i ∧ i<Zlength l) (hk:0≤k ∧ k≤len)
    (hp:UpperBoundPartitionIndexed tails len (Znth i l 0) k k) :
    ∃xs,ValidNondecreasingSubsequence l (i+1) xs ∧ Zlength xs=k+1 ∧ LastValueOf l xs (Znth i l 0) := by
  by_cases hz:k=0
  · subst k
    exact ⟨[i],(valid_single l i hi).2.1,rfl,last_snoc l [] i⟩
  · obtain ⟨xs,hxs,hlen,hlast⟩:=h.real (k-1) ⟨by omega,by omega⟩
    exact ⟨xs++[i],extend_last l xs i _ hi hxs hlast (hp.1 (k-1) ⟨by omega,by omega⟩),
      by rw[snoc_length];omega,last_snoc l xs i⟩

theorem ending_bound (l tails xs:List Int) (i len k:Int) (h:Frontier l i tails len)
    (hk:0≤k) (hp:UpperBoundPartitionIndexed tails len (Znth i l 0) k k)
    (hx:ValidNondecreasingSubsequenceEndingAt l i xs) : Zlength xs≤k+1 := by
  obtain ⟨pre,rfl,hpre,hle⟩:=end_parts l xs i hx
  have hb:=optimal_bound l pre i len h.optimal hpre
  rw[snoc_length]
  by_contra hn
  obtain ⟨v,hv⟩:=last_exists l pre (by omega)
  have hlo:=h.lower pre (Zlength pre-1) v hpre (by omega) ⟨by omega,by omega⟩ hv
  have hup:=hp.2 (Zlength pre-1) ⟨by omega,by omega⟩
  have hvx:=hle v hv
  omega


theorem frontier_update (l tails updated:List Int) (i len k newlen:Int)
    (hf:Frontier l i tails len) (hi:0≤i ∧ i<Zlength l) (hk:0≤k ∧ k≤len)
    (hp:UpperBoundPartitionIndexed tails len (Znth i l 0) k k)
    (hn:newlen=max len (k+1)) (hl:Zlength updated=newlen)
    (hread:∀j,0≤j ∧ j<newlen→Znth j updated 0=if j=k then Znth i l 0 else Znth j tails 0) :
    Frontier l (i+1) updated newlen := by
  have hsize:len≤newlen ∧ k<newlen ∧ newlen≤len+1 ∧ 0<newlen := by omega
  have hold:∀j,0≤j ∧ j<newlen→j≠k→j<len := by intro j hj he;omega
  have hr:LNDTailsRealizability l (i+1) updated newlen := by
    intro j hj
    rw[hread j hj]
    by_cases he:j=k
    · subst j;rw[if_pos rfl];exact extend_at l tails i len k hf hi hk hp
    · rw[if_neg he]
      obtain ⟨xs,hxs,hlen,hlast⟩:=hf.real j ⟨hj.1,hold j hj he⟩
      exact ⟨xs,valid_limit l xs i (i+1) hxs (by omega) (by omega),hlen,hlast⟩
  refine ⟨hl,?_,hr,?_,?_⟩
  · apply (mono_nondec_iff_increasing updated).mp
    intro p q hp0 hpq hq
    rw[hl] at hq
    have hpb:0≤p ∧ p<newlen := by omega
    have hqb:0≤q ∧ q<newlen := by omega
    by_cases he:p=q
    · subst p;exact le_refl _
    rw[hread p hpb,hread q hqb]
    by_cases hpk:p=k
    · subst p
      rw[if_pos rfl,if_neg (show q≠k by omega)]
      exact le_of_lt (hp.2 q ⟨by omega,hold q hqb (by omega)⟩)
    by_cases hqk:q=k
    · subst q
      rw[if_neg hpk,if_pos rfl]
      exact hp.1 p ⟨hp0,by omega⟩
    rw[if_neg hpk,if_neg hqk]
    apply (mono_nondec_iff_increasing tails).mpr hf.ordered p q hp0 hpq
    rw[hf.shape];exact hold q hqb hqk
  · intro xs j v hv hlen hj hlast
    rw[hread j hj]
    rcases valid_step_cases l xs i hi.1 hv with ho|he
    · have hb:=optimal_bound l xs i len hf.optimal ho
      have hjo:0≤j ∧ j<len := by omega
      have hlo:=hf.lower xs j v ho hlen hjo hlast
      by_cases hjk:j=k
      · subst j;rw[if_pos rfl]
        have hx:=hp.2 k ⟨by omega,hjo.2⟩
        omega
      · rw[if_neg hjk];exact hlo
    · have hb:=ending_bound l tails xs i len k hf hk.1 hp he
      have hvx:v=Znth i l 0 := by
        obtain ⟨pre,heq⟩:=he.2.2
        rw[heq] at hlast
        exact hlast.2.trans (last_snoc l pre i).2.symm
      rw[hvx]
      by_cases hjk:j=k
      · rw[if_pos hjk]
      · rw[if_neg hjk];exact hp.1 j ⟨hj.1,by omega⟩
  · obtain ⟨xs,hxs,hlen,hlast⟩:=hr (newlen-1) ⟨by omega,by omega⟩
    refine ⟨xs,⟨hxs,?_⟩,by change Zlength xs=newlen;omega⟩
    intro ys hy
    change Zlength ys≤Zlength xs
    rcases valid_step_cases l ys i hi.1 hy with ho|he
    · have hb:=optimal_bound l ys i len hf.optimal ho;omega
    · have hb:=ending_bound l tails ys i len k hf hk.1 hp he;omega

theorem frontier_empty (l:List Int) : Frontier l 0 [] 0 := by
  refine ⟨rfl,True.intro,?_,?_,prefix_empty l⟩
  · intro k hk;omega
  · intro xs k v hv hl hk;omega

theorem minimum_lower (l:List Int) (i:Int) (tails:List Int) (len:Int)
    (hm:LNDTailsMinimality l i tails len) : LNDTailsLowerBounds l i tails len := by
  intro xs k v hv hl hk hlast
  obtain ⟨best,⟨hmem,hbound⟩,he⟩:=hm k hk
  have hh:=hbound v ⟨xs,hv,hl,hlast⟩
  change best=Znth k tails 0 at he
  change best≤v at hh
  omega

theorem realized_minimum (l:List Int) (i:Int) (tails:List Int) (len:Int)
    (hr:LNDTailsRealizability l i tails len) (hb:LNDTailsLowerBounds l i tails len) : LNDTailsMinimality l i tails len := by
  intro k hk
  refine ⟨Znth k tails 0,⟨hr k hk,?_⟩,rfl⟩
  rintro v ⟨xs,hxs,hlen,hlast⟩
  exact hb xs k v hxs hlen hk hlast


theorem slice_length (tails:List Int) (lo hi:Int) (hb:0≤lo ∧ lo≤hi) (hh:hi≤Zlength tails) :
    Zlength (sublist lo hi tails)=hi-lo := ListLib.Zlength_sublist lo hi tails hb hh

theorem partition_iff (tails:List Int) (len x left right:Int) (hl:Zlength tails=len)
    (hb:0≤left ∧ left≤right ∧ right≤len) :
    UpperBoundPartition tails len x left right ↔ UpperBoundPartitionIndexed tails len x left right := by
  have hll:=slice_length tails 0 left ⟨by omega,hb.1⟩ (by omega)
  have hrl:=slice_length tails right len ⟨by omega,hb.2.2⟩ (by omega)
  constructor
  · rintro ⟨ha,hb'⟩
    constructor
    · intro k hk
      have hv:Znth k (sublist 0 left tails) 0≤x := (Forall_Znth _ 0 _).mp ha k (by omega)
      rw[Znth_sublist 0 0 k left tails (by omega) (by omega),Int.add_zero] at hv
      exact hv
    · intro k hk
      have hv:x<Znth (k-right) (sublist right len tails) 0 := (Forall_Znth _ 0 _).mp hb' (k-right) (by omega)
      rw[Znth_sublist 0 right (k-right) len tails (by omega) (by omega),show k-right+right=k by omega] at hv
      exact hv
  · rintro ⟨ha,hb'⟩
    constructor
    · apply (Forall_Znth _ 0 _).mpr
      intro k hk
      rw[Znth_sublist 0 0 k left tails (by omega) (by omega),Int.add_zero]
      exact ha k (by omega)
    · apply (Forall_Znth _ 0 _).mpr
      intro k hk
      rw[Znth_sublist 0 right k len tails (by omega) (by omega)]
      exact hb' (k+right) (by omega)

theorem partition_initial (tails:List Int) (len x:Int) (hl:Zlength tails=len) :
    UpperBoundPartition tails len x 0 len := by
  have hn:=Zlength_nonneg tails
  apply (partition_iff tails len x 0 len hl (by omega)).mpr
  constructor <;> intro k hk <;> omega

theorem partition_left (tails:List Int) (len x left right mid:Int) (hl:Zlength tails=len)
    (hb:0≤left ∧ left≤mid ∧ mid<right ∧ right≤len)
    (ho:increasing tails) (hp:UpperBoundPartition tails len x left right)
    (hx:Znth mid tails 0≤x) : UpperBoundPartition tails len x (mid+1) right := by
  have hpi:=(partition_iff tails len x left right hl (by omega)).mp hp
  apply (partition_iff tails len x (mid+1) right hl (by omega)).mpr
  refine ⟨?_,hpi.2⟩
  intro k hk
  have hh:=(mono_nondec_iff_increasing tails).mpr ho k mid hk.1 (by omega) (by omega)
  omega

theorem partition_right (tails:List Int) (len x left right mid:Int) (hl:Zlength tails=len)
    (hb:0≤left ∧ left≤mid ∧ mid<right ∧ right≤len)
    (ho:increasing tails) (hp:UpperBoundPartition tails len x left right)
    (hx:x<Znth mid tails 0) : UpperBoundPartition tails len x left mid := by
  have hpi:=(partition_iff tails len x left right hl (by omega)).mp hp
  apply (partition_iff tails len x left mid hl (by omega)).mpr
  refine ⟨hpi.1,?_⟩
  intro k hk
  have hh:=(mono_nondec_iff_increasing tails).mpr ho mid k (by omega) hk.1 (by omega)
  omega

theorem midpoint_bounds (left right:Int) (h:left<right) :
    left≤left+Z.quot (right-left) 2 ∧ left+Z.quot (right-left) 2<right := by
  have he:Z.quot (right-left) 2=(right-left)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[he];omega

theorem splice_eq (tails:List Int) (k x n:Int) (hl:Zlength tails=n) (hk:0≤k ∧ k<n) :
    replace_Znth k x tails=sublist 0 k tails++x::sublist (k+1) n tails := by
  rw[SimpleC.SL.PtrArray2LibCore.PtrArray2LibCoreSig.PtrArray2Lib.replace_Znth_decomp k tails x (by omega)]
  unfold sublist firstn skipn
  simp only[Int.toNat_zero,List.drop_zero]
  rw[show n.toNat=tails.length by change n.toNat=(Zlength tails).toNat;rw[hl],List.take_length]
  have he:Nat.succ k.toNat=(k+1).toNat := by omega
  rw[he]

theorem update_prefix (l tails:List Int) (i len k newlen:Int)
    (hf:Frontier l i (sublist 0 len tails) len)
    (hi:0≤i ∧ i<Zlength l) (hn:Zlength tails=Zlength l)
    (hb:0≤k ∧ k≤len ∧ len≤i) (hne:newlen=max len (k+1))
    (hp:UpperBoundPartition (sublist 0 len tails) len (Znth i l 0) k k) :
    Frontier l (i+1) (sublist 0 newlen (replace_Znth k (Znth i l 0) tails)) newlen := by
  have hnew:0≤newlen ∧ newlen≤Zlength tails := by omega
  have hul:Zlength (replace_Znth k (Znth i l 0) tails)=Zlength tails := Zlength_replace_Znth _ _ _
  apply frontier_update l (sublist 0 len tails) _ i len k newlen hf hi ⟨hb.1,hb.2.1⟩
    ((partition_iff _ len _ k k hf.shape (by omega)).mp hp) hne
  · have hh:=slice_length (replace_Znth k (Znth i l 0) tails) 0 newlen ⟨by omega,hnew.1⟩ (by omega)
    omega
  · intro j hj
    rw[Znth_sublist 0 0 j newlen _ (by omega) (by omega),Int.add_zero]
    by_cases he:j=k
    · subst j;rw[if_pos rfl,Znth_replace_Znth_Same 0 tails k _ (by omega)]
    · rw[if_neg he,Znth_replace_Znth_Diff 0 tails k j _ (by omega) (by omega) (Ne.symm he)]
      rw[Znth_sublist 0 0 j len tails (by omega) (by omega),Int.add_zero]

theorem initial_facts (l tails:List Int) :
    LNDTailsMinimality l 0 (sublist 0 0 tails) 0 ∧ LNDSOptimalLength l 0 0 ∧
    LNDTailsRealizability l 0 (sublist 0 0 tails) 0 ∧ LNDTailsRepresentation (sublist 0 0 tails) 0 := by
  have he:sublist 0 0 tails=[] := rfl
  rw[he]
  exact ⟨realized_minimum l 0 [] 0 (frontier_empty l).real (frontier_empty l).lower,
    (frontier_empty l).optimal,(frontier_empty l).real,(frontier_empty l).ordered⟩


theorem prefix_read (tails:List Int) (len k:Int) (hk:0≤k ∧ k<len) :
    Znth k (sublist 0 len tails) 0=Znth k tails 0 := by
  rw[Znth_sublist 0 0 k len tails (by omega) (by omega),Int.add_zero]

theorem updated_facts (l tails:List Int) (i len k newlen x n:Int)
    (hl:Zlength l=n) (ht:Zlength tails=n) (hi:0≤i ∧ i<n)
    (hb:0≤k ∧ k≤len ∧ len≤i) (hx:x=Znth i l 0) (hn:newlen=max len (k+1))
    (ho:LNDTailsRepresentation (sublist 0 len tails) len)
    (hr:LNDTailsRealizability l i (sublist 0 len tails) len)
    (hm:LNDTailsMinimality l i (sublist 0 len tails) len)
    (hop:LNDSOptimalLength l i len)
    (hp:UpperBoundPartition (sublist 0 len tails) len x k k) :
    let updated:=sublist 0 k tails++x::sublist (k+1) n tails
    LNDTailsMinimality l (i+1) (sublist 0 newlen updated) newlen ∧
    LNDSOptimalLength l (i+1) newlen ∧
    LNDTailsRealizability l (i+1) (sublist 0 newlen updated) newlen ∧
    LNDTailsRepresentation (sublist 0 newlen updated) newlen ∧ Zlength updated=n := by
  dsimp only
  rw[←splice_eq tails k x n ht (by omega)]
  have hf:Frontier l i (sublist 0 len tails) len :=
    ⟨by have hh:=slice_length tails 0 len ⟨by omega,by omega⟩ (by omega);omega,
      ho,hr,minimum_lower l i _ len hm,hop⟩
  rw[hx] at hp ⊢
  have hu:=update_prefix l tails i len k newlen hf (by omega) (by omega) hb hn hp
  exact ⟨realized_minimum l (i+1) _ newlen hu.real hu.lower,hu.optimal,hu.real,hu.ordered,
    by rw[Zlength_replace_Znth];exact ht⟩

end SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib
