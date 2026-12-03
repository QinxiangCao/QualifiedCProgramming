import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.Interface
import ListLib.General.Length
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_lib
open AUXLib MaxMinLib
def EvenB (x : Int) : Bool := decide (x%2=0)
def edge_lower (b : List Int) (i : Int) : Int := min (Znth i b 0) (Znth (i+1) b 0)
def ValidFoldedPlacement (s positions : List Int) (width : Int) : Prop := Zlength positions=Zlength s ∧ (1≤width ∧ width≤Zlength s) ∧ Forall (fun p=>0≤p ∧ p<width) positions ∧
  (∀ i,0≤i ∧ i<Zlength positions-1 → Z.abs (Znth (i+1) positions 0-Znth i positions 0)=1) ∧
  (∀ i j,0≤i ∧ i<Zlength s → 0≤j ∧ j<Zlength s → Znth i positions 0=Znth j positions 0 → Znth i s 0=Znth j s 0) ∧
  ∀ p,0≤p ∧ p<width → p∈positions
def Pre (s : List Int) : Prop := (1≤Zlength s ∧ Zlength s≤200000) ∧ Forall (fun c=>c=48 ∨ c=49) s
def Spec (s : List Int) (out : Int) : Prop := min_value_of_subset (·≤·) (fun c:List Int×Int=>ValidFoldedPlacement s c.1 c.2) Prod.snd out
def ValidFoldedPlacementEdges (s b : List Int) (w : Int) : Prop := Zlength b=Zlength s+1 ∧ (1≤w ∧ w≤Zlength s) ∧ Forall (fun p=>0≤p ∧ p≤w) b ∧
  (∀ i,0≤i ∧ i<Zlength s → Z.abs (Znth (i+1) b 0-Znth i b 0)=1) ∧
  (∀ i j,0≤i ∧ i<Zlength s → 0≤j ∧ j<Zlength s → edge_lower b i=edge_lower b j → Znth i s 0=Znth j s 0) ∧
  ∀ p,0≤p ∧ p<w → ∃ i,(0≤i ∧ i<Zlength s) ∧ edge_lower b i=p
def SpecEdges (s : List Int) (out : Int) : Prop := min_value_of_subset (·≤·) (fun c:List Int×Int=>ValidFoldedPlacementEdges s c.1 c.2) Prod.snd out
def AlternatingWalkExtrema (s b : List Int) (cur mn mx : Int) : Prop := Zlength b=Zlength s+1 ∧ Znth 0 b 0=0 ∧ Znth (Zlength s) b 0=cur ∧
  (∀ k,0≤k ∧ k<Zlength s → Z.abs (Znth (k+1) b 0-Znth k b 0)=1) ∧
  (∀ k,0≤k ∧ k<Zlength s → (Znth k s 0=49 ↔ EvenB (edge_lower b k)=true)) ∧
  (∀ k,0≤k ∧ k<Zlength b → mn≤Znth k b 0 ∧ Znth k b 0≤mx) ∧ mn∈b ∧ mx∈b
def FoldPrefixState (s : List Int) (i cur mn mx : Int) : Prop := (0≤i ∧ i≤Zlength s) ∧ ∃ b,AlternatingWalkExtrema (sublist 0 i s) b cur mn mx ∧ ∀ candidate width,ValidFoldedPlacementEdges (sublist 0 i s) candidate width → mx-mn≤width
def AlternatingLabelPlacement (s b : List Int) (w : Int) : Prop := ValidFoldedPlacementEdges s b w ∧ ∃ phase:Bool,∀ i,0≤i ∧ i<Zlength s → (Znth i s 0=49 ↔ EvenB (edge_lower b i)=phase)
def SpecAlternatingEdges (s : List Int) (out : Int) : Prop := min_value_of_subset (·≤·) (fun c:List Int×Int=>AlternatingLabelPlacement s c.1 c.2) Prod.snd out
def FoldPrefixAlternatingState (s : List Int) (i cur mn mx : Int) : Prop := (0≤i ∧ i≤Zlength s) ∧ ∃ b,AlternatingWalkExtrema (sublist 0 i s) b cur mn mx ∧ ∀ candidate width,AlternatingLabelPlacement (sublist 0 i s) candidate width → mx-mn≤width

theorem abs_eq (x : Int) : Z.abs x=abs x := Int.natCast_natAbs x
theorem abs_one (x : Int) (h:Z.abs x=1) : x=1 ∨ x= -1 := by
  rw[abs_eq] at h
  by_cases hx:0≤x
  · rw[abs_of_nonneg hx] at h;exact Or.inl h
  · rw[abs_of_neg (by omega)] at h;right;omega
theorem even_step (x : Int) : EvenB (x+1)= !(EvenB x) ∧ EvenB (x-1)= !(EvenB x) := by
  unfold EvenB
  by_cases h:x%2=0
  · have hp:(x+1)%2≠0 := by omega
    have hm:(x-1)%2≠0 := by omega
    simp only[h,hp,hm,decide_true,decide_false,Bool.not_true];exact ⟨True.intro,True.intro⟩
  · have hp:(x+1)%2=0 := by omega
    have hm:(x-1)%2=0 := by omega
    simp only[h,hp,hm,decide_true,decide_false,Bool.not_false];exact ⟨True.intro,True.intro⟩
theorem even_sub (x m : Int) : (EvenB (x-m)=EvenB m) ↔ EvenB x=true := by
  unfold EvenB
  by_cases hx:x%2=0 <;> by_cases hm:m%2=0
  all_goals have hd:(x-m)%2=0 ↔ (x%2=0 ↔ m%2=0) := by omega
  all_goals simp only[hx,hm,iff_true,iff_false,not_true_eq_false,not_false_eq_true] at hd
  all_goals simp only[hd,hx,hm,decide_true,decide_false,Bool.false_eq_true,Bool.true_eq_false]
def Orientation (a b : Int) (phase : Bool) : Bool := (EvenB b==phase)==EvenB a
theorem step_orientation (c a a' b b' : Int) (phase : Bool)
    (ha:Z.abs (a'-a)=1) (hb:Z.abs (b'-b)=1)
    (hla:c=49 ↔ EvenB (min a a')=true) (hlb:c=49 ↔ EvenB (min b b')=phase) :
    Orientation a' b' phase=Orientation a b phase ∧
    (if Orientation a b phase then b'-b=a'-a else b'-b= -(a'-a)) := by
  have hrel := hla.symm.trans hlb
  clear hla hlb
  rcases abs_one _ ha with ha|ha <;> rcases abs_one _ hb with hb|hb
  all_goals have ea:a'=a+1 ∨ a'=a-1 := by omega
  all_goals have eb:b'=b+1 ∨ b'=b-1 := by omega
  all_goals rcases ea with ea|ea <;> rcases eb with eb|eb
  all_goals try omega
  all_goals rw[ea,eb] at hrel ⊢
  all_goals simp only[min_eq_left (show a≤a+1 by omega),min_eq_right (show a-1≤a by omega),min_eq_left (show b≤b+1 by omega),min_eq_right (show b-1≤b by omega),(even_step a).2,(even_step b).2] at hrel
  all_goals unfold Orientation
  all_goals simp only[(even_step a).1,(even_step a).2,(even_step b).1,(even_step b).2]
  all_goals cases heA:EvenB a <;> cases heB:EvenB b <;> cases phase
  all_goals simp only[heA,heB,Bool.not_true,Bool.not_false,Bool.true_eq_false,Bool.false_eq_true,Bool.true_beq,Bool.false_beq,↓reduceIte,eq_self,iff_true,iff_false,not_false_eq_true,not_true_eq_false,true_and,and_true] at hrel ⊢
  all_goals omega

theorem paths_isometry (s a b : List Int) (phase : Bool)
    (hlenA:Zlength a=Zlength s+1) (hlenB:Zlength b=Zlength s+1)
    (ha:∀ k,0≤k ∧ k<Zlength s → Z.abs (Znth (k+1) a 0-Znth k a 0)=1)
    (hb:∀ k,0≤k ∧ k<Zlength s → Z.abs (Znth (k+1) b 0-Znth k b 0)=1)
    (hla:∀ k,0≤k ∧ k<Zlength s → (Znth k s 0=49 ↔ EvenB (edge_lower a k)=true))
    (hlb:∀ k,0≤k ∧ k<Zlength s → (Znth k s 0=49 ↔ EvenB (edge_lower b k)=phase))
    (n : Nat) (hn:(n:Int)≤Zlength s) :
    Orientation (Znth n a 0) (Znth n b 0) phase=Orientation (Znth 0 a 0) (Znth 0 b 0) phase ∧
    (if Orientation (Znth 0 a 0) (Znth 0 b 0) phase then Znth n b 0-Znth 0 b 0=Znth n a 0-Znth 0 a 0 else Znth n b 0-Znth 0 b 0= -(Znth n a 0-Znth 0 a 0)) := by
  induction n with
  | zero => simp only[Nat.cast_zero];refine ⟨True.intro,?_⟩;split <;> omega
  | succ n ih =>
    have hi:0≤(n:Int) ∧ (n:Int)<Zlength s := ⟨Int.natCast_nonneg _,by omega⟩
    have ih':=ih (by omega)
    have hs:=step_orientation (Znth n s 0) (Znth n a 0) (Znth ((n:Int)+1) a 0) (Znth n b 0) (Znth ((n:Int)+1) b 0) phase (ha n hi) (hb n hi) (hla n hi) (hlb n hi)
    have he:(n.succ:Int)=(n:Int)+1 := by omega
    rw[he]
    refine ⟨hs.1.trans ih'.1,?_⟩
    rw[ih'.1] at hs
    cases heo:Orientation (Znth 0 a 0) (Znth 0 b 0) phase <;> simp only[heo,↓reduceIte,Bool.false_eq_true] at ih' hs ⊢ <;> omega

theorem member_index (xs : List Int) (x : Int) (hx:x∈xs) : ∃ i,(0≤i ∧ i<Zlength xs) ∧ Znth i xs 0=x := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨0,⟨by omega,by rw[Zlength_cons];have h:=Zlength_nonneg xs;omega⟩,rfl⟩
    · obtain ⟨i,hi,he⟩:=ih hx
      refine ⟨i+1,⟨by omega,by rw[Zlength_cons];omega⟩,?_⟩
      rw[Znth_cons 0 (i+1) a xs (by omega)]
      simpa only[Int.add_sub_cancel] using he
theorem rigidity (s a b : List Int) (cur mn mx w : Int) (ha:AlternatingWalkExtrema s a cur mn mx) (hb:AlternatingLabelPlacement s b w) : mx-mn≤w := by
  obtain ⟨imin,himin,hemin⟩:=member_index a mn ha.2.2.2.2.2.2.1
  obtain ⟨imax,himax,hemax⟩:=member_index a mx ha.2.2.2.2.2.2.2
  obtain ⟨phase,hphase⟩:=hb.2
  have hlen:=ha.1
  have hlenb:=hb.1.1
  have hmin:=paths_isometry s a b phase hlen hlenb ha.2.2.2.1 hb.1.2.2.2.1 ha.2.2.2.2.1 hphase imin.toNat (by omega)
  have hmax:=paths_isometry s a b phase hlen hlenb ha.2.2.2.1 hb.1.2.2.2.1 ha.2.2.2.2.1 hphase imax.toNat (by omega)
  rw[Int.toNat_of_nonneg himin.1,hemin] at hmin
  rw[Int.toNat_of_nonneg himax.1,hemax] at hmax
  have hbmin:=(Forall_Znth _ 0 b).mp hb.1.2.2.1 imin (by omega)
  have hbmax:=(Forall_Znth _ 0 b).mp hb.1.2.2.1 imax (by omega)
  cases heo:Orientation (Znth 0 a 0) (Znth 0 b 0) phase <;> simp only[heo,↓reduceIte,Bool.false_eq_true] at hmin hmax <;> omega
theorem app_first (xs ys : List Int) (i : Int) (hi:0≤i ∧ i<Zlength xs) : Znth i (xs++ys) 0=Znth i xs 0 := ListLib.app_Znth1 0 xs ys i hi
theorem app_last (xs : List Int) (x : Int) : Znth (Zlength xs) (xs++[x]) 0=x := by rw[app_Znth2 0 xs [x] _ (le_refl _),Int.sub_self];rfl
theorem snoc_length (xs : List Int) (x : Int) : Zlength (xs++[x])=Zlength xs+1 := by rw[Zlength_app];rfl
theorem walk_snoc (s b : List Int) (c cur mn mx next mn' mx' : Int)
    (h:AlternatingWalkExtrema s b cur mn mx) (hs:Z.abs (next-cur)=1)
    (hl:c=49 ↔ EvenB (min cur next)=true) (hmn:mn'≤mn) (hmx:mx≤mx')
    (hn:mn'≤next ∧ next≤mx') (hin:mn'=mn ∨ mn'=next) (hix:mx'=mx ∨ mx'=next) :
    AlternatingWalkExtrema (s++[c]) (b++[next]) next mn' mx' := by
  obtain ⟨hlen,h0,hcur,hstep,hlabel,hbounds,hmemn,hmemx⟩:=h
  have hz:=Zlength_nonneg s
  have endidx:Znth (Zlength s+1) (b++[next]) 0=next := by rw[←hlen,app_last]
  refine ⟨by rw[snoc_length,snoc_length,hlen],?_,?_,?_,?_,?_,?_,?_⟩
  · rw[app_first b [next] 0 (by omega)];exact h0
  · rw[snoc_length];exact endidx
  · intro k hk
    rw[snoc_length] at hk
    by_cases hi:k<Zlength s
    · rw[app_first b [next] (k+1) (by omega),app_first b [next] k (by omega)]
      exact hstep k ⟨hk.1,hi⟩
    · have he:k=Zlength s := by omega
      subst k;rw[endidx,app_first b [next] (Zlength s) (by omega),hcur];exact hs
  · intro k hk
    rw[snoc_length] at hk
    by_cases hi:k<Zlength s
    · rw[app_first s [c] k ⟨hk.1,hi⟩]
      unfold edge_lower
      rw[app_first b [next] (k+1) (by omega),app_first b [next] k (by omega)]
      exact hlabel k ⟨hk.1,hi⟩
    · have he:k=Zlength s := by omega
      subst k;rw[app_last]
      unfold edge_lower
      rw[endidx,app_first b [next] (Zlength s) (by omega),hcur];exact hl
  · intro k hk
    rw[snoc_length] at hk
    by_cases hi:k<Zlength b
    · rw[app_first b [next] k ⟨hk.1,hi⟩]
      have hb:=hbounds k ⟨hk.1,hi⟩;omega
    · have he:k=Zlength b := by omega
      subst k;rw[app_last];exact hn
  · rcases hin with rfl|rfl
    · exact List.mem_append_left _ hmemn
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rcases hix with rfl|rfl
    · exact List.mem_append_left _ hmemx
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
theorem sub_snoc (s : List Int) (i : Int) (hi:0≤i ∧ i<Zlength s) : sublist 0 (i+1) s=sublist 0 i s++[Znth i s 0] := by
  rw[sublist_split 0 (i+1) i s ⟨by omega,hi.1⟩ ⟨by omega,by omega⟩,sublist_single 0 i s hi]
theorem prefix_step (s : List Int) (i cur mn mx next mn' mx' : Int)
    (hi:0≤i ∧ i<Zlength s) (h:FoldPrefixAlternatingState s i cur mn mx) (hs:Z.abs (next-cur)=1)
    (hl:Znth i s 0=49 ↔ EvenB (min cur next)=true) (hmn:mn'≤mn) (hmx:mx≤mx')
    (hn:mn'≤next ∧ next≤mx') (hin:mn'=mn ∨ mn'=next) (hix:mx'=mx ∨ mx'=next) :
    FoldPrefixAlternatingState s (i+1) next mn' mx' := by
  obtain ⟨_,b,hb,_⟩:=h
  have hnew:=walk_snoc (sublist 0 i s) b (Znth i s 0) cur mn mx next mn' mx' hb hs hl hmn hmx hn hin hix
  rw[←sub_snoc s i hi] at hnew
  exact ⟨⟨by omega,by omega⟩,b++[next],hnew,fun candidate width hc=>rigidity _ _ _ _ _ _ _ hnew hc⟩
theorem prefix_initial (s : List Int) : FoldPrefixAlternatingState s 0 0 0 0 := by
  have hw:AlternatingWalkExtrema [] [0] 0 0 0 := by
    refine ⟨rfl,rfl,rfl,?_,?_,?_,List.mem_singleton.mpr rfl,List.mem_singleton.mpr rfl⟩
    · intro k hk;change 0≤k ∧ k<0 at hk;omega
    · intro k hk;change 0≤k ∧ k<0 at hk;omega
    · intro k hk;change 0≤k ∧ k<1 at hk
      have he:k=0 := by omega
      subst k;exact ⟨le_refl _,le_refl _⟩
  refine ⟨⟨by omega,Zlength_nonneg s⟩,[0],hw,?_⟩
  intro candidate w hc
  have hw:=hc.1.2.1;omega

def UnitWalk (b : List Int) : Prop := ∀ k,0≤k ∧ k<Zlength b-1 → Z.abs (Znth (k+1) b 0-Znth k b 0)=1
theorem distance_forward (b : List Int) (hb:UnitWalk b) (i : Int) (n : Nat) (hi:0≤i) (hn:i+(n:Int)<Zlength b) :
    -(n:Int)≤Znth (i+n) b 0-Znth i b 0 ∧ Znth (i+n) b 0-Znth i b 0≤n := by
  induction n with
  | zero => simp only[Nat.cast_zero,Int.add_zero,Int.sub_self,Int.neg_zero];exact ⟨le_refl _,le_refl _⟩
  | succ n ih =>
    have ih':=ih (by omega)
    have hs:=abs_one _ (hb (i+n) ⟨by omega,by omega⟩)
    have he:i+(n.succ:Int)=i+n+1 := by omega
    rw[he];rcases hs with hs|hs <;> omega
theorem distance_pair (b : List Int) (hb:UnitWalk b) (x y : Int) (hx:x∈b) (hy:y∈b) : y-x≤Zlength b-1 := by
  obtain ⟨i,hi,hxi⟩:=member_index b x hx
  obtain ⟨j,hj,hyj⟩:=member_index b y hy
  by_cases hij:i≤j
  · have hd:=distance_forward b hb i (j-i).toNat hi.1 (by omega)
    have he:i+((j-i).toNat:Int)=j := by omega
    rw[he,hxi,hyj] at hd;omega
  · have hd:=distance_forward b hb j (i-j).toNat hj.1 (by omega)
    have he:j+((i-j).toNat:Int)=i := by omega
    rw[he,hxi,hyj] at hd;omega
theorem crossing_up (b : List Int) (hb:UnitWalk b) (q : Int) (h0:Znth 0 b 0≤q) (n : Nat) (hn:(n:Int)<Zlength b) (hlast:q<Znth n b 0) :
    ∃ i,(0≤i ∧ i<(n:Int)) ∧ edge_lower b i=q := by
  induction n with
  | zero => simp only[Nat.cast_zero] at hlast;omega
  | succ n ih =>
    by_cases hprev:q<Znth (n:Int) b 0
    · obtain ⟨i,hi,he⟩:=ih (by omega) hprev
      exact ⟨i,⟨hi.1,by omega⟩,he⟩
    · have hi:0≤(n:Int) ∧ (n:Int)<Zlength b-1 := ⟨Int.natCast_nonneg _,by omega⟩
      have hs:=abs_one _ (hb n hi)
      have he:(n.succ:Int)=(n:Int)+1 := by omega
      rw[he] at hlast
      refine ⟨n,⟨hi.1,by omega⟩,?_⟩
      unfold edge_lower
      rcases hs with hs|hs <;> omega
theorem crossing_down (b : List Int) (hb:UnitWalk b) (q : Int) (h0:q<Znth 0 b 0) (n : Nat) (hn:(n:Int)<Zlength b) (hlast:Znth n b 0≤q) :
    ∃ i,(0≤i ∧ i<(n:Int)) ∧ edge_lower b i=q := by
  induction n with
  | zero => simp only[Nat.cast_zero] at hlast;omega
  | succ n ih =>
    by_cases hprev:Znth (n:Int) b 0≤q
    · obtain ⟨i,hi,he⟩:=ih (by omega) hprev
      exact ⟨i,⟨hi.1,by omega⟩,he⟩
    · have hi:0≤(n:Int) ∧ (n:Int)<Zlength b-1 := ⟨Int.natCast_nonneg _,by omega⟩
      have hs:=abs_one _ (hb n hi)
      have he:(n.succ:Int)=(n:Int)+1 := by omega
      rw[he] at hlast
      refine ⟨n,⟨hi.1,by omega⟩,?_⟩
      unfold edge_lower
      rcases hs with hs|hs <;> omega
theorem walk_covers (b : List Int) (hb:UnitWalk b) (mn mx q : Int) (hmn:mn∈b) (hmx:mx∈b) (hq:mn≤q ∧ q<mx) : ∃ i,(0≤i ∧ i<Zlength b-1) ∧ edge_lower b i=q := by
  by_cases h0:Znth 0 b 0≤q
  · obtain ⟨j,hj,he⟩:=member_index b mx hmx
    have hj':(j.toNat:Int)=j := Int.toNat_of_nonneg hj.1
    obtain ⟨i,hi,he'⟩:=crossing_up b hb q h0 j.toNat (by omega) (by rw[hj',he];exact hq.2)
    exact ⟨i,⟨hi.1,by omega⟩,he'⟩
  · obtain ⟨j,hj,he⟩:=member_index b mn hmn
    have hj':(j.toNat:Int)=j := Int.toNat_of_nonneg hj.1
    obtain ⟨i,hi,he'⟩:=crossing_down b hb q (by omega) j.toNat (by omega) (by rw[hj',he];exact hq.1)
    exact ⟨i,⟨hi.1,by omega⟩,he'⟩
theorem map_nth (f : Int → Int) (b : List Int) (k : Int) (hk:0≤k ∧ k<Zlength b) : Znth k (b.map f) 0=f (Znth k b 0) := ListLib.Znth_map f b k 0 0 hk
theorem map_length (f : Int → Int) (b : List Int) : Zlength (b.map f)=Zlength b := congrArg Int.ofNat (List.length_map f)
theorem normalized_candidate (s b : List Int) (cur mn mx : Int) (hs:1≤Zlength s)
    (hbinary:∀ k,0≤k ∧ k<Zlength s → Znth k s 0=48 ∨ Znth k s 0=49) (h:AlternatingWalkExtrema s b cur mn mx) :
    ∃ shifted,AlternatingLabelPlacement s shifted (mx-mn) := by
  obtain ⟨hlen,h0,hcur,hstep,hlabel,hbounds,hmemn,hmemx⟩:=h
  have hu:UnitWalk b := fun k hk=>hstep k (by omega)
  have hspan:=distance_pair b hu mn mx hmemn hmemx
  have hb0:=hbounds 0 (by omega)
  have hb1:=hbounds 1 (by omega)
  have hs0:=abs_one _ (hstep 0 (by omega))
  have hlo:1≤mx-mn := by change Znth 1 b 0-Znth 0 b 0=1 ∨ Znth 1 b 0-Znth 0 b 0= -1 at hs0;rcases hs0 with hs0|hs0 <;> omega
  let shifted:=b.map (fun x=>x-mn)
  have hnth:∀ k,0≤k ∧ k<Zlength b → Znth k shifted 0=Znth k b 0-mn := fun k hk=>map_nth _ b k hk
  have hedge:∀ k,0≤k ∧ k<Zlength s → edge_lower shifted k=edge_lower b k-mn := by
    intro k hk
    unfold edge_lower
    rw[hnth k (by omega),hnth (k+1) (by omega)]
    omega
  refine ⟨shifted,⟨?_,?_⟩⟩
  · refine ⟨(map_length _ b).trans hlen,⟨hlo,by omega⟩,?_,?_,?_,?_⟩
    · apply Forall.iff_forall_mem.mpr
      intro x hx
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
      obtain ⟨k,hk,he⟩:=member_index b y hy
      have hb:=hbounds k hk;rw[he] at hb;omega
    · intro k hk
      rw[hnth k (by omega),hnth (k+1) (by omega)]
      have he:(Znth (k+1) b 0-mn)-(Znth k b 0-mn)=Znth (k+1) b 0-Znth k b 0 := by omega
      rw[he];exact hstep k hk
    · intro i j hi hj he
      rw[hedge i hi,hedge j hj] at he
      have he':edge_lower b i=edge_lower b j := by omega
      have hi':=hlabel i hi;have hj':=hlabel j hj
      rw[he'] at hi'
      have hiff:Znth i s 0=49 ↔ Znth j s 0=49 := hi'.trans hj'.symm
      rcases hbinary i hi with hi'|hi' <;> rcases hbinary j hj with hj'|hj' <;> omega
    · intro p hp
      obtain ⟨i,hi,he⟩:=walk_covers b hu mn mx (p+mn) hmemn hmemx (by omega)
      have hi':0≤i ∧ i<Zlength s := by omega
      exact ⟨i,hi',by rw[hedge i hi',he];omega⟩
  · exact ⟨EvenB mn,fun k hk=>by rw[hedge k hk,even_sub];exact hlabel k hk⟩
theorem prefix_complete (s : List Int) (i cur mn mx : Int) (hi:i=Zlength s) (hs:1≤Zlength s)
    (hb:∀ k,0≤k ∧ k<Zlength s → Znth k s 0=48 ∨ Znth k s 0=49) (h:FoldPrefixAlternatingState s i cur mn mx) : SpecAlternatingEdges s (mx-mn) := by
  obtain ⟨_,b,hw,hleast⟩:=h
  rw[sublist_self s i hi] at hw hleast
  obtain ⟨shifted,hc⟩:=normalized_candidate s b cur mn mx hs hb hw
  exact ⟨(shifted,mx-mn),⟨hc,fun ⟨candidate,width⟩ hv=>hleast candidate width hv⟩,rfl⟩

theorem land_one_mod (z : Int) : Z.land z 1=z%2 := by
  have h:=Z.land_ones z 1 (by omega)
  change Z.land z 1=Z.modulo z 2 at h
  rw[h];exact Int.fmod_eq_emod_of_nonneg _ (by omega)
theorem parity_step (x i : Int) (h:Z.land x 1=Z.land i 1) : Z.land (x+1) 1=Z.land (i+1) 1 ∧ Z.land (x-1) 1=Z.land (i+1) 1 := by
  simp only[land_one_mod] at h ⊢;omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P081_1965C_folding_strip_lib
