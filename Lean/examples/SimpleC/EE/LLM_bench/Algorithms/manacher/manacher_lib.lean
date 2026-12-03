import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.MaxMin

set_option maxHeartbeats 800000
namespace SimpleC.EE.LLM_bench.Algorithms.manacher.manacher_lib
open AUXLib MaxMinLib

def AlnumCode (z:Int):Prop := (48≤z ∧ z≤57) ∨ (65≤z ∧ z≤90) ∨ (97≤z ∧ z≤122)
def PalindromeSegment (s:List Int) (lo len:Int):Prop :=
  0≤lo ∧ 0≤len ∧ lo+len≤Zlength s ∧
    ∀k,0≤k ∧ k<len → Znth (lo+k) s 0=Znth (lo+len-1-k) s 0
def LongestPalindromeResult (s out:List Int) (ret:Int):Prop :=
  ret=Zlength out ∧ ∃lo,out=sublist lo (lo+ret) s ∧ PalindromeSegment s lo ret ∧
    max_value_of_subset (·≤·) (fun c:Int×Int=>PalindromeSegment s c.1 c.2) Prod.snd ret
def ManacherTransformedPrefix (s s2:List Int) (i:Int):Prop :=
  Znth 0 s2 0=36 ∧ ∀k,0≤k ∧ k<i → Znth (2*k+1) s2 0=35 ∧ Znth (2*k+2) s2 0=Znth k s 0
def ManacherTransformedString (s s2:List Int) (len:Int):Prop :=
  len=2*Zlength s+2 ∧ Zlength s2=len+1 ∧ Znth 0 s2 0=36 ∧ Znth (len-1) s2 0=35 ∧ Znth len s2 0=0 ∧
    Forall (fun ch=>ch≠36) (sublist 1 len s2) ∧
    (∀k,0≤k ∧ k<Zlength s → Znth (2*k+1) s2 0=35 ∧ Znth (2*k+2) s2 0=Znth k s 0) ∧
    Forall (fun ch=>ch≠0) (sublist 0 len s2)
def CenterRadiusPalindrome (s2:List Int) (len center radius:Int):Prop :=
  (1≤center ∧ center<len) ∧ 1≤radius ∧ 0≤center-(radius-1) ∧ center+(radius-1)<len ∧
    ∀d,0≤d ∧ d<radius → Znth (center-d) s2 0=Znth (center+d) s2 0
def CenterRadiusMaximal (s2:List Int) (len center radius:Int):Prop :=
  max_value_of_subset (·≤·) (CenterRadiusPalindrome s2 len center) (fun r=>r) radius
def RadiusTablePrefix (s2:List Int) (len:Int) (p:List Int) (upto:Int):Prop :=
  ∀k,1≤k ∧ k<upto → CenterRadiusMaximal s2 len k (Znth k p 0)
def CurrentRightmostWindow (s2:List Int) (len id limit:Int):Prop :=
  id<limit → CenterRadiusPalindrome s2 len id (limit-id)
def BestRadiusPrefix (s2:List Int) (len:Int) (p:List Int) (upto maxId maxLen:Int):Prop :=
  (maxLen=0 ∨ CenterRadiusPalindrome s2 len maxId (maxLen+1)) ∧
    max_value_of_subset (·≤·) (fun v=>v=0 ∨ ∃k,(1≤k ∧ k<upto) ∧ v=Znth k p 0-1) (fun v=>v) maxLen ∧
    (maxLen=0 ∨ ∃k,(1≤k ∧ k<upto) ∧ k=maxId ∧ Znth k p 0-1=maxLen)
def ManacherLoopState (s s2:List Int) (len:Int) (p:List Int) (i id limit maxId maxLen:Int):Prop :=
  ManacherTransformedString s s2 len ∧ RadiusTablePrefix s2 len p i ∧
    CurrentRightmostWindow s2 len id limit ∧ BestRadiusPrefix s2 len p i maxId maxLen
def ExpansionLoopState (s s2:List Int) (len:Int) (p:List Int) (i r id limit maxId maxLen:Int):Prop :=
  ManacherLoopState s s2 len (sublist 0 i p) i id limit maxId maxLen ∧
    Znth i p 0=r ∧ CenterRadiusPalindrome s2 len i r
def NonHashChars (xs:List Int):List Int := xs.filter (fun z=>z != 35)
def OutputCopyPrefix (s2 out:List Int) (start cur j:Int):Prop :=
  out=NonHashChars (sublist start cur s2) ∧ j=Zlength out

theorem forall_sublist (P:Int→Prop) (xs:List Int) (lo hi:Int) (hlo:0≤lo ∧ lo≤hi) (hhi:hi≤Zlength xs):
    Forall P (sublist lo hi xs) ↔ ∀k,lo≤k ∧ k<hi → P (Znth k xs 0):=by
  have hlen:Zlength (sublist lo hi xs)=hi-lo:=ListLib.Zlength_sublist lo hi xs hlo hhi
  rw[Forall_Znth P 0,hlen]
  constructor
  · intro h k hk
    have hh:=h (k-lo) (by omega)
    rw[Znth_sublist 0 lo (k-lo) hi xs hlo.1 (by omega),Int.sub_add_cancel] at hh
    exact hh
  · intro h k hk
    rw[Znth_sublist 0 lo k hi xs hlo.1 (by omega)]
    exact h (k+lo) (by omega)
theorem transformed_iff (s s2:List Int) (len:Int):ManacherTransformedString s s2 len ↔
    len=2*Zlength s+2 ∧ Zlength s2=len+1 ∧ Znth 0 s2 0=36 ∧ Znth (len-1) s2 0=35 ∧ Znth len s2 0=0 ∧
    (∀k,0<k ∧ k<len → Znth k s2 0≠36) ∧
    (∀k,0≤k ∧ k<Zlength s → Znth (2*k+1) s2 0=35 ∧ Znth (2*k+2) s2 0=Znth k s 0) ∧
    (∀k,0≤k ∧ k<len → Znth k s2 0≠0):=by
  have hn:=Zlength_nonneg s
  constructor
  · rintro ⟨hlen,hs2,h0,hh,hend,h36,hchars,hzero⟩
    refine ⟨hlen,hs2,h0,hh,hend,?_,hchars,?_⟩
    · intro k hk;exact (forall_sublist _ s2 1 len (by omega) (by omega)).mp h36 k (by omega)
    · exact (forall_sublist _ s2 0 len (by omega) (by omega)).mp hzero
  · rintro ⟨hlen,hs2,h0,hh,hend,h36,hchars,hzero⟩
    refine ⟨hlen,hs2,h0,hh,hend,?_,hchars,?_⟩
    · apply (forall_sublist _ s2 1 len (by omega) (by omega)).mpr
      intro k hk;exact h36 k (by omega)
    · exact (forall_sublist _ s2 0 len (by omega) (by omega)).mpr hzero
theorem radius_shrink (s2:List Int) (len c r r':Int) (h:CenterRadiusPalindrome s2 len c r) (hr:1≤r' ∧ r'≤r):
    CenterRadiusPalindrome s2 len c r':=by
  obtain ⟨hc,hr0,hl,hu,hs⟩:=h
  exact ⟨hc,by omega,by omega,by omega,fun d hd=>hs d (by omega)⟩
theorem radius_extend (s2:List Int) (len c r:Int) (h:CenterRadiusPalindrome s2 len c r)
    (hl:0≤c-r) (hu:c+r<len) (he:Znth (c-r) s2 0=Znth (c+r) s2 0):CenterRadiusPalindrome s2 len c (r+1):=by
  obtain ⟨hc,hr,hleft,hright,hsym⟩:=h
  refine ⟨hc,by omega,by omega,by omega,?_⟩
  intro d hd
  by_cases hd':d<r
  · exact hsym d (by omega)
  · have hh:d=r:=by omega
    simpa only[hh] using he
theorem radius_maximal_iff (s2:List Int) (len c r:Int):CenterRadiusMaximal s2 len c r ↔
    CenterRadiusPalindrome s2 len c r ∧ (c-r<0 ∨ len≤c+r ∨ Znth (c-r) s2 0≠Znth (c+r) s2 0):=by
  unfold CenterRadiusMaximal max_value_of_subset max_object_of_subset
  dsimp only
  constructor
  · rintro ⟨v,⟨hpal,hmax⟩,he⟩
    subst v
    refine ⟨hpal,?_⟩
    by_cases hl:c-r<0
    · exact Or.inl hl
    by_cases hu:len≤c+r
    · exact Or.inr (Or.inl hu)
    refine Or.inr (Or.inr ?_)
    intro heq
    have hh:=hmax (r+1) (radius_extend s2 len c r hpal (by omega) (by omega) heq)
    omega
  · rintro ⟨hpal,hstop⟩
    refine ⟨r,⟨hpal,?_⟩,rfl⟩
    intro r' hp
    obtain ⟨hc,hr,hl,hu,hsym⟩:=hp
    by_contra hle
    have he:=hsym r (by have:=hpal.2.1;omega)
    rcases hstop with h|h|h
    · omega
    · omega
    · exact h he
theorem best_prefix_iff (s2:List Int) (len:Int) (p:List Int) (upto maxId maxLen:Int):
    BestRadiusPrefix s2 len p upto maxId maxLen ↔
      (maxLen=0 ∨ CenterRadiusPalindrome s2 len maxId (maxLen+1)) ∧
      (∀k,1≤k ∧ k<upto → Znth k p 0-1≤maxLen) ∧
      (maxLen=0 ∨ ∃k,(1≤k ∧ k<upto) ∧ k=maxId ∧ Znth k p 0-1=maxLen):=by
  constructor
  · rintro ⟨hp,⟨v,⟨hv,hm⟩,he⟩,ha⟩
    dsimp only at hm he
    subst v
    exact ⟨hp,fun k hk=>hm _ (Or.inr ⟨k,hk,rfl⟩),ha⟩
  · rintro ⟨hp,hm,ha⟩
    refine ⟨hp,⟨maxLen,⟨?_,?_⟩,rfl⟩,ha⟩
    · rcases ha with h|⟨k,hk,he,hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨k,hk,hv.symm⟩
    · intro v hv
      change v≤maxLen
      rcases hv with he|⟨k,hk,he⟩
      · rcases hp with hh|hh
        · omega
        · have:=hh.2.1;omega
      · rw[he];exact hm k hk
theorem mirror_transfer (s2:List Int) (len id limit i mirror r:Int)
    (hm:mirror=2*id-i) (hi:id<i) (hw:CenterRadiusPalindrome s2 len id (limit-id))
    (hmir:CenterRadiusPalindrome s2 len mirror r) (hr:1≤r ∧ r≤limit-i):CenterRadiusPalindrome s2 len i r:=by
  obtain ⟨hid,hwr,hwl,hwu,hws⟩:=hw
  obtain ⟨hmc,hmr,hml,hmu,hms⟩:=hmir
  refine ⟨⟨by omega,by omega⟩,by omega,by omega,by omega,?_⟩
  intro d hd
  have hleft:Znth (i-d) s2 0=Znth (mirror+d) s2 0:=by
    by_cases hdi:d≤i-id
    · have hh:=hws (i-id-d) (by omega)
      have h1:id-(i-id-d)=mirror+d:=by omega
      have h2:id+(i-id-d)=i-d:=by omega
      simpa only[h1,h2] using hh.symm
    · have hh:=hws (id-i+d) (by omega)
      have h1:id-(id-i+d)=i-d:=by omega
      have h2:id+(id-i+d)=mirror+d:=by omega
      simpa only[h1,h2] using hh
  have hright:Znth (mirror-d) s2 0=Znth (i+d) s2 0:=by
    have hh:=hws (i-id+d) (by omega)
    have h1:id-(i-id+d)=mirror-d:=by omega
    have h2:id+(i-id+d)=i+d:=by omega
    simpa only[h1,h2] using hh
  exact hleft.trans ((hms d hd).symm.trans hright)
theorem radius_bound (s2:List Int) (len c r n:Int) (hp:CenterRadiusPalindrome s2 len c (r+1))
    (hl:len=2*n+2):r≤n:=by
  obtain ⟨hc,hr,hleft,hright,hsym⟩:=hp;omega
theorem best_bound (s2:List Int) (len:Int) (p:List Int) (upto maxId maxLen n:Int)
    (hb:BestRadiusPrefix s2 len p upto maxId maxLen) (hl:len=2*n+2) (hn:0≤n):maxLen≤n:=by
  rcases hb.1 with h|h
  · omega
  · exact radius_bound s2 len maxId maxLen n h hl

theorem mirror_positive (s s2:List Int) (len id limit i mirror:Int)
    (ht:ManacherTransformedString s s2 len) (hm:mirror=2*id-i) (hi:1≤i ∧ i<len) (hmir:0≤mirror)
    (hlimit:i<limit ∧ limit≤len) (hp:CenterRadiusPalindrome s2 len id (limit-id)):0<mirror:=by
  obtain ⟨hlen,hs2,h0,hh,hend,h36,hchars,hzero⟩:= (transformed_iff s s2 len).mp ht
  by_contra hnot
  have hz:mirror=0:=by omega
  have he:=hp.2.2.2.2 id (by omega)
  have hpos:id+id=i:=by omega
  rw[Int.sub_self,hpos,h0] at he
  exact h36 i (by omega) he.symm
theorem mirror_inside (s2:List Int) (len id limit i mirror r:Int)
    (hm:mirror=2*id-i) (hi:1≤i ∧ i<len) (hmpos:0≤mirror ∧ mirror<i)
    (hlim:i<limit ∧ limit≤len) (hw:CenterRadiusPalindrome s2 len id (limit-id))
    (hmir:CenterRadiusPalindrome s2 len mirror r) (hr:1≤r ∧ r<limit-i):
    (1≤i ∧ i<len) ∧ 1≤r ∧ 0≤i-r ∧ i+r≤len ∧ CenterRadiusPalindrome s2 len i r ∧
      (Znth (i-r) s2 0=Znth (i+r) s2 0 → i+r<len ∧ 0<i-r):=by
  have hp:=mirror_transfer s2 len id limit i mirror r hm (by omega) hw hmir (by omega)
  have hleft:=hw.2.2.1
  exact ⟨hi,by omega,by omega,by omega,hp,fun _=>⟨by omega,by omega⟩⟩
theorem mirror_at_limit (s s2:List Int) (len id limit i mirror r:Int)
    (ht:ManacherTransformedString s s2 len) (hm:mirror=2*id-i) (hi:1≤i ∧ i<len)
    (hmpos:0≤mirror ∧ mirror<i) (hlim:i<limit ∧ limit≤len)
    (hw:CenterRadiusPalindrome s2 len id (limit-id)) (hmir:CenterRadiusPalindrome s2 len mirror r)
    (hr:limit-i≤r):
    (1≤i ∧ i<len) ∧ 1≤limit-i ∧ 0≤i-(limit-i) ∧ i+(limit-i)≤len ∧
      CenterRadiusPalindrome s2 len i (limit-i) ∧
      (Znth (i-(limit-i)) s2 0=Znth (i+(limit-i)) s2 0 → i+(limit-i)<len ∧ 0<i-(limit-i)):=by
  have hp:=mirror_transfer s2 len id limit i mirror (limit-i) hm (by omega) hw
    (radius_shrink s2 len mirror r (limit-i) hmir (by omega)) (by omega)
  have hleft:=hw.2.2.1
  obtain ⟨hlen,hs2,h0,hh,hend,h36,hchars,hzero⟩:=(transformed_iff s s2 len).mp ht
  refine ⟨hi,by omega,by omega,by omega,hp,?_⟩
  intro he
  have hu:i+(limit-i)<len:=by
    by_contra hn
    have hc:i+(limit-i)=len:=by omega
    rw[hc,hend] at he
    exact hzero (i-(limit-i)) (by omega) he
  refine ⟨hu,?_⟩
  by_contra hn
  have hc:i-(limit-i)=0:=by omega
  rw[hc,h0] at he
  exact h36 (i+(limit-i)) (by omega) he.symm
theorem nth_sublist_zero (i hi:Int) (l:List Int) (h:0≤i ∧ i<hi):Znth i (sublist 0 hi l) 0=Znth i l 0:=
  ListLib.Znth_sublist0 0 i hi l h
theorem table_extend (s2:List Int) (len:Int) (p:List Int) (i r:Int)
    (ht:RadiusTablePrefix s2 len (sublist 0 i p) i) (hc:CenterRadiusMaximal s2 len i r)
    (he:Znth i p 0=r):RadiusTablePrefix s2 len p (i+1):=by
  intro k hk
  by_cases hki:k<i
  · have hh:=ht k (by omega)
    rwa[nth_sublist_zero k i p (by omega)] at hh
  · have hki:k=i:=by omega
    simpa only[hki,he] using hc
theorem best_keep (s2:List Int) (len:Int) (p:List Int) (i r maxId maxLen:Int)
    (hb:BestRadiusPrefix s2 len (sublist 0 i p) i maxId maxLen) (he:Znth i p 0=r) (hr:r-1≤maxLen):
    BestRadiusPrefix s2 len p (i+1) maxId maxLen:=by
  obtain ⟨hp,hm,ha⟩:=(best_prefix_iff s2 len (sublist 0 i p) i maxId maxLen).mp hb
  apply (best_prefix_iff s2 len p (i+1) maxId maxLen).mpr
  refine ⟨hp,?_,?_⟩
  · intro k hk
    by_cases hki:k<i
    · have hh:=hm k (by omega);rwa[nth_sublist_zero k i p (by omega)] at hh
    · have hki:k=i:=by omega
      simpa only[hki,he] using hr
  · rcases ha with h|⟨k,hk,hid,hval⟩
    · exact Or.inl h
    · refine Or.inr ⟨k,by omega,hid,?_⟩
      rwa[nth_sublist_zero k i p (by omega)] at hval
theorem best_update (s2:List Int) (len:Int) (p:List Int) (i r maxId maxLen:Int)
    (hb:BestRadiusPrefix s2 len (sublist 0 i p) i maxId maxLen) (hp:CenterRadiusPalindrome s2 len i r)
    (he:Znth i p 0=r) (hi:1≤i) (hr:maxLen<r-1):BestRadiusPrefix s2 len p (i+1) i (r-1):=by
  obtain ⟨_,hm,_⟩:=(best_prefix_iff s2 len (sublist 0 i p) i maxId maxLen).mp hb
  apply (best_prefix_iff s2 len p (i+1) i (r-1)).mpr
  refine ⟨Or.inr (by simpa only[Int.sub_add_cancel] using hp),?_,Or.inr ⟨i,by omega,rfl,by rw[he]⟩⟩
  intro k hk
  by_cases hki:k<i
  · have hh:=hm k (by omega);rw[nth_sublist_zero k i p (by omega)] at hh;omega
  · have hki:k=i:=by omega
    rw[hki,he]
theorem loop_step (s s2:List Int) (len:Int) (p:List Int) (i r id limit maxId maxLen:Int)
    (hs:ManacherLoopState s s2 len (sublist 0 i p) i id limit maxId maxLen)
    (hp:CenterRadiusPalindrome s2 len i r) (hne:Znth (i+r) s2 0≠Znth (i-r) s2 0)
    (he:Znth i p 0=r) (hi:1≤i):
    ManacherLoopState s s2 len p (i+1)
      (if limit<i+r then i else id) (if limit<i+r then i+r else limit)
      (if maxLen<r-1 then i else maxId) (if maxLen<r-1 then r-1 else maxLen):=by
  obtain ⟨ht,htable,hwindow,hbest⟩:=hs
  have hmax:CenterRadiusMaximal s2 len i r:=
    (radius_maximal_iff s2 len i r).mpr ⟨hp,Or.inr (Or.inr (Ne.symm hne))⟩
  have hb:BestRadiusPrefix s2 len p (i+1) (if maxLen<r-1 then i else maxId) (if maxLen<r-1 then r-1 else maxLen):=by
    by_cases h:maxLen<r-1
    · rw[if_pos h,if_pos h];exact best_update s2 len p i r maxId maxLen hbest hp he hi h
    · rw[if_neg h,if_neg h];exact best_keep s2 len p i r maxId maxLen hbest he (by omega)
  refine ⟨ht,table_extend s2 len p i r htable hmax he,?_,hb⟩
  by_cases h:limit<i+r
  · rw[if_pos h,if_pos h]
    intro _
    rw[show i+r-i=r by omega]
    exact hp
  · rw[if_neg h,if_neg h];exact hwindow

theorem nth_append_left (l r:List Int) (i:Int) (hi:0≤i ∧ i<Zlength l):
    Znth i (l++r) 0=Znth i l 0:=ListLib.app_Znth1 0 l r i hi
theorem nth_append_last (l:List Int) (x:Int):Znth (Zlength l) (l++[x]) 0=x:=by
  simp only[Znth,Zlength,Int.ofNat_eq_coe,Int.toNat_natCast,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_refl l.length),Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
theorem prefix_append (s s2:List Int) (i:Int) (hp:ManacherTransformedPrefix s s2 i)
    (hl:Zlength s2=2*i+1) (hi:0≤i ∧ i<Zlength s):
    ManacherTransformedPrefix s ((s2++[35])++[Znth i s 0]) (i+1):=by
  have hlen:Zlength (s2++[35])=2*i+2:=by rw[Zlength_app,Zlength_cons,Zlength_nil,hl];omega
  refine ⟨?_,?_⟩
  · rw[nth_append_left _ _ 0 (by omega),nth_append_left _ _ 0 (by omega)];exact hp.1
  · intro k hk
    by_cases hki:k<i
    · have hh:=hp.2 k (by omega)
      rw[nth_append_left _ _ (2*k+1) (by omega),nth_append_left _ _ (2*k+1) (by omega),
        nth_append_left _ _ (2*k+2) (by omega),nth_append_left _ _ (2*k+2) (by omega)]
      exact hh
    · have hki:k=i:=by omega
      subst k
      constructor
      · rw[nth_append_left _ _ (2*i+1) (by omega),←hl,nth_append_last]
      · rw[←hlen,nth_append_last]
theorem prefix_entry (s s2:List Int) (i j:Int) (hp:ManacherTransformedPrefix s s2 i)
    (hl:Zlength s2=2*i+1) (hj:0<j ∧ j<Zlength s2):
    Znth j s2 0=35 ∨ ∃k,0≤k ∧ k<i ∧ Znth j s2 0=Znth k s 0:=by
  have hmod:=Int.emod_nonneg j (by omega : (2:Int)≠0)
  have hmodlt:=Int.emod_lt_of_pos j (by omega : (0:Int)<2)
  by_cases hodd:j%2=1
  · have he:j=2*(j/2)+1:=by omega
    have hk:0≤j/2 ∧ j/2<i:=by omega
    exact Or.inl (by simpa only[←he] using (hp.2 (j/2) hk).1)
  · have he:j=2*(j/2-1)+2:=by omega
    have hk:0≤j/2-1 ∧ j/2-1<i:=by omega
    exact Or.inr ⟨j/2-1,hk.1,hk.2,by simpa only[←he] using (hp.2 (j/2-1) hk).2⟩
theorem prefix_close (s s2:List Int) (i:Int) (hal:Forall AlnumCode s) (hi:Zlength s=i)
    (hp:ManacherTransformedPrefix s s2 i) (hl:Zlength s2=2*i+1):
    ManacherTransformedString s ((s2++[35])++[0]) (2*i+2):=by
  have hi0:0≤i:=by rw[←hi];exact Zlength_nonneg s
  have hlen:Zlength (s2++[35])=2*i+2:=by rw[Zlength_app,Zlength_cons,Zlength_nil,hl];omega
  have hfull:Zlength ((s2++[35])++[0])=2*i+3:=by rw[Zlength_app,Zlength_cons,Zlength_nil,hlen];omega
  have hstart:Znth 0 ((s2++[35])++[0]) 0=36:=by
    rw[nth_append_left _ _ 0 (by omega),nth_append_left _ _ 0 (by omega)];exact hp.1
  have hhash:Znth (2*i+1) ((s2++[35])++[0]) 0=35:=by
    rw[nth_append_left _ _ (2*i+1) (by omega),←hl,nth_append_last]
  have hinner:∀j,0<j ∧ j<2*i+2 →
      Znth j ((s2++[35])++[0]) 0=35 ∨ ∃k,0≤k ∧ k<i ∧ Znth j ((s2++[35])++[0]) 0=Znth k s 0:=by
    intro j hj
    by_cases he:j=2*i+1
    · exact Or.inl (by simpa only[he] using hhash)
    · rw[nth_append_left _ _ j (by omega),nth_append_left _ _ j (by omega)]
      exact prefix_entry s s2 i j hp hl (by omega)
  have havoid:∀j,0<j ∧ j<2*i+2 → Znth j ((s2++[35])++[0]) 0≠36 ∧ Znth j ((s2++[35])++[0]) 0≠0:=by
    intro j hj
    rcases hinner j hj with he|⟨k,hk0,hki,he⟩
    · rw[he];omega
    · have ha:AlnumCode (Znth k s 0):=(Forall_Znth AlnumCode 0 s).mp hal k (by omega)
      rw[he]
      rcases ha with h|h|h <;> omega
  apply (transformed_iff s _ (2*i+2)).mpr
  refine ⟨by omega,by omega,hstart,?_,?_,?_,?_,?_⟩
  · simpa only[show 2*i+2-1=2*i+1 by omega] using hhash
  · rw[←hlen,nth_append_last]
  · intro j hj;exact (havoid j hj).1
  · intro k hk
    rw[nth_append_left _ _ (2*k+1) (by omega),nth_append_left _ _ (2*k+1) (by omega),
      nth_append_left _ _ (2*k+2) (by omega),nth_append_left _ _ (2*k+2) (by omega)]
    exact hp.2 k (by omega)
  · intro j hj
    by_cases hz:j=0
    · rw[hz,hstart];omega
    · exact (havoid j (by omega)).2

theorem odd_slot (s s2:List Int) (len q:Int) (ht:ManacherTransformedString s s2 len)
    (hq:0≤2*q+1 ∧ 2*q+1<len):Znth (2*q+1) s2 0=35:=by
  obtain ⟨hlen,hs2,h0,hh,hend,h36,hchars,hzero⟩:=(transformed_iff s s2 len).mp ht
  by_cases hq':q<Zlength s
  · exact (hchars q (by omega)).1
  · have he:2*q+1=len-1:=by omega
    simpa only[he] using hh
theorem even_slot (s s2:List Int) (len q:Int) (ht:ManacherTransformedString s s2 len)
    (hq:1≤q ∧ q≤Zlength s):Znth (2*q) s2 0=Znth (q-1) s 0:=by
  have hh:=ht.2.2.2.2.2.2.1 (q-1) (by omega)
  simpa only[show 2*(q-1)+2=2*q by omega] using hh.2
theorem alnum_not_hash (s:List Int) (hal:Forall AlnumCode s) (i:Int) (hi:0≤i ∧ i<Zlength s):Znth i s 0≠35:=by
  have hh:=(Forall_Znth AlnumCode 0 s).mp hal i hi
  rcases hh with h|h|h <;> omega
theorem sublist_head (xs:List Int) (lo hi:Int) (hlo:0≤lo ∧ lo<hi) (hhi:hi≤Zlength xs):
    sublist lo hi xs=Znth lo xs 0::sublist (lo+1) hi xs:=by
  rw[sublist_split lo hi (lo+1) xs (by omega) (by omega),sublist_single 0 lo xs (by omega)]
  rfl
theorem nonhash_window_nat (s s2:List Int) (len:Int) (hal:Forall AlnumCode s) (ht:ManacherTransformedString s s2 len)
    (m:Nat):∀q:Int,0≤q → q+(m:Int)≤Zlength s →
    NonHashChars (sublist (2*q+1) (2*(q+(m:Int))+2) s2)=sublist q (q+(m:Int)) s:=by
  induction m with
  | zero =>
    intro q hq hr
    have hlen:=ht.1
    have hslen:=ht.2.1
    have hh:=odd_slot s s2 len q ht (by omega)
    rw[show 2*(q+(0:Nat))+2=2*q+1+1 by omega,sublist_single 0 (2*q+1) s2 (by omega),
      show q+(0:Nat)=q by omega,Zsublist_nil s q q (le_refl _)]
    simp only[NonHashChars,List.filter_cons,hh];rfl
  | succ m ih =>
    intro q hq hr
    have hlen:=ht.1
    have hslen:=ht.2.1
    have hh:=odd_slot s s2 len q ht (by omega)
    have hc:=even_slot s s2 len (q+1) ht (by omega)
    simp only[Int.add_sub_cancel] at hc
    have ha:=alnum_not_hash s hal q (by omega)
    have hnext:=ih (q+1) (by omega) (by omega)
    rw[sublist_head s2 (2*q+1) (2*(q+((m+1:Nat):Int))+2) (by omega) (by omega)]
    rw[sublist_head s2 (2*q+1+1) (2*(q+((m+1:Nat):Int))+2) (by omega) (by omega)]
    have hchar:Znth (2*q+1+1) s2 0=Znth q s 0:=by simpa only[show 2*(q+1)=2*q+1+1 by omega] using hc
    have hstart:2*q+1+1+1=2*(q+1)+1:=by omega
    have hend:2*(q+((m+1:Nat):Int))+2=2*(q+1+(m:Int))+2:=by omega
    have horig:q+((m+1:Nat):Int)=q+1+(m:Int):=by omega
    change (Znth (2*q+1) s2 0::Znth (2*q+1+1) s2 0::sublist (2*q+1+1+1) _ s2).filter (fun z=>z != 35)=_
    rw[hh,hchar,hstart,hend]
    simp only[List.filter_cons,show ((35:Int) != 35)=false from rfl,show (Znth q s 0 != 35)=true from by simp only[bne_iff_ne];exact ha,ite_false,ite_true]
    change Znth q s 0::NonHashChars (sublist (2*(q+1)+1) (2*(q+1+(m:Int))+2) s2)=_
    rw[hnext,sublist_head s q (q+((m+1:Nat):Int)) (by omega) hr,horig]
theorem nonhash_window (s s2:List Int) (len q m:Int) (hal:Forall AlnumCode s) (ht:ManacherTransformedString s s2 len)
    (hq:0≤q) (hm:0≤m) (hr:q+m≤Zlength s):
    NonHashChars (sublist (2*q+1) (2*(q+m)+2) s2)=sublist q (q+m) s:=by
  simpa only[Int.toNat_of_nonneg hm] using nonhash_window_nat s s2 len hal ht m.toNat q hq (by omega)
theorem segment_to_radius (s s2:List Int) (len lo plen:Int) (ht:ManacherTransformedString s s2 len)
    (hp:PalindromeSegment s lo plen):CenterRadiusPalindrome s2 len (2*lo+plen+1) (plen+1):=by
  obtain ⟨hlo,hplen,hrange,hsym⟩:=hp
  have hlen:=ht.1
  refine ⟨⟨by omega,by omega⟩,by omega,by omega,by omega,?_⟩
  intro d hd
  let l:=2*lo+plen+1-d
  let r:=2*lo+plen+1+d
  have hl:1≤l ∧ l<len:=by dsimp[l];omega
  have hr:1≤r ∧ r<len:=by dsimp[r];omega
  have hdelta:r=l+2*d:=by dsimp[l,r];omega
  have hmodl:=Int.emod_nonneg l (by omega : (2:Int)≠0)
  have hmodlu:=Int.emod_lt_of_pos l (by omega : (0:Int)<2)
  have hmodr:=Int.emod_nonneg r (by omega : (2:Int)≠0)
  have hmodru:=Int.emod_lt_of_pos r (by omega : (0:Int)<2)
  change Znth l s2 0=Znth r s2 0
  by_cases hodd:l%2=1
  · have el:l=2*(l/2)+1:=by omega
    have er:r=2*(r/2)+1:=by omega
    rw[el,er,odd_slot s s2 len (l/2) ht (by omega),odd_slot s s2 len (r/2) ht (by omega)]
  · have el:l=2*(l/2):=by omega
    have er:r=2*(r/2):=by omega
    rw[el,er,even_slot s s2 len (l/2) ht (by omega),even_slot s s2 len (r/2) ht (by omega)]
    have hk:0≤l/2-1-lo ∧ l/2-1-lo<plen:=by dsimp[l] at el;omega
    have he:=hsym (l/2-1-lo) hk
    have he1:lo+(l/2-1-lo)=l/2-1:=by omega
    have he2:lo+plen-1-(l/2-1-lo)=r/2-1:=by dsimp[l,r] at el er;omega
    simpa only[he1,he2] using he

theorem radius_dominates (s2:List Int) (len c r r':Int) (hm:CenterRadiusMaximal s2 len c r)
    (hp:CenterRadiusPalindrome s2 len c r'):r'≤r:=by
  obtain ⟨v,⟨hv,hmax⟩,he⟩:=hm
  dsimp only at he hmax
  subst v
  exact hmax r' hp
theorem final_selected (s s2:List Int) (len:Int) (p:List Int) (id limit maxId maxLen:Int)
    (hn:1≤Zlength s) (hs:ManacherLoopState s s2 len p len id limit maxId maxLen):
    1≤maxLen ∧ CenterRadiusMaximal s2 len maxId (maxLen+1) ∧ 0≤maxId-maxLen ∧ maxId+maxLen<len:=by
  obtain ⟨ht,htable,hw,hbest⟩:=hs
  have hlen:=ht.1
  obtain ⟨hpal,hupper,hatt⟩:=(best_prefix_iff s2 len p len maxId maxLen).mp hbest
  have hc:CenterRadiusPalindrome s2 len 2 2:=by
    refine ⟨⟨by omega,by omega⟩,by omega,by omega,by omega,?_⟩
    intro d hd
    have he:d=0 ∨ d=1:=by omega
    rcases he with rfl|rfl
    · rfl
    · have hl:=odd_slot s s2 len 0 ht (by omega)
      have hr:=odd_slot s s2 len 1 ht (by omega)
      change Znth 1 s2 0=Znth 3 s2 0
      exact hl.trans hr.symm
  have hr:=radius_dominates s2 len 2 (Znth 2 p 0) 2 (htable 2 (by omega)) hc
  have hu:=hupper 2 (by omega)
  have hpos:1≤maxLen:=by omega
  rcases hpal with hzero|hpal
  · omega
  rcases hatt with hzero|⟨k,hk,hid,hval⟩
  · omega
  have hmax:=htable k hk
  have hrad:Znth k p 0=maxLen+1:=by omega
  rw[hrad,hid] at hmax
  have hl:=hpal.2.2.1
  have hu':=hpal.2.2.2.1
  exact ⟨hpos,hmax,by omega,by omega⟩
theorem selected_start_odd (s s2:List Int) (len:Int) (p:List Int) (id limit maxId maxLen:Int)
    (hn:1≤Zlength s) (hs:ManacherLoopState s s2 len p len id limit maxId maxLen):
    ∃q,maxId-maxLen=2*q+1:=by
  obtain ⟨hpos,hmax,hl,hu⟩:=final_selected s s2 len p id limit maxId maxLen hn hs
  obtain ⟨hp,hstop⟩:=(radius_maximal_iff s2 len maxId (maxLen+1)).mp hmax
  have ht:=hs.1
  obtain ⟨hlen,hs2,h0,hh,hend,h36,hchars,hzero⟩:=(transformed_iff s s2 len).mp ht
  have hsym:=hp.2.2.2.2 maxLen (by omega)
  have hmod:=Int.emod_nonneg (maxId-maxLen) (by omega : (2:Int)≠0)
  have hmodlt:=Int.emod_lt_of_pos (maxId-maxLen) (by omega : (0:Int)<2)
  by_cases hodd:(maxId-maxLen)%2=1
  · exact ⟨(maxId-maxLen)/2,by omega⟩
  have he:maxId-maxLen=2*((maxId-maxLen)/2):=by omega
  have hstart:0<maxId-maxLen:=by
    by_contra hnot
    have hz:maxId-maxLen=0:=by omega
    rw[hz,h0] at hsym
    exact h36 (maxId+maxLen) (by omega) hsym.symm
  have hrange:maxId+maxLen+1<len:=by omega
  have heleft:maxId-(maxLen+1)=2*((maxId-maxLen)/2-1)+1:=by omega
  have heright:maxId+(maxLen+1)=2*((maxId-maxLen)/2+maxLen)+1:=by omega
  have hleft:=odd_slot s s2 len ((maxId-maxLen)/2-1) ht (by omega)
  have hright:=odd_slot s s2 len ((maxId-maxLen)/2+maxLen) ht (by omega)
  rcases hstop with h|h|h
  · omega
  · omega
  · exact False.elim (h (by rw[heleft,heright,hleft,hright]))
theorem radius_to_segment (s s2:List Int) (len lo plen:Int) (ht:ManacherTransformedString s s2 len)
    (hlo:0≤lo) (hplen:0≤plen) (hrange:lo+plen≤Zlength s)
    (hp:CenterRadiusPalindrome s2 len (2*lo+plen+1) (plen+1)):PalindromeSegment s lo plen:=by
  refine ⟨hlo,hplen,hrange,?_⟩
  intro k hk
  have hl:=even_slot s s2 len (lo+k+1) ht (by omega)
  have hr:=even_slot s s2 len (lo+plen-k) ht (by omega)
  simp only[Int.add_sub_cancel] at hl
  have hrindex:lo+plen-k-1=lo+plen-1-k:=by omega
  rw[hrindex] at hr
  rw[←hl,←hr]
  by_cases hd:0≤plen-1-2*k
  · have hh:=hp.2.2.2.2 (plen-1-2*k) (by omega)
    have he1:2*lo+plen+1-(plen-1-2*k)=2*(lo+k+1):=by omega
    have he2:2*lo+plen+1+(plen-1-2*k)=2*(lo+plen-k):=by omega
    simpa only[he1,he2] using hh
  · have hh:=hp.2.2.2.2 (-(plen-1-2*k)) (by omega)
    have he1:2*lo+plen+1-(-(plen-1-2*k))=2*(lo+plen-k):=by omega
    have he2:2*lo+plen+1+(-(plen-1-2*k))=2*(lo+k+1):=by omega
    simpa only[he1,he2] using hh.symm
theorem final_result (s s2:List Int) (len:Int) (p:List Int) (id limit maxId maxLen:Int) (out:List Int)
    (hal:Forall AlnumCode s) (hn:1≤Zlength s) (hs:ManacherLoopState s s2 len p len id limit maxId maxLen)
    (hout:OutputCopyPrefix s2 out (maxId-maxLen) (maxId+maxLen+1) maxLen):LongestPalindromeResult s out maxLen:=by
  obtain ⟨q,hq⟩:=selected_start_odd s s2 len p id limit maxId maxLen hn hs
  obtain ⟨hpos,hmax,hleft,hright⟩:=final_selected s s2 len p id limit maxId maxLen hn hs
  have hlen:=hs.1.1
  have hq0:0≤q:=by omega
  have hrange:q+maxLen≤Zlength s:=by omega
  have heout:out=sublist q (q+maxLen) s:=by
    rw[hout.1,hq,show maxId+maxLen+1=2*(q+maxLen)+2 by omega]
    exact nonhash_window s s2 len q maxLen hal hs.1 hq0 (by omega) hrange
  have hp:PalindromeSegment s q maxLen:=by
    have hpal:=((radius_maximal_iff s2 len maxId (maxLen+1)).mp hmax).1
    rw[show maxId=2*q+maxLen+1 by omega] at hpal
    exact radius_to_segment s s2 len q maxLen hs.1 hq0 (by omega) hrange hpal
  refine ⟨hout.2,q,heout,hp,⟨(q,maxLen),⟨hp,?_⟩,rfl⟩⟩
  rintro ⟨lo,plen⟩ hseg
  change PalindromeSegment s lo plen at hseg
  change plen≤maxLen
  have hpal:=segment_to_radius s s2 len lo plen hs.1 hseg
  have hc:=hpal.1
  have hm:=hs.2.1 (2*lo+plen+1) hc
  have hd:=radius_dominates s2 len (2*lo+plen+1) (Znth (2*lo+plen+1) p 0) (plen+1) hm hpal
  have hu:=((best_prefix_iff s2 len p len maxId maxLen).mp hs.2.2.2).2.1 (2*lo+plen+1) hc
  omega

theorem copy_init (s2:List Int) (start:Int):OutputCopyPrefix s2 [] start start 0:=by
  refine ⟨?_,rfl⟩
  rw[Zsublist_nil s2 start start (le_refl _)];rfl
theorem nonhash_step (s2:List Int) (start i:Int) (hstart:0≤start ∧ start≤i) (hi:i<Zlength s2):
    NonHashChars (sublist start (i+1) s2)=NonHashChars (sublist start i s2)++
      (if Znth i s2 0=35 then [] else [Znth i s2 0]):=by
  rw[sublist_split start (i+1) i s2 hstart (by omega),sublist_single 0 i s2 (by omega)]
  by_cases he:Znth i s2 0=35
  · simp only[NonHashChars,List.filter_append,List.filter_cons,List.filter_nil,he,ite_true];rfl
  · simp only[NonHashChars,List.filter_append,List.filter_cons,List.filter_nil,if_neg he,
      show (Znth i s2 0 != 35)=true from by simp only[bne_iff_ne];exact he,ite_true]
theorem copy_nonhash (s2 out:List Int) (start i j:Int) (hstart:0≤start ∧ start≤i) (hi:i<Zlength s2)
    (hp:OutputCopyPrefix s2 out start i j) (he:Znth i s2 0≠35):
    OutputCopyPrefix s2 (out++[Znth i s2 0]) start (i+1) (j+1):=by
  obtain ⟨hout,hj⟩:=hp
  refine ⟨?_,?_⟩
  · rw[nonhash_step s2 start i hstart hi,if_neg he,hout]
  · rw[Zlength_app,Zlength_cons,Zlength_nil];omega
theorem copy_hash (s2 out:List Int) (start i j:Int) (hstart:0≤start ∧ start≤i) (hi:i<Zlength s2)
    (hp:OutputCopyPrefix s2 out start i j) (he:Znth i s2 0=35):OutputCopyPrefix s2 out start (i+1) j:=by
  refine ⟨?_,hp.2⟩
  rw[nonhash_step s2 start i hstart hi,if_pos he,List.append_nil];exact hp.1
theorem selected_copy_length (s s2:List Int) (len:Int) (p:List Int) (id limit maxId maxLen:Int)
    (hal:Forall AlnumCode s) (hn:1≤Zlength s) (hs:ManacherLoopState s s2 len p len id limit maxId maxLen):
    Zlength (NonHashChars (sublist (maxId-maxLen) (maxId+maxLen+1) s2))=maxLen:=by
  obtain ⟨q,hq⟩:=selected_start_odd s s2 len p id limit maxId maxLen hn hs
  obtain ⟨hpos,hmax,hleft,hright⟩:=final_selected s s2 len p id limit maxId maxLen hn hs
  have hlen:=hs.1.1
  rw[hq,show maxId+maxLen+1=2*(q+maxLen)+2 by omega,
    nonhash_window s s2 len q maxLen hal hs.1 (by omega) (by omega) (by omega)]
  have he:Zlength (sublist q (q+maxLen) s)=q+maxLen-q:=ListLib.Zlength_sublist q (q+maxLen) s (by omega) (show q+maxLen≤Zlength s from by omega)
  rw[he];omega
theorem selected_copy_bound (s s2:List Int) (len:Int) (p:List Int) (id limit maxId maxLen cur:Int)
    (hal:Forall AlnumCode s) (hn:1≤Zlength s) (hs:ManacherLoopState s s2 len p len id limit maxId maxLen)
    (hc:maxId-maxLen≤cur ∧ cur≤maxId+maxLen+1):
    Zlength (NonHashChars (sublist (maxId-maxLen) cur s2))≤maxLen:=by
  have hl:=selected_copy_length s s2 len p id limit maxId maxLen hal hn hs
  obtain ⟨hpos,hmax,hleft,hright⟩:=final_selected s s2 len p id limit maxId maxLen hn hs
  have hs2:=hs.1.2.1
  rw[sublist_split (maxId-maxLen) (maxId+maxLen+1) cur s2 (by omega) (by omega)] at hl
  change Zlength (((sublist (maxId-maxLen) cur s2)++sublist cur (maxId+maxLen+1) s2).filter (fun z=>z != 35))=maxLen at hl
  rw[List.filter_append,Zlength_app] at hl
  have hnz:=Zlength_nonneg ((sublist cur (maxId+maxLen+1) s2).filter (fun z=>z != 35))
  change Zlength ((sublist (maxId-maxLen) cur s2).filter (fun z=>z != 35))≤maxLen
  omega
theorem loop_init (s s2:List Int) (len:Int) (p:List Int) (ht:ManacherTransformedString s s2 len):
    ManacherLoopState s s2 len p 1 0 0 0 0:=by
  refine ⟨ht,?_,?_,?_⟩
  · intro k hk;omega
  · intro h;omega
  · apply (best_prefix_iff s2 len p 1 0 0).mpr
    exact ⟨Or.inl rfl,fun k hk=>by omega,Or.inl rfl⟩
theorem radius_one (s2:List Int) (len i:Int) (hi:1≤i ∧ i<len):CenterRadiusPalindrome s2 len i 1:=by
  refine ⟨hi,by omega,by omega,by omega,?_⟩
  intro d hd
  have hz:d=0:=by omega
  simp only[hz,Int.sub_zero,Int.add_zero]
theorem radius_access (s s2:List Int) (len i r:Int) (ht:ManacherTransformedString s s2 len)
    (hp:CenterRadiusPalindrome s2 len i r):0≤i-r ∧ i+r≤len ∧
      (Znth (i-r) s2 0=Znth (i+r) s2 0 → 0<i-r ∧ i+r<len):=by
  obtain ⟨hlen,hs2,h0,hh,hend,h36,hchars,hzero⟩:=(transformed_iff s s2 len).mp ht
  obtain ⟨hi,hr,hleft,hright,hsym⟩:=hp
  have hl:0≤i-r:=by
    by_contra hnot
    have he:i-(r-1)=0:=by omega
    have hs:=hsym (r-1) (by omega)
    rw[he,h0] at hs
    exact h36 (i+(r-1)) (by omega) hs.symm
  refine ⟨hl,by omega,?_⟩
  intro he
  have hu:i+r<len:=by
    by_contra hnot
    have heq:i+r=len:=by omega
    rw[heq,hend] at he
    exact hzero (i-r) (by omega) he
  refine ⟨?_,hu⟩
  by_contra hnot
  have hz:i-r=0:=by omega
  rw[hz,h0] at he
  exact h36 (i+r) (by omega) he.symm

theorem expansion_seed (s s2:List Int) (len:Int) (p:List Int) (i r id limit maxId maxLen:Int)
    (hs:ManacherLoopState s s2 len p i id limit maxId maxLen) (hl:Zlength p=i)
    (hp:CenterRadiusPalindrome s2 len i r):ExpansionLoopState s s2 len (p++[r]) i r id limit maxId maxLen:=by
  refine ⟨?_,?_,hp⟩
  · have he:sublist 0 i (p++[r])=p:=by rw[←hl,sublist_app_exact1]
    rw[he];exact hs
  · rw[←hl,nth_append_last]
theorem prefix_replace_boundary (p:List Int) (i v:Int) (hi:0≤i ∧ i<Zlength p):
    sublist 0 i (replace_Znth i v p)=sublist 0 i p:=by
  apply (ListLib.list_eq_ext _ _ 0).mpr
  have hlen:Zlength (sublist 0 i p)=i:=by
    have hh:Zlength (sublist 0 i p)=i-0:=ListLib.Zlength_sublist 0 i p (by omega) (show i≤Zlength p from by omega)
    simpa only[Int.sub_zero] using hh
  have hp:Zlength (replace_Znth i v p)=Zlength p:=Zlength_replace_Znth p i v
  have hlen':Zlength (sublist 0 i (replace_Znth i v p))=i:=by
    have hh:Zlength (sublist 0 i (replace_Znth i v p))=i-0:=ListLib.Zlength_sublist 0 i _ (by omega) (show i≤Zlength (replace_Znth i v p) from by omega)
    simpa only[Int.sub_zero] using hh
  refine ⟨show Zlength (sublist 0 i (replace_Znth i v p))=Zlength (sublist 0 i p) from by omega,?_⟩
  intro k hk
  change 0≤k ∧ k<Zlength (sublist 0 i (replace_Znth i v p)) at hk
  change Znth k (sublist 0 i (replace_Znth i v p)) 0=Znth k (sublist 0 i p) 0
  rw[nth_sublist_zero k i _ (by omega),nth_sublist_zero k i p (by omega),
    Znth_replace_Znth_Diff 0 p i k v hi (by omega) (by omega)]
theorem expansion_step (s s2:List Int) (len:Int) (p:List Int) (i r id limit maxId maxLen:Int)
    (hs:ExpansionLoopState s s2 len p i r id limit maxId maxLen) (hi:0≤i ∧ i<Zlength p)
    (he:Znth (i-r) s2 0=Znth (i+r) s2 0):
    ExpansionLoopState s s2 len (replace_Znth i (r+1) p) i (r+1) id limit maxId maxLen:=by
  have hb:=(radius_access s s2 len i r hs.1.1 hs.2.2).2.2 he
  refine ⟨?_,?_,radius_extend s2 len i r hs.2.2 (by omega) hb.2 he⟩
  · rw[prefix_replace_boundary p i (r+1) hi];exact hs.1
  · exact Znth_replace_Znth_Same 0 p i (r+1) hi
theorem nonhash_prefix_mono (xs:List Int) (start cur finish:Int)
    (hs:0≤start ∧ start≤cur) (hc:cur≤finish) (hf:finish≤Zlength xs):
    Zlength (NonHashChars (sublist start cur xs))≤Zlength (NonHashChars (sublist start finish xs)):=by
  rw[sublist_split start finish cur xs hs ⟨hc,hf⟩]
  change Zlength ((sublist start cur xs).filter (fun z=>z != 35))≤
    Zlength (((sublist start cur xs)++sublist cur finish xs).filter (fun z=>z != 35))
  rw[List.filter_append,Zlength_app]
  have hh:=Zlength_nonneg ((sublist cur finish xs).filter (fun z=>z != 35))
  omega

end SimpleC.EE.LLM_bench.Algorithms.manacher.manacher_lib
