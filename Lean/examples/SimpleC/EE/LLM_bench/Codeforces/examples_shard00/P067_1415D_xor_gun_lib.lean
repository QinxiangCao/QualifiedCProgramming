import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.MaxMin
import Mathlib.Data.Nat.Log
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib
open AUXLib MaxMinLib
def OneXorMerge (a b:List Int):Prop:=∃i,0≤i ∧ i<Zlength a-1 ∧
  b=sublist 0 i a++Z.lxor (Znth i a 0) (Znth (i+1) a 0)::sublist (i+2) (Zlength a) a
def DestroyTrace (a:List Int) (m:Int):Prop:=∃states:List (List Int),Zlength states=m+1 ∧ Znth 0 states []=a ∧
  (∀i,0≤i ∧ i<m→OneXorMerge (Znth i states []) (Znth (i+1) states [])) ∧
  ∃i,0≤i ∧ i<Zlength (Znth m states [])-1 ∧ Znth i (Znth m states []) 0>Znth (i+1) (Znth m states []) 0
def Pre (a:List Int):Prop:=2≤Zlength a ∧ Zlength a≤100000 ∧ Forall (fun x=>1≤x ∧ x≤1000000000) a
def Spec (a:List Int) (out:Int):Prop:=
  (out=(-1) ∧ ∀m,¬DestroyTrace a m) ∨ min_value_of_subset (·≤·) (DestroyTrace a) id out
def BitLog (z:Int):Int:=z.toNat.log2
def NoEqualBitTriplePrefix (a:List Int) (next_center:Int):Prop:=∀i,1≤i ∧ i<next_center →
  ¬(BitLog (Znth (i-1) a 0)=BitLog (Znth i a 0) ∧ BitLog (Znth i a 0)=BitLog (Znth (i+1) a 0))
def BitScanState (original current shifts:Int):Prop:=current=Z.shiftr original shifts
def PrefixXor (a:List Int) (hi:Int):Int:=(sublist 0 hi a).foldl Z.lxor 0
def PrefixXorTable (a table:List Int) (done:Int):Prop:=∀k,0≤k ∧ k≤done → Znth k table 0=PrefixXor a k
def DestructiveWindow (a:List Int) (l mid r:Int):Prop:=0≤l ∧ l≤mid ∧ mid<r ∧ r<Zlength a ∧
  Z.lxor (PrefixXor a (mid+1)) (PrefixXor a l)>Z.lxor (PrefixXor a (r+1)) (PrefixXor a (mid+1))
def WindowBefore (next_l next_mid next_r l mid r:Int):Prop:=l<next_l ∨
  (l=next_l ∧ (mid<next_mid ∨ (mid=next_mid ∧ r<next_r)))
def WindowMoveCandidate (a:List Int) (next_l next_mid next_r moves:Int):Prop:=∃l mid r,
  DestructiveWindow a l mid r ∧ WindowBefore next_l next_mid next_r l mid r ∧ moves=r-l-1
def BruteSearchState (a:List Int) (next_l next_mid next_r best:Int):Prop:=
  (best=2147483647 ∧ ∀m,¬WindowMoveCandidate a next_l next_mid next_r m) ∨
  min_value_of_subset (·≤·) (WindowMoveCandidate a next_l next_mid next_r) id best

theorem bit_init (v:Int):BitScanState v v 0:=by
  change v=Z.shiftl v 0
  cases v <;> rfl
theorem triple_init (a:List Int):NoEqualBitTriplePrefix a 1:=by intro i hi;omega
theorem triple_step (a:List Int) (i:Int) (hp:NoEqualBitTriplePrefix a i)
    (hn:¬(BitLog (Znth (i-1) a 0)=BitLog (Znth i a 0) ∧ BitLog (Znth i a 0)=BitLog (Znth (i+1) a 0))):
    NoEqualBitTriplePrefix a (i+1):=by
  intro j hj he
  by_cases hji:j<i
  · exact hp j ⟨hj.1,hji⟩ he
  · have hh:j=i:=by omega
    exact hn (hh ▸ he)
theorem xor_table_init (a:List Int):PrefixXorTable a (List.replicate 64 0) 0:=by
  intro k hk
  have he:k=0:=by omega
  subst k
  rfl
theorem xor_table_step (a table:List Int) (i:Int) (hp:PrefixXorTable a table i)
    (hi:0≤i ∧ i<Zlength a) (hr:i+1<Zlength table):
    PrefixXorTable a (replace_Znth (i+1) (Z.lxor (Znth i table 0) (Znth i a 0)) table) (i+1):=by
  intro k hk
  by_cases he:k=i+1
  · subst k
    rw[Znth_replace_Znth_Same 0 table (i+1) _ (by omega)]
    unfold PrefixXor
    rw[sublist_split 0 (i+1) i a (by omega) (by omega),sublist_single 0 i a hi,List.foldl_append]
    change Z.lxor (Znth i table 0) (Znth i a 0)=Z.lxor (PrefixXor a i) (Znth i a 0)
    rw[hp i (by omega)]
  · rw[Znth_replace_Znth_Diff 0 table (i+1) k _ (by omega) (by omega) (Ne.symm he)]
    exact hp k (by omega)
theorem search_init (a:List Int):BruteSearchState a 0 0 1 2147483647:=by
  refine Or.inl ⟨rfl,?_⟩
  rintro moves ⟨l,mid,r,hw,hbefore,he⟩
  unfold DestructiveWindow at hw
  unfold WindowBefore at hbefore
  omega
theorem search_transport (a:List Int) (l mid r l' mid' r' best:Int)
    (he:∀m,WindowMoveCandidate a l mid r m ↔ WindowMoveCandidate a l' mid' r' m)
    (hs:BruteSearchState a l mid r best):BruteSearchState a l' mid' r' best:=by
  rcases hs with ⟨hb,hn⟩|⟨m,⟨hm,hmin⟩,hb⟩
  · exact Or.inl ⟨hb,fun m hm=>hn m ((he m).mpr hm)⟩
  · exact Or.inr ⟨m,⟨(he m).mp hm,fun k hk=>hmin k ((he k).mpr hk)⟩,hb⟩
theorem search_next_l (a:List Int) (l mid best:Int) (hm:mid+1≥Zlength a) (hm':mid≤Zlength a-1)
    (hs:BruteSearchState a l mid (mid+1) best):BruteSearchState a (l+1) (l+1) (l+2) best:=by
  apply search_transport a l mid (mid+1) (l+1) (l+1) (l+2) best ?_ hs
  intro moves
  constructor
  all_goals
    rintro ⟨wl,wm,wr,hw,hb,he⟩
    refine ⟨wl,wm,wr,hw,?_,he⟩
    unfold DestructiveWindow at hw
    unfold WindowBefore at hb ⊢
    omega
theorem search_next_mid (a:List Int) (l mid best:Int)
    (hs:BruteSearchState a l mid (Zlength a) best):BruteSearchState a l (mid+1) (mid+2) best:=by
  apply search_transport a l mid (Zlength a) l (mid+1) (mid+2) best ?_ hs
  intro moves
  constructor
  all_goals
    rintro ⟨wl,wm,wr,hw,hb,he⟩
    refine ⟨wl,wm,wr,hw,?_,he⟩
    unfold DestructiveWindow at hw
    unfold WindowBefore at hb ⊢
    omega
theorem window_table (a table:List Int) (done l mid r:Int) (ht:PrefixXorTable a table done)
    (hb:0≤l ∧ l≤mid ∧ mid<r ∧ r<Zlength a) (hr:r+1≤done):
    DestructiveWindow a l mid r ↔
    Z.lxor (Znth (mid+1) table 0) (Znth l table 0)>Z.lxor (Znth (r+1) table 0) (Znth (mid+1) table 0):=by
  rw[ht (mid+1) (by omega),ht l (by omega),ht (r+1) (by omega)]
  exact ⟨fun hh=>hh.2.2.2.2,fun hh=>⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hh⟩⟩
theorem candidate_step (a:List Int) (l mid r moves:Int):
    WindowMoveCandidate a l mid (r+1) moves ↔
    WindowMoveCandidate a l mid r moves ∨ (DestructiveWindow a l mid r ∧ moves=r-l-1):=by
  constructor
  · rintro ⟨wl,wm,wr,hw,hb,he⟩
    by_cases ho:WindowBefore l mid r wl wm wr
    · exact Or.inl ⟨wl,wm,wr,hw,ho,he⟩
    · have hwl:wl=l:=by unfold WindowBefore at hb ho;omega
      have hwm:wm=mid:=by unfold WindowBefore at hb ho;omega
      have hwr:wr=r:=by unfold WindowBefore at hb ho;omega
      subst wl;subst wm;subst wr
      exact Or.inr ⟨hw,he⟩
  · rintro (⟨wl,wm,wr,hw,hb,he⟩|⟨hw,he⟩)
    · exact ⟨wl,wm,wr,hw,by unfold WindowBefore at hb ⊢;omega,he⟩
    · exact ⟨l,mid,r,hw,by unfold WindowBefore;omega,he⟩
theorem search_skip (a:List Int) (l mid r best:Int) (hs:BruteSearchState a l mid r best)
    (hn:¬DestructiveWindow a l mid r):BruteSearchState a l mid (r+1) best:=by
  apply search_transport a l mid r l mid (r+1) best ?_ hs
  intro moves
  rw[candidate_step]
  exact ⟨Or.inl,fun hh=>hh.elim id (fun hh=>False.elim (hn hh.1))⟩
theorem search_grow (a:List Int) (l mid r best:Int) (hs:BruteSearchState a l mid r best)
    (hw:DestructiveWindow a l mid r) (hb:r-l-1<best):BruteSearchState a l mid (r+1) (r-l-1):=by
  refine Or.inr ⟨r-l-1,⟨(candidate_step _ _ _ _ _).mpr (Or.inr ⟨hw,rfl⟩),?_⟩,rfl⟩
  intro other ho
  change r-l-1≤other
  rcases (candidate_step _ _ _ _ _).mp ho with ho|⟨_,he⟩
  · rcases hs with ⟨_,hn⟩|⟨m,⟨hm,hmin⟩,he⟩
    · exact False.elim (hn other ho)
    · have hh:=hmin other ho
      dsimp only[id] at he hh
      omega
  · omega
theorem search_keep (a:List Int) (l mid r best:Int) (hs:BruteSearchState a l mid r best)
    (hb:best≤r-l-1) (hf:best≠2147483647):BruteSearchState a l mid (r+1) best:=by
  rcases hs with ⟨he,_⟩|⟨m,⟨hm,hmin⟩,he⟩
  · exact False.elim (hf he)
  · refine Or.inr ⟨m,⟨(candidate_step _ _ _ _ _).mpr (Or.inl hm),?_⟩,he⟩
    intro other ho
    rcases (candidate_step _ _ _ _ _).mp ho with ho|⟨_,hv⟩
    · exact hmin other ho
    · change m≤other
      dsimp only[id] at he
      omega

theorem xor_assoc (a b c:Int):Z.lxor (Z.lxor a b) c=Z.lxor a (Z.lxor b c):=by
  cases a <;> cases b <;> cases c <;> (simp only[Z.lxor]; congr 1; exact Nat.xor_assoc _ _ _)
theorem xor_comm (a b:Int):Z.lxor a b=Z.lxor b a:=by
  cases a <;> cases b <;> (simp only[Z.lxor]; congr 1; exact Nat.xor_comm _ _)
theorem xor_self (a:Int):Z.lxor a a=0:=by
  cases a <;> (simp only[Z.lxor]; change Int.ofNat (_ ^^^ _) = 0; rw[Nat.xor_self]; rfl)
theorem xor_zero (a:Int):Z.lxor a 0=a:=by
  cases a <;> (simp only[Z.lxor]; congr 1; exact Nat.xor_zero _)
theorem zero_xor (a:Int):Z.lxor 0 a=a:=by rw[xor_comm,xor_zero]
theorem xor_cancel (a b:Int):Z.lxor (Z.lxor a b) a=b:=by
  rw[xor_comm a b,xor_assoc,xor_self,xor_zero]
theorem shift_nat (x n:Int) (hn:0≤n):Z.shiftr x n=x >>> n.toNat:=by
  cases n with
  | negSucc n=>omega
  | ofNat n=>
    cases n with
    | zero=>change x <<< 0=x >>> 0; rw[Int.shiftLeft_zero,Int.shiftRight_zero]
    | succ n=>rfl
theorem shift_div (x n:Int) (hn:0≤n):Z.shiftr x n=x/(2^n.toNat):=by
  rw[shift_nat x n hn,Int.shiftRight_eq_div_pow]
  norm_cast
theorem bit_step (original current shifts:Int) (hn:0≤shifts) (hs:BitScanState original current shifts):
    BitScanState original (Z.shiftr current 1) (shifts+1):=by
  unfold BitScanState at hs ⊢
  rw[hs,shift_nat _ 1 (by omega),shift_nat _ shifts hn,shift_nat _ (shifts+1) (by omega)]
  rw[show (shifts+1).toNat=shifts.toNat+1 from by omega,Int.shiftRight_add]
  rfl
theorem bit_step_bounds (original current shifts:Int) (ho:original≤1000000000)
    (hc:1<current ∧ current≤original) (hn:0≤shifts ∧ shifts≤30) (hs:BitScanState original current shifts):
    1≤Z.shiftr current 1 ∧ Z.shiftr current 1≤original ∧ shifts+1≤30:=by
  have hlt:shifts<30:=by
    by_contra hnot
    have he:shifts=30:=by omega
    have hh:current=original/1073741824:=by
      change current=Z.shiftr original shifts at hs
      rw[he,shift_div _ 30 (by omega)] at hs
      exact hs
    omega
  rw[shift_div current 1 (by omega)]
  change 1≤current/2 ∧ current/2≤original ∧ shifts+1≤30
  omega
theorem bit_terminal (original shifts:Int) (ho:0<original) (hn:0≤shifts)
    (hs:BitScanState original 1 shifts):shifts=BitLog original:=by
  have hdiv:original/(2^shifts.toNat)=1:=by
    change 1=Z.shiftr original shifts at hs
    rw[shift_div original shifts hn] at hs
    exact hs.symm
  have hnorig:original.toNat≠0:=by omega
  have hnat:original.toNat/(2^shifts.toNat)=1:=by
    apply Int.ofNat_inj.mp
    simpa only[Int.ofNat_eq_coe,Int.natCast_ediv,Int.natCast_pow,Int.toNat_of_nonneg (show 0≤original from by omega)] using hdiv
  have hp:0<(2:Nat)^shifts.toNat:=Nat.pow_pos (by omega)
  have hm:=Nat.mod_lt original.toNat hp
  have he:=Nat.mod_add_div original.toNat (2^shifts.toNat)
  rw[hnat,Nat.mul_one] at he
  have hlog:original.toNat.log2=shifts.toNat:=
    (Nat.log2_eq_iff hnorig).mpr ⟨by omega,by rw[Nat.pow_succ];omega⟩
  unfold BitLog
  rw[hlog]
  omega
theorem nat_shift_log (n:Nat) (hn:0<n):n >>> n.log2=1:=by
  rw[Nat.shiftRight_eq_div_pow]
  have hl:=Nat.log2_self_le (show n≠0 from by omega)
  have hu:=Nat.lt_log2_self (n:=n)
  rw[Nat.pow_succ] at hu
  apply (Nat.div_eq_iff (Nat.pow_pos (by omega))).mpr
  omega
theorem equal_bit_xor_lt (lower left right:Int) (hl:0<lower) (hx:0<left) (hy:0<right)
    (h1:BitLog lower=BitLog left) (h2:BitLog left=BitLog right):Z.lxor left right<lower:=by
  have hl0:0≤lower:=by omega
  have hx0:0≤left:=by omega
  have hy0:0≤right:=by omega
  have hlog1:lower.toNat.log2=left.toNat.log2:=by exact Int.ofNat_inj.mp h1
  have hlog2:left.toNat.log2=right.toNat.log2:=by exact Int.ofNat_inj.mp h2
  have hs:(left.toNat ^^^ right.toNat) >>> left.toNat.log2=0:=by
    rw[Nat.shiftRight_xor_distrib,nat_shift_log left.toNat (by omega),hlog2,nat_shift_log right.toNat (by omega)]
    decide
  have hp:0<(2:Nat)^left.toNat.log2:=Nat.pow_pos (by omega)
  rw[Nat.shiftRight_eq_div_pow] at hs
  have hlt:left.toNat ^^^ right.toNat<2^left.toNat.log2:=by have hh:=Nat.div_eq_zero_iff.mp hs; omega
  have hlow:=Nat.log2_self_le (show lower.toNat≠0 from by omega)
  rw[hlog1] at hlow
  have hxy:left.toNat ^^^ right.toNat<lower.toNat:=by omega
  rw[←Int.toNat_of_nonneg hx0,←Int.toNat_of_nonneg hy0]
  change ((left.toNat ^^^ right.toNat : Nat):Int)<lower
  omega

theorem fold_xor_acc (xs:List Int) (a:Int):xs.foldl Z.lxor a=Z.lxor a (xs.foldl Z.lxor 0):=by
  induction xs generalizing a with
  | nil=>exact (xor_zero a).symm
  | cons x xs ih=>
    simp only[List.foldl_cons,zero_xor]
    rw[ih (Z.lxor a x),ih x,xor_assoc]
theorem fold_xor_append (xs ys:List Int):
    (xs++ys).foldl Z.lxor 0=Z.lxor (xs.foldl Z.lxor 0) (ys.foldl Z.lxor 0):=by
  rw[List.foldl_append,fold_xor_acc]
theorem adjacent_decompose {α:Type} (xs:List α) (d:α) (i:Int) (hi:0≤i ∧ i<Zlength xs-1):
    xs=sublist 0 i xs++Znth i xs d::Znth (i+1) xs d::sublist (i+2) (Zlength xs) xs:=by
  conv_lhs=>rw[←sublist_self xs (Zlength xs) rfl,
    sublist_split 0 (Zlength xs) i xs (by omega) (by omega),
    sublist_split i (Zlength xs) (i+1) xs (by omega) (by omega),
    sublist_split (i+1) (Zlength xs) (i+2) xs (by omega) (by omega),
    sublist_single d i xs (by omega),
    show i+2=(i+1)+1 from by omega,sublist_single d (i+1) xs (by omega)]
  rw[show i+1+1=i+2 from by omega]
  rfl
theorem merge_at (pre:List Int) (x y:Int) (suf:List Int):
    OneXorMerge (pre++x::y::suf) (pre++Z.lxor x y::suf):=by
  have hp:=Zlength_nonneg pre
  have hs:=Zlength_nonneg suf
  refine ⟨Zlength pre,by omega,by simp only[Zlength_app,Zlength_cons];omega,?_⟩
  rw[sublist_app_exact1,app_Znth2 0 pre (x::y::suf) (Zlength pre) (by omega),
    app_Znth2 0 pre (x::y::suf) (Zlength pre+1) (by omega)]
  simp only[Int.sub_self,show Zlength pre+1-Zlength pre=1 from by omega,Znth0_cons]
  have hlast:sublist (Zlength pre+2) (Zlength (pre++x::y::suf)) (pre++x::y::suf)=suf:=by
    have he:pre++x::y::suf=(pre++[x,y])++suf:=by rw[List.append_assoc];rfl
    rw[he,sublist_split_app_r _ _ (Zlength pre+2) (pre++[x,y]) suf
      (by simp only[Zlength_app,Zlength_cons,Zlength_nil];omega) (by simp only[Zlength_app,Zlength_cons,Zlength_nil];omega)]
    rw[Int.sub_self,show Zlength ((pre++[x,y])++suf)-(Zlength pre+2)=Zlength suf from by
      simp only[Zlength_app,Zlength_cons,Zlength_nil];omega,sublist_self suf (Zlength suf) rfl]
  rw[hlast]
  rfl
theorem merge_decompose (a b:List Int) (hm:OneXorMerge a b):
    ∃pre x y suf,a=pre++x::y::suf ∧ b=pre++Z.lxor x y::suf:=by
  obtain ⟨i,hi,hi',hb⟩:=hm
  exact ⟨sublist 0 i a,Znth i a 0,Znth (i+1) a 0,sublist (i+2) (Zlength a) a,
    adjacent_decompose a 0 i ⟨hi,hi'⟩,hb⟩
theorem merge_length (a b:List Int) (hm:OneXorMerge a b):Zlength b=Zlength a-1:=by
  obtain ⟨pre,x,y,suf,rfl,rfl⟩:=merge_decompose a b hm
  simp only[Zlength_app,Zlength_cons]
  omega
theorem merge_frame (pre suf a b:List Int) (hm:OneXorMerge a b):
    OneXorMerge (pre++a++suf) (pre++b++suf):=by
  obtain ⟨p,x,y,s,rfl,rfl⟩:=merge_decompose a b hm
  simpa only[List.append_assoc,List.cons_append] using merge_at (pre++p) x y (s++suf)
inductive MergePath:List Int→List Int→Nat→Prop where
  | refl (a:List Int):MergePath a a 0
  | step {a b c:List Int} {n:Nat}:OneXorMerge a b→MergePath b c n→MergePath a c (n+1)
theorem path_trans {a b c:List Int} {n m:Nat} (ha:MergePath a b n) (hb:MergePath b c m):
    MergePath a c (n+m):=by
  induction ha with
  | refl=>simpa only[Nat.zero_add] using hb
  | step h _ ih=>simpa only[Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using MergePath.step h (ih hb)
theorem path_frame (pre suf:List Int) {a b:List Int} {n:Nat} (h:MergePath a b n):
    MergePath (pre++a++suf) (pre++b++suf) n:=by
  induction h with
  | refl=>exact .refl _
  | step hm _ ih=>exact .step (merge_frame pre suf _ _ hm) ih
theorem collapse_path (x:Int) (xs:List Int):
    MergePath (x::xs) [(x::xs).foldl Z.lxor 0] xs.length:=by
  induction xs generalizing x with
  | nil=>simpa only[List.foldl_cons,List.foldl_nil,zero_xor] using MergePath.refl [x]
  | cons y ys ih=>
    have hm:OneXorMerge (x::y::ys) (Z.lxor x y::ys):=merge_at [] x y ys
    have hh:=MergePath.step hm (ih (Z.lxor x y))
    simpa only[List.foldl_cons,zero_xor,List.length_cons] using hh

theorem path_length {a b:List Int} {n:Nat} (h:MergePath a b n):Zlength b=Zlength a-n:=by
  induction h with
  | refl=>omega
  | step hm _ ih=>have hh:=merge_length _ _ hm;push_cast;omega
theorem path_states {a b:List Int} {n:Nat} (h:MergePath a b n):
    ∃states:List (List Int),Zlength states=(n:Int)+1 ∧ Znth 0 states []=a ∧
      (∀i,0≤i ∧ i<(n:Int)→OneXorMerge (Znth i states []) (Znth (i+1) states [])) ∧ Znth n states []=b:=by
  induction h with
  | refl a=>
    refine ⟨[a],rfl,rfl,?_,rfl⟩
    intro i hi;omega
  | @step a b c n hm hp ih=>
    obtain ⟨states,hl,hfirst,hsteps,hlast⟩:=ih
    refine ⟨a::states,?_,rfl,?_,?_⟩
    · rw[Zlength_cons,hl];push_cast;omega
    · intro i hi
      by_cases he:i=0
      · subst i
        simpa only[Znth0_cons,show Znth (0+1) (a::states) []=Znth 0 states [] from rfl,hfirst] using hm
      · rw[Znth_cons [] i a states (by omega),Znth_cons [] (i+1) a states (by omega)]
        simpa only[Int.sub_add_cancel,Int.add_sub_cancel] using hsteps (i-1) (by omega)
    · rw[Znth_cons [] ((n+1:Nat):Int) a states (by omega)]
      simpa only[Nat.cast_add,Nat.cast_one,Int.add_sub_cancel] using hlast
theorem path_to_destroy {a b:List Int} {n:Nat} (h:MergePath a b n)
    (hd:∃i,0≤i ∧ i<Zlength b-1 ∧ Znth i b 0>Znth (i+1) b 0):DestroyTrace a n:=by
  obtain ⟨states,hl,hf,hs,he⟩:=path_states h
  refine ⟨states,hl,hf,hs,?_⟩
  rwa[he]
theorem trace_nonneg (a:List Int) (m:Int) (ha:0<Zlength a) (ht:DestroyTrace a m):0≤m:=by
  obtain ⟨states,hl,hfirst,_,_⟩:=ht
  have hn:=Zlength_nonneg states
  by_contra hh
  have he:states=[]:=by
    apply List.length_eq_zero_iff.mp
    have hz:Zlength states=0:=by omega
    change (states.length:Int)=0 at hz
    omega
  rw[he] at hfirst
  have haa:a=[]:=hfirst.symm
  rw[haa] at ha
  exact (by change 0<0 at ha;omega)
theorem states_path (states:List (List Int)) (n:Nat)
    (hs:∀i,0≤i ∧ i<(n:Int)→OneXorMerge (Znth i states []) (Znth (i+1) states [])):
    MergePath (Znth 0 states []) (Znth n states []) n:=by
  induction n with
  | zero=>exact .refl _
  | succ n ih=>
    have hp:=ih (fun i hi=>hs i (by omega))
    have hm:=hs n (by omega)
    have hh:=path_trans hp (MergePath.step hm (MergePath.refl _))
    simpa only[Nat.cast_add,Nat.cast_one] using hh
theorem destroy_to_path (a:List Int) (m:Int) (ha:0<Zlength a) (ht:DestroyTrace a m):
    ∃b,MergePath a b m.toNat ∧ ∃i,0≤i ∧ i<Zlength b-1 ∧ Znth i b 0>Znth (i+1) b 0:=by
  have hm:=trace_nonneg a m ha ht
  obtain ⟨states,hl,hfirst,hs,hd⟩:=ht
  refine ⟨Znth m states [],?_,hd⟩
  have hh:=states_path states m.toNat (fun i hi=>hs i (by omega))
  simpa only[Int.toNat_of_nonneg hm,hfirst] using hh

theorem zlength_map {α β:Type} (f:α→β) (xs:List α):Zlength (xs.map f)=Zlength xs:=by
  unfold Zlength
  rw[List.length_map]

def BlocksRep (original current:List Int):Prop:=∃blocks:List (List Int),blocks.flatten=original ∧
  (∀xs∈blocks,xs≠[]) ∧ blocks.map (fun xs=>xs.foldl Z.lxor 0)=current
theorem blocks_initial (a:List Int):BlocksRep a a:=by
  induction a with
  | nil=>exact ⟨[],rfl,(by intro xs hx;cases hx),rfl⟩
  | cons x a ih=>
    obtain ⟨blocks,hf,hn,hm⟩:=ih
    refine ⟨[x]::blocks,by simpa only[List.flatten_cons,hf,List.singleton_append],?_,?_⟩
    · intro xs hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact List.cons_ne_nil _ _
      · exact hn xs hx
    · simpa only[List.map_cons,List.foldl_cons,List.foldl_nil,zero_xor,hm]
theorem blocks_merge (original a b:List Int) (hr:BlocksRep original a) (hs:OneXorMerge a b):BlocksRep original b:=by
  obtain ⟨blocks,hf,hn,hm⟩:=hr
  obtain ⟨pre,x,y,suf,ha,hb⟩:=merge_decompose a b hs
  rw[ha] at hm
  obtain ⟨bp,rest,hblocks,hpre,hrest⟩:=List.map_eq_append_iff.mp hm
  obtain ⟨xs,rest',hr,hx,hr'⟩:=List.map_eq_cons_iff.mp hrest
  obtain ⟨ys,bs,hr'',hy,hsuf⟩:=List.map_eq_cons_iff.mp hr'
  subst rest;subst rest';subst blocks
  refine ⟨bp++(xs++ys)::bs,?_,?_,?_⟩
  · simpa only[List.flatten_append,List.flatten_cons,List.append_assoc] using hf
  · intro zs hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hn zs (List.mem_append.mpr (Or.inl hz))
    · rcases List.mem_cons.mp hz with rfl|hz
      · have hxs:=hn xs (List.mem_append.mpr (Or.inr (List.mem_cons_self)))
        intro he
        exact hxs (List.append_eq_nil_iff.mp he).1
      · exact hn zs (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))))
  · simp only[List.map_append,List.map_cons,fold_xor_append,hx,hy,hpre,hsuf,hb]
theorem blocks_path (original a b:List Int) {n:Nat} (hr:BlocksRep original a) (hp:MergePath a b n):BlocksRep original b:=by
  induction hp with
  | refl=>exact hr
  | step hs _ ih=>exact ih (blocks_merge original _ _ hr hs)
theorem blocks_nonempty_length (blocks:List (List Int)) (hn:∀xs∈blocks,xs≠[]):
    Zlength blocks≤Zlength blocks.flatten:=by
  induction blocks with
  | nil=>rfl
  | cons xs blocks ih=>
    have hx:=hn xs (List.mem_cons_self)
    have hxl:0<Zlength xs:=by
      have hh:0<xs.length:=List.length_pos_iff.mpr hx
      change 0<(xs.length:Int)
      omega
    have ht:=ih (fun ys hy=>hn ys (List.mem_cons_of_mem _ hy))
    simp only[List.flatten_cons,Zlength_cons,Zlength_app]
    omega
theorem prefix_app (pre suf:List Int):PrefixXor (pre++suf) (Zlength pre)=pre.foldl Z.lxor 0:=by
  unfold PrefixXor
  rw[sublist_app_exact1]
theorem destructive_blocks (pre xs ys suf:List Int) (hx:xs≠[]) (hy:ys≠[])
    (hxy:xs.foldl Z.lxor 0>ys.foldl Z.lxor 0):
    DestructiveWindow (pre++xs++ys++suf) (Zlength pre) (Zlength pre+Zlength xs-1)
      (Zlength pre+Zlength xs+Zlength ys-1):=by
  have hp:=Zlength_nonneg pre
  have hs:=Zlength_nonneg suf
  have hxl:0<Zlength xs:=by have hh:=List.length_pos_iff.mpr hx;change 0<(xs.length:Int);omega
  have hyl:0<Zlength ys:=by have hh:=List.length_pos_iff.mpr hy;change 0<(ys.length:Int);omega
  refine ⟨hp,by omega,by omega,by simp only[Zlength_app];omega,?_⟩
  have hp0:PrefixXor (pre++xs++ys++suf) (Zlength pre)=pre.foldl Z.lxor 0:=by
    rw[List.append_assoc,List.append_assoc];exact prefix_app pre _
  have hp1:PrefixXor (pre++xs++ys++suf) (Zlength pre+Zlength xs-1+1)=
      Z.lxor (pre.foldl Z.lxor 0) (xs.foldl Z.lxor 0):=by
    rw[Int.sub_add_cancel,←Zlength_app,List.append_assoc (pre++xs) ys suf,prefix_app,fold_xor_append]
  have hp2:PrefixXor (pre++xs++ys++suf) (Zlength pre+Zlength xs+Zlength ys-1+1)=
      Z.lxor (Z.lxor (pre.foldl Z.lxor 0) (xs.foldl Z.lxor 0)) (ys.foldl Z.lxor 0):=by
    rw[Int.sub_add_cancel,←Zlength_app,←Zlength_app,prefix_app,fold_xor_append,fold_xor_append]
  rw[hp1,hp2,hp0,xor_cancel,xor_cancel]
  exact hxy

theorem blocks_to_window (a current:List Int) (hr:BlocksRep a current)
    (hd:∃i,0≤i ∧ i<Zlength current-1 ∧ Znth i current 0>Znth (i+1) current 0):
    ∃l mid r,DestructiveWindow a l mid r ∧ r-l-1≤Zlength a-Zlength current:=by
  obtain ⟨blocks,hf,hn,hm⟩:=hr
  obtain ⟨i,hi,hi',hgt⟩:=hd
  have he:=adjacent_decompose current 0 i ⟨hi,hi'⟩
  rw[he] at hm
  obtain ⟨bp,rest,hblocks,hpre,hrest⟩:=List.map_eq_append_iff.mp hm
  obtain ⟨xs,rest',hr,hx,hr'⟩:=List.map_eq_cons_iff.mp hrest
  obtain ⟨ys,bs,hr'',hy,hsuf⟩:=List.map_eq_cons_iff.mp hr'
  subst rest;subst rest';subst blocks
  have hxs:=hn xs (List.mem_append.mpr (Or.inr (List.mem_cons_self)))
  have hys:=hn ys (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self))))
  have hbp:=blocks_nonempty_length bp (fun zs hz=>hn zs (List.mem_append.mpr (Or.inl hz)))
  have hbs:=blocks_nonempty_length bs (fun zs hz=>hn zs (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))))
  have ha:a=bp.flatten++xs++ys++bs.flatten:=by
    simpa only[List.flatten_append,List.flatten_cons,List.append_assoc] using hf.symm
  have hw:=destructive_blocks bp.flatten xs ys bs.flatten hxs hys (by rw[hx,hy];exact hgt)
  refine ⟨Zlength bp.flatten,Zlength bp.flatten+Zlength xs-1,
    Zlength bp.flatten+Zlength xs+Zlength ys-1,ha.symm ▸ hw,?_⟩
  have hc:Zlength current=Zlength bp+2+Zlength bs:=by
    have hh:=congrArg Zlength hm
    simp only[zlength_map,Zlength_app,Zlength_cons] at hh
    have hpLen:=congrArg Zlength hpre
    have hsLen:=congrArg Zlength hsuf
    simp only[zlength_map] at hpLen hsLen
    have hdecomp:=congrArg Zlength he
    simp only[Zlength_app,Zlength_cons] at hdecomp
    omega
  rw[ha]
  simp only[Zlength_app]
  omega
theorem trace_to_window (a:List Int) (m:Int) (ha:0<Zlength a) (ht:DestroyTrace a m):
    ∃l mid r,DestructiveWindow a l mid r ∧ r-l-1≤m:=by
  obtain ⟨current,hp,hd⟩:=destroy_to_path a m ha ht
  have hr:=blocks_path a a current (blocks_initial a) hp
  obtain ⟨l,mid,r,hw,hcost⟩:=blocks_to_window a current hr hd
  have hl:=path_length hp
  have hm:=trace_nonneg a m ha ht
  exact ⟨l,mid,r,hw,by omega⟩
theorem prefix_segment (a:List Int) (lo hi:Int) (hlo:0≤lo ∧ lo≤hi) (hhi:hi≤Zlength a):
    Z.lxor (PrefixXor a hi) (PrefixXor a lo)=(sublist lo hi a).foldl Z.lxor 0:=by
  have he:PrefixXor a hi=Z.lxor (PrefixXor a lo) ((sublist lo hi a).foldl Z.lxor 0):=by
    unfold PrefixXor
    rw[sublist_split 0 hi lo a (by omega) ⟨hlo.2,hhi⟩,fold_xor_append]
  rw[he,xor_cancel]
theorem collapse_nonempty (xs:List Int) (hx:xs≠[]):
    ∃n:Nat,MergePath xs [xs.foldl Z.lxor 0] n ∧ (n:Int)=Zlength xs-1:=by
  cases xs with
  | nil=>exact False.elim (hx rfl)
  | cons x xs=>exact ⟨xs.length,collapse_path x xs,by change (xs.length:Int)=(xs.length+1:Int)-1;omega⟩
theorem blocks_destroy (pre xs ys suf:List Int) (hx:xs≠[]) (hy:ys≠[])
    (hgt:xs.foldl Z.lxor 0>ys.foldl Z.lxor 0):
    DestroyTrace (pre++xs++ys++suf) (Zlength xs+Zlength ys-2):=by
  obtain ⟨n,hp,hn⟩:=collapse_nonempty xs hx
  obtain ⟨m,hq,hm⟩:=collapse_nonempty ys hy
  have hp':MergePath (pre++xs++ys++suf) (pre++[xs.foldl Z.lxor 0]++ys++suf) n:=by
    simpa only[List.append_assoc] using path_frame pre (ys++suf) hp
  have hq':MergePath (pre++[xs.foldl Z.lxor 0]++ys++suf)
      (pre++[xs.foldl Z.lxor 0]++[ys.foldl Z.lxor 0]++suf) m:=path_frame (pre++[xs.foldl Z.lxor 0]) suf hq
  have hh:=path_trans hp' hq'
  have hd:∃i,0≤i ∧ i<Zlength (pre++[xs.foldl Z.lxor 0]++[ys.foldl Z.lxor 0]++suf)-1 ∧
      Znth i (pre++[xs.foldl Z.lxor 0]++[ys.foldl Z.lxor 0]++suf) 0>
      Znth (i+1) (pre++[xs.foldl Z.lxor 0]++[ys.foldl Z.lxor 0]++suf) 0:=by
    have hpre:=Zlength_nonneg pre
    have hsuf:=Zlength_nonneg suf
    refine ⟨Zlength pre,hpre,by simp only[Zlength_app,Zlength_cons,Zlength_nil];omega,?_⟩
    simp only[List.append_assoc,List.singleton_append]
    rw[app_Znth2 0 pre _ (Zlength pre) (by omega),app_Znth2 0 pre _ (Zlength pre+1) (by omega)]
    simpa only[Int.sub_self,show Zlength pre+1-Zlength pre=1 from by omega] using hgt
  have ht:=path_to_destroy hh hd
  have he:((n+m:Nat):Int)=Zlength xs+Zlength ys-2:=by push_cast;omega
  rwa[he] at ht
theorem window_to_trace (a:List Int) (l mid r:Int) (hw:DestructiveWindow a l mid r):
    DestroyTrace a (r-l-1):=by
  obtain ⟨hl,hlm,hmr,hr,hxor⟩:=hw
  let pre:=sublist 0 l a
  let xs:=sublist l (mid+1) a
  let ys:=sublist (mid+1) (r+1) a
  let suf:=sublist (r+1) (Zlength a) a
  have hxl:Zlength xs=mid+1-l:=ListLib.Zlength_sublist _ _ a (by omega) (show _≤Zlength a from by omega)
  have hyl:Zlength ys=r+1-(mid+1):=ListLib.Zlength_sublist _ _ a (by omega) (show _≤Zlength a from by omega)
  have hx:xs≠[]:=by intro he;rw[he,Zlength_nil] at hxl;omega
  have hy:ys≠[]:=by intro he;rw[he,Zlength_nil] at hyl;omega
  have ha:a=pre++xs++ys++suf:=by
    dsimp only[pre,xs,ys,suf]
    conv_lhs=>rw[←sublist_self a (Zlength a) rfl,
      sublist_split 0 (Zlength a) l a (by omega) (by omega),
      sublist_split l (Zlength a) (mid+1) a (by omega) (by omega),
      sublist_split (mid+1) (Zlength a) (r+1) a (by omega) (by omega)]
    rw[List.append_assoc,List.append_assoc]
  have hgt:xs.foldl Z.lxor 0>ys.foldl Z.lxor 0:=by
    rw[prefix_segment a l (mid+1) (by omega) (by omega),prefix_segment a (mid+1) (r+1) (by omega) (by omega)] at hxor
    exact hxor
  have ht:=blocks_destroy pre xs ys suf hx hy hgt
  have he:Zlength xs+Zlength ys-2=r-l-1:=by omega
  rwa[←ha,he] at ht

theorem finished_candidate (a:List Int) (l mid r:Int) (hw:DestructiveWindow a l mid r):
    WindowMoveCandidate a (Zlength a) (Zlength a) (Zlength a+1) (r-l-1):=by
  refine ⟨l,mid,r,hw,Or.inl ?_,rfl⟩
  obtain ⟨hl,hlm,hmr,hr,_⟩:=hw
  omega
theorem search_final_none (a:List Int) (hn:0<Zlength a ∧ Zlength a≤100000)
    (hs:BruteSearchState a (Zlength a) (Zlength a) (Zlength a+1) 2147483647):Spec a (-1):=by
  left
  refine ⟨rfl,?_⟩
  intro m ht
  obtain ⟨l,mid,r,hw,hcost⟩:=trace_to_window a m hn.1 ht
  have hc:=finished_candidate a l mid r hw
  rcases hs with ⟨_,hno⟩|⟨best,⟨hb,_⟩,he⟩
  · exact hno _ hc
  · obtain ⟨ll,mm,rr,hww,_,hcost'⟩:=hb
    obtain ⟨hl,hlm,hmr,hr,_⟩:=hww
    change best=2147483647 at he
    omega
theorem search_final_best (a:List Int) (hn:0<Zlength a) (best:Int) (hb:best≠2147483647)
    (hs:BruteSearchState a (Zlength a) (Zlength a) (Zlength a+1) best):Spec a best:=by
  right
  rcases hs with ⟨he,_⟩|⟨m,⟨hm,hmin⟩,he⟩
  · exact False.elim (hb he)
  obtain ⟨l,mid,r,hw,_,hc⟩:=hm
  refine ⟨m,⟨?_,?_⟩,he⟩
  · rw[hc];exact window_to_trace a l mid r hw
  · intro k hk
    obtain ⟨ll,mm,rr,hww,hcost⟩:=trace_to_window a k hn hk
    have hh:=hmin _ (finished_candidate a ll mm rr hww)
    change m≤k
    change m≤rr-ll-1 at hh
    omega
theorem trace_positive (a:List Int) (ha:0<Zlength a)
    (hs:∀i,0≤i ∧ i+1<Zlength a→Znth i a 0≤Znth (i+1) a 0) (m:Int) (ht:DestroyTrace a m):1≤m:=by
  have hn:=trace_nonneg a m ha ht
  by_contra hh
  have he:m=0:=by omega
  subst m
  obtain ⟨states,hl,hfirst,hsteps,i,hi,hi',hgt⟩:=ht
  rw[hfirst] at hi' hgt
  have hle:=hs i (by omega)
  omega
theorem equal_triple_spec (a:List Int) (i:Int) (hi:1≤i ∧ i+1<Zlength a)
    (hb:∀k,0≤k ∧ k<Zlength a→1≤Znth k a 0)
    (hs:∀k,0≤k ∧ k+1<Zlength a→Znth k a 0≤Znth (k+1) a 0)
    (h1:BitLog (Znth (i-1) a 0)=BitLog (Znth i a 0))
    (h2:BitLog (Znth i a 0)=BitLog (Znth (i+1) a 0)):Spec a 1:=by
  have hx:=hb (i-1) (by omega)
  have hy:=hb i (by omega)
  have hz:=hb (i+1) (by omega)
  have hlt:=equal_bit_xor_lt (Znth (i-1) a 0) (Znth i a 0) (Znth (i+1) a 0) (by omega) (by omega) (by omega) h1 h2
  have hw:DestructiveWindow a (i-1) (i-1) (i+1):=by
    refine ⟨by omega,by omega,by omega,hi.2,?_⟩
    rw[prefix_segment a (i-1) (i-1+1) (by omega) (by omega),
      prefix_segment a (i-1+1) (i+1+1) (by omega) (by omega),
      sublist_single 0 (i-1) a (by omega),Int.sub_add_cancel]
    rw[sublist_split i (i+1+1) (i+1) a (by omega) (by omega),
      sublist_single 0 i a (by omega),sublist_single 0 (i+1) a (by omega)]
    simpa only[List.singleton_append,List.foldl_cons,List.foldl_nil,zero_xor] using hlt
  have ht:=window_to_trace a (i-1) (i-1) (i+1) hw
  have he:i+1-(i-1)-1=1:=by omega
  rw[he] at ht
  exact Or.inr ⟨1,⟨ht,fun m hm=>trace_positive a (by omega) hs m hm⟩,rfl⟩
theorem bitlog_mono (x y:Int) (hx:0<x) (hxy:x≤y):BitLog x≤BitLog y:=by
  have hxl:=Nat.log2_self_le (show x.toNat≠0 from by omega)
  have hyl:x.toNat.log2≤y.toNat.log2:=(Nat.le_log2 (show y.toNat≠0 from by omega)).mpr (by omega)
  change (x.toNat.log2:Int)≤(y.toNat.log2:Int)
  exact_mod_cast hyl
theorem bitlog_bounds (x:Int) (hx:1≤x ∧ x≤1000000000):0≤BitLog x ∧ BitLog x<30:=by
  have hn:x.toNat≠0:=by omega
  have hh:x.toNat.log2<30:=(Nat.log2_lt hn).mpr (by change x.toNat<1073741824;omega)
  change 0≤(x.toNat.log2:Int) ∧ (x.toNat.log2:Int)<30
  omega
theorem no_triple_bound (a:List Int)
    (hb:∀k,0≤k ∧ k<Zlength a→1≤Znth k a 0 ∧ Znth k a 0≤1000000000)
    (hs:∀k,0≤k ∧ k+1<Zlength a→Znth k a 0≤Znth (k+1) a 0)
    (ht:NoEqualBitTriplePrefix a (Zlength a-1)):Zlength a≤60:=by
  have key:∀j:Nat,2*(j:Int)<Zlength a→(j:Int)≤BitLog (Znth (2*j) a 0):=by
    intro j
    induction j with
    | zero=>intro hj;exact (bitlog_bounds _ (hb 0 (by omega))).1
    | succ j ih=>
      intro hj
      have hprev:=ih (by omega)
      have ha:=hb (2*j) (by omega)
      have hb':=hb (2*j+1) (by omega)
      have h01:=bitlog_mono _ _ (by omega) (hs (2*j) (by omega))
      have h12:=bitlog_mono _ _ (by omega) (hs (2*j+1) (by omega))
      have hn:=ht (2*j+1) (by omega)
      rw[show 2*(j:Int)+1-1=2*j from by omega] at hn
      have he:2*((j+1:Nat):Int)=2*(j:Int)+1+1:=by push_cast;ring
      rw[he]
      push_cast
      omega
  by_contra hn
  have hh:=key 30 (by omega)
  have hu:=bitlog_bounds _ (hb 60 (by omega))
  change (30:Int)≤BitLog (Znth 60 a 0) at hh
  omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P067_1415D_xor_gun_lib
