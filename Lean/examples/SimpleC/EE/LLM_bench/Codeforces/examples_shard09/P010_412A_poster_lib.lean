import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib
open AUXLib

def ValidPlan (k:Int) (s:List Int) (plan:List (Int×Int)):Prop:=
  ∃pos:List Int,Zlength pos=Zlength plan+1 ∧ Znth 0 pos 0=k ∧
    (∀j,0≤j ∧ j<Zlength plan →
      let a:=Znth j plan (0,0)
      ((a.1=(-1) ∨ a.1=1) ∧ Znth (j+1) pos 0=Znth j pos 0+a.1 ∧ a.2=0) ∨
      (a.1=0 ∧ Znth (j+1) pos 0=Znth j pos 0)) ∧
    (∀j,0≤j ∧ j<Zlength pos → 1≤Znth j pos 0 ∧ Znth j pos 0≤Zlength s) ∧
    ∀i,0≤i ∧ i<Zlength s → ∃j,0≤j ∧ j<Zlength plan ∧
      Znth j plan (0,0)=(0,Znth i s 0) ∧ Znth j pos 0=i+1
def Pre (_:Int) (_:List Int):Prop:=True
def Spec (k:Int) (s:List Int) (out:List (Int×Int)):Prop:=
  ValidPlan k s out ∧ ∀ys,ValidPlan k s ys → Zlength out≤Zlength ys
def ActionBytes (a:Int×Int) (bytes:List Int):Prop:=
  (a.1=(-1) ∧ a.2=0 ∧ bytes=[76,69,70,84,0]) ∨
  (a.1=1 ∧ a.2=0 ∧ bytes=[82,73,71,72,84,0]) ∨
  (a.1=0 ∧ bytes=[80,82,73,78,84,32,a.2,0])
def LeftAction:Int×Int:=(-1,0)
def RightAction:Int×Int:=(1,0)
def PrintAction (x:Int):Int×Int:=(0,x)
def LeftWalkPlan (k p:Int):List (Int×Int):=List.replicate (k-p).toNat LeftAction
def RightWalkPlan (k p:Int):List (Int×Int):=List.replicate (p-k).toNat RightAction
def ForwardSweepPlan (s:List Int) (next:Int):List (Int×Int):=
  (SumLib.Zrange 1 next).flatMap (fun p=>PrintAction (Znth (p-1) s 0)::if p<Zlength s then [RightAction] else [])
def BackwardSweepPlan (s:List Int) (next:Int):List (Int×Int):=
  (SumLib.Zrange (next+1) (Zlength s+1)).reverse.flatMap (fun p=>PrintAction (Znth (p-1) s 0)::if 1<p then [LeftAction] else [])
def LeftFirstPlan (k:Int) (s:List Int):List (Int×Int):=LeftWalkPlan k 1++ForwardSweepPlan s (Zlength s+1)
def RightFirstPlan (k:Int) (s:List Int):List (Int×Int):=RightWalkPlan k (Zlength s)++BackwardSweepPlan s 0
def ActionSlotBridge (a:Int×Int) (before after:List Int):Prop:=
  Zlength before=8 ∧ ∃bytes,ActionBytes a bytes ∧ after=bytes++sublist (Zlength bytes) 8 before
def SolverOutputBridge (capacity:Int) (plan:List (Int×Int)) (ret:Int) (before after:List (List Int)):Prop:=
  ret=Zlength plan ∧ Zlength before=capacity ∧ Zlength after=capacity ∧
  (∀i,0≤i ∧ i<ret → ActionSlotBridge (Znth i plan (0,0)) (Znth i before []) (Znth i after [])) ∧
  ∀i,ret≤i ∧ i<capacity → Znth i after []=Znth i before []

inductive Route (n:Int):Int→List (Int×Int)→Int→List Int→List (Int×Int)→Prop
  | nil (p:Int) (hp:1≤p ∧ p≤n):Route n p [] p [p] []
  | move (p d:Int) (rest:List (Int×Int)) (q:Int) (pos:List Int) (prints:List (Int×Int))
      (hp:1≤p ∧ p≤n) (hd:d=(-1) ∨ d=1) (hpd:1≤p+d ∧ p+d≤n)
      (tail:Route n (p+d) rest q pos prints):Route n p ((d,0)::rest) q (p::pos) prints
  | print (p x:Int) (rest:List (Int×Int)) (q:Int) (pos:List Int) (prints:List (Int×Int))
      (hp:1≤p ∧ p≤n) (tail:Route n p rest q pos prints):
      Route n p ((0,x)::rest) q (p::pos) ((p,x)::prints)
theorem route_append (n p q r:Int) (a b:List (Int×Int)) (pa pb:List Int) (xa xb:List (Int×Int))
    (ha:Route n p a q pa xa) (hb:Route n q b r pb xb):
    ∃pos,Route n p (a++b) r pos (xa++xb):=by
  induction ha with
  | nil p hp => exact ⟨pb,hb⟩
  | move p d rest q pos prints hp hd hpd ht ih =>
    obtain ⟨pp,hh⟩:=ih hb
    exact ⟨p::pp,.move p d _ r pp _ hp hd hpd hh⟩
  | print p x rest q pos prints hp ht ih =>
    obtain ⟨pp,hh⟩:=ih hb
    exact ⟨p::pp,.print p x _ r pp _ hp hh⟩
theorem route_length {n p q:Int} {plan:List (Int×Int)} {pos:List Int} {prints:List (Int×Int)}
    (h:Route n p plan q pos prints):Zlength pos=Zlength plan+1:=by
  induction h with
  | nil => rfl
  | move _ _ _ _ _ _ _ _ _ _ ih => simp only[Zlength_cons];omega
  | print _ _ _ _ _ _ _ _ ih => simp only[Zlength_cons];omega
theorem route_start {n p q:Int} {plan:List (Int×Int)} {pos:List Int} {prints:List (Int×Int)}
    (h:Route n p plan q pos prints):Znth 0 pos 0=p:=by cases h <;> rfl
theorem route_bounds {n p q:Int} {plan:List (Int×Int)} {pos:List Int} {prints:List (Int×Int)}
    (h:Route n p plan q pos prints):∀j,0≤j ∧ j<Zlength pos → 1≤Znth j pos 0 ∧ Znth j pos 0≤n:=by
  induction h with
  | nil p hp =>
    intro j hj
    have hz:j=0:=by simp only[Zlength_cons,Zlength_nil] at hj;omega
    simpa only[hz,Znth0_cons] using hp
  | move p d rest q pos prints hp hd hpd ht ih =>
    intro j hj
    by_cases hz:j=0
    · simpa only[hz,Znth0_cons] using hp
    · rw[Znth_cons 0 j p pos (by omega)]
      apply ih;simp only[Zlength_cons] at hj;omega
  | print p x rest q pos prints hp ht ih =>
    intro j hj
    by_cases hz:j=0
    · simpa only[hz,Znth0_cons] using hp
    · rw[Znth_cons 0 j p pos (by omega)]
      apply ih;simp only[Zlength_cons] at hj;omega

def TraceSteps (plan:List (Int×Int)) (pos:List Int):Prop:=
  ∀j,0≤j ∧ j<Zlength plan →
    let a:=Znth j plan (0,0)
    ((a.1=(-1) ∨ a.1=1) ∧ Znth (j+1) pos 0=Znth j pos 0+a.1 ∧ a.2=0) ∨
    (a.1=0 ∧ Znth (j+1) pos 0=Znth j pos 0)
theorem route_steps {n p q:Int} {plan:List (Int×Int)} {pos:List Int} {prints:List (Int×Int)}
    (h:Route n p plan q pos prints):TraceSteps plan pos:=by
  induction h with
  | nil p hp => intro j hj;simp only[Zlength_nil] at hj;omega
  | move p d rest q pos prints hp hd hpd ht ih =>
    intro j hj
    by_cases hz:j=0
    · subst j
      change ((d=(-1) ∨ d=1) ∧ Znth 0 pos 0=p+d ∧ (0:Int)=0) ∨ _
      exact Or.inl ⟨hd,route_start ht,rfl⟩
    · have hh:=ih (j-1) (by simp only[Zlength_cons] at hj;omega)
      dsimp only at hh ⊢
      rw[Znth_cons (0,0) j (d,0) rest (by omega),Znth_cons 0 (j+1) p pos (by omega),
        Znth_cons 0 j p pos (by omega),Int.add_sub_cancel]
      simpa only[Int.sub_add_cancel] using hh
  | print p x rest q pos prints hp ht ih =>
    intro j hj
    by_cases hz:j=0
    · subst j
      change _ ∨ ((0:Int)=0 ∧ Znth 0 pos 0=p)
      exact Or.inr ⟨rfl,route_start ht⟩
    · have hh:=ih (j-1) (by simp only[Zlength_cons] at hj;omega)
      dsimp only at hh ⊢
      rw[Znth_cons (0,0) j (0,x) rest (by omega),Znth_cons 0 (j+1) p pos (by omega),
        Znth_cons 0 j p pos (by omega),Int.add_sub_cancel]
      simpa only[Int.sub_add_cancel] using hh
theorem route_print_slot {n p q:Int} {plan:List (Int×Int)} {pos:List Int} {prints:List (Int×Int)}
    (h:Route n p plan q pos prints) (a:Int×Int) (ha:a∈prints):
    ∃j,0≤j ∧ j<Zlength plan ∧ Znth j plan (0,0)=(0,a.2) ∧ Znth j pos 0=a.1:=by
  induction h with
  | nil => cases ha
  | move p d rest q pos prints hp hd hpd ht ih =>
    obtain ⟨j,hj,hjl,hact,hpos⟩:=ih ha
    refine ⟨j+1,by omega,by simp only[Zlength_cons];omega,?_,?_⟩
    · rw[Znth_cons (0,0) (j+1) (d,0) rest (by omega),Int.add_sub_cancel];exact hact
    · rw[Znth_cons 0 (j+1) p pos (by omega),Int.add_sub_cancel];exact hpos
  | print p x rest q pos prints hp ht ih =>
    rcases List.mem_cons.mp ha with he|hm
    · subst a
      exact ⟨0,le_refl _,by simp only[Zlength_cons];have:=Zlength_nonneg rest;omega,rfl,rfl⟩
    · obtain ⟨j,hj,hjl,hact,hpos⟩:=ih hm
      refine ⟨j+1,by omega,by simp only[Zlength_cons];omega,?_,?_⟩
      · rw[Znth_cons (0,0) (j+1) (0,x) rest (by omega),Int.add_sub_cancel];exact hact
      · rw[Znth_cons 0 (j+1) p pos (by omega),Int.add_sub_cancel];exact hpos
theorem route_valid (s:List Int) (p q:Int) (plan:List (Int×Int)) (pos:List Int) (prints:List (Int×Int))
    (h:Route (Zlength s) p plan q pos prints)
    (hall:∀i,0≤i ∧ i<Zlength s → (i+1,Znth i s 0)∈prints):ValidPlan p s plan:=by
  exact ⟨pos,route_length h,route_start h,route_steps h,route_bounds h,
    fun i hi=>route_print_slot h (i+1,Znth i s 0) (hall i hi)⟩
theorem left_repeat_route (n p:Int) (m:Nat) (hp:1≤p ∧ p≤n) (hm:1≤p-(m:Int)):
    ∃pos,Route n p (List.replicate m LeftAction) (p-(m:Int)) pos []:=by
  induction m generalizing p with
  | zero => exact ⟨[p],by simpa only[Nat.cast_zero,Int.sub_zero] using Route.nil p hp⟩
  | succ m ih =>
    obtain ⟨pos,ht⟩:=ih (p-1) (by omega) (by omega)
    have he:p-(m+1:Nat)=p-1-(m:Int):=by omega
    rw[he]
    exact ⟨p::pos,.move p (-1) _ _ pos [] hp (Or.inl rfl) (by omega) (by simpa only[Int.add_neg] using ht)⟩
theorem right_repeat_route (n p:Int) (m:Nat) (hp:1≤p ∧ p≤n) (hm:p+(m:Int)≤n):
    ∃pos,Route n p (List.replicate m RightAction) (p+(m:Int)) pos []:=by
  induction m generalizing p with
  | zero => exact ⟨[p],by simpa only[Nat.cast_zero,Int.add_zero] using Route.nil p hp⟩
  | succ m ih =>
    obtain ⟨pos,ht⟩:=ih (p+1) (by omega) (by omega)
    have he:p+(m+1:Nat)=p+1+(m:Int):=by omega
    rw[he]
    exact ⟨p::pos,.move p 1 _ _ pos [] hp (Or.inr rfl) (by omega) ht⟩

def forwardPiece (s:List Int) (p:Int):List (Int×Int):=
  PrintAction (Znth (p-1) s 0)::if p<Zlength s then [RightAction] else []
def backwardPiece (s:List Int) (p:Int):List (Int×Int):=
  PrintAction (Znth (p-1) s 0)::if 1<p then [LeftAction] else []
theorem forward_aux_route (s:List Int) (lo:Int) (m:Nat)
    (hlo:1≤lo ∧ lo≤Zlength s) (hm:lo+(m:Int)≤Zlength s+1):
    ∃q pos,Route (Zlength s) lo ((SumLib.Zrange_aux lo m).flatMap (forwardPiece s)) q pos
      ((SumLib.Zrange_aux lo m).map (fun p=>(p,Znth (p-1) s 0))):=by
  induction m generalizing lo with
  | zero => exact ⟨lo,[lo],.nil lo hlo⟩
  | succ m ih =>
    by_cases hlt:lo<Zlength s
    · obtain ⟨q,pos,ht⟩:=ih (lo+1) (by omega) (by omega)
      refine ⟨q,lo::lo::pos,?_⟩
      simp only[SumLib.Zrange_aux,List.flatMap_cons,List.map_cons,forwardPiece,if_pos hlt,List.cons_append,List.nil_append]
      apply Route.print _ _ _ _ _ _ hlo
      exact Route.move lo 1 _ q pos _ hlo (Or.inr rfl) (by omega) ht
    · have hz:m=0:=by omega
      subst m
      refine ⟨lo,[lo,lo],?_⟩
      simp only[SumLib.Zrange_aux,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
        forwardPiece,if_neg hlt,List.append_nil]
      exact .print lo _ [] lo [lo] [] hlo (.nil lo hlo)
theorem backward_piece_route (s:List Int) (n p:Int) (hp:1≤p ∧ p≤n):
    ∃pos,Route n p (backwardPiece s p) (if 1<p then p-1 else p) pos [(p,Znth (p-1) s 0)]:=by
  by_cases hlt:1<p
  · refine ⟨[p,p,p-1],?_⟩
    simp only[backwardPiece,if_pos hlt]
    apply Route.print _ _ _ _ _ _ hp
    apply Route.move p (-1) [] (p-1) [p-1] [] hp (Or.inl rfl) (by omega)
    simpa only[Int.add_neg] using Route.nil (p-1) (by omega:1≤p-1 ∧ p-1≤n)
  · refine ⟨[p,p],?_⟩
    simp only[backwardPiece,if_neg hlt]
    exact .print p _ [] p [p] [] hp (.nil p hp)
theorem backward_aux_route (s:List Int) (n lo:Int) (m:Nat) (hlo:1≤lo) (hm:lo+(m:Int)≤n):
    ∃pos,Route n (lo+(m:Int)) ((SumLib.Zrange_aux lo (m+1)).reverse.flatMap (backwardPiece s))
      (if 1<lo then lo-1 else lo) pos
      ((SumLib.Zrange_aux lo (m+1)).reverse.map (fun p=>(p,Znth (p-1) s 0))):=by
  induction m generalizing lo with
  | zero =>
    simpa only[Nat.cast_zero,Int.add_zero,SumLib.Zrange_aux,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil] using
      backward_piece_route s n lo ⟨hlo,by omega⟩
  | succ m ih =>
    obtain ⟨pos,ht⟩:=ih (lo+1) (by omega) (by omega)
    have he:(if 1<lo+1 then lo+1-1 else lo+1)=lo:=by rw[if_pos (by omega),Int.add_sub_cancel]
    rw[he] at ht
    obtain ⟨pos',hlast⟩:=backward_piece_route s n lo ⟨hlo,by omega⟩
    obtain ⟨pp,hh⟩:=route_append n (lo+1+(m:Int)) lo (if 1<lo then lo-1 else lo) _ _ pos pos' _ _ ht hlast
    refine ⟨pp,?_⟩
    have hp:lo+((m+1:Nat):Int)=lo+1+(m:Int):=by omega
    rw[hp]
    simpa only[SumLib.Zrange_aux,List.reverse_cons,List.flatMap_append,List.map_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil] using hh
theorem left_first_valid (k:Int) (s:List Int) (hk:1≤k ∧ k≤Zlength s):ValidPlan k s (LeftFirstPlan k s):=by
  obtain ⟨lp,hl⟩:=left_repeat_route (Zlength s) k (k-1).toNat hk (by omega)
  have hlend:k-((k-1).toNat:Int)=1:=by omega
  rw[hlend] at hl
  obtain ⟨q,fp,hf⟩:=forward_aux_route s 1 s.length (by omega) (by simp only[Zlength,Int.ofNat_eq_coe];omega)
  obtain ⟨pos,h⟩:=route_append (Zlength s) k 1 q _ _ lp fp [] _ hl hf
  have hlen:(Zlength s+1-1).toNat=s.length:=by simp only[Int.add_sub_cancel,Zlength,Int.ofNat_eq_coe,Int.toNat_natCast]
  have hplan:LeftFirstPlan k s=List.replicate (k-1).toNat LeftAction++(SumLib.Zrange_aux 1 s.length).flatMap (forwardPiece s):=by
    unfold LeftFirstPlan LeftWalkPlan ForwardSweepPlan SumLib.Zrange
    rw[hlen];rfl
  rw[hplan]
  apply route_valid s k q _ pos _ h
  intro i hi
  apply List.mem_map.mpr
  refine ⟨i+1,?_,?_⟩
  · apply (SumLib.In_Zrange_aux s.length 1 (i+1)).mpr
    simp only[Zlength,Int.ofNat_eq_coe] at hi ⊢;omega
  · rw[Int.add_sub_cancel]
theorem right_first_valid (k:Int) (s:List Int) (hk:1≤k ∧ k≤Zlength s):ValidPlan k s (RightFirstPlan k s):=by
  have hn:0<s.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hk;omega
  obtain ⟨rp,hr⟩:=right_repeat_route (Zlength s) k (Zlength s-k).toNat hk (by omega)
  have hrend:k+((Zlength s-k).toNat:Int)=Zlength s:=by omega
  rw[hrend] at hr
  obtain ⟨bp,hb⟩:=backward_aux_route s (Zlength s) 1 (s.length-1) (by omega) (by simp only[Zlength,Int.ofNat_eq_coe];omega)
  have hstart:1+((s.length-1:Nat):Int)=Zlength s:=by simp only[Zlength,Int.ofNat_eq_coe];omega
  have hcount:s.length-1+1=s.length:=by omega
  rw[hstart,hcount] at hb
  obtain ⟨pos,h⟩:=route_append (Zlength s) k (Zlength s) _ _ _ rp bp [] _ hr hb
  have hplan:RightFirstPlan k s=List.replicate (Zlength s-k).toNat RightAction++
      (SumLib.Zrange_aux 1 s.length).reverse.flatMap (backwardPiece s):=by
    unfold RightFirstPlan RightWalkPlan BackwardSweepPlan SumLib.Zrange
    simp only[Int.zero_add,Int.add_sub_cancel,Zlength,Int.toNat_ofNat]
    rfl
  rw[hplan]
  apply route_valid s k _ _ pos _ h
  intro i hi
  apply List.mem_map.mpr
  refine ⟨i+1,?_,?_⟩
  · apply List.mem_reverse.mpr
    apply (SumLib.In_Zrange_aux s.length 1 (i+1)).mpr
    simp only[Zlength,Int.ofNat_eq_coe] at hi ⊢;omega
  · rw[Int.add_sub_cancel]

def moveWeight (a:Int×Int):Int:=|a.1|
def printWeight (a:Int×Int):Int:=if a.1=0 then 1 else 0
def MoveCost (plan:List (Int×Int)):Int:=(plan.map moveWeight).sum
def PrintCost (plan:List (Int×Int)):Int:=(plan.map printWeight).sum
theorem sum_nonneg (xs:List Int) (h:∀x∈xs,0≤x):0≤xs.sum:=by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    exact add_nonneg (h x (List.mem_cons_self ..)) (ih (fun y hy=>h y (List.mem_cons_of_mem x hy)))
theorem move_nonneg (plan:List (Int×Int)):0≤MoveCost plan:=by
  apply sum_nonneg
  intro x hx
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
  exact abs_nonneg a.1
theorem move_append (a b:List (Int×Int)):MoveCost (a++b)=MoveCost a+MoveCost b:=by
  simp only[MoveCost,List.map_append,List.sum_append]
theorem action_account (plan:List (Int×Int)) (h:∀a∈plan,a.1=(-1) ∨ a.1=0 ∨ a.1=1):
    Zlength plan=MoveCost plan+PrintCost plan:=by
  induction plan with
  | nil => rfl
  | cons a tail ih =>
    have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
    have ha:=h a (List.mem_cons_self ..)
    change Zlength tail+1=(moveWeight a+MoveCost tail)+(printWeight a+PrintCost tail)
    rcases ha with ha|ha|ha <;> simp only[moveWeight,printWeight,ha] <;> norm_num only[abs_neg,abs_one,abs_zero,if_true,if_false] <;> omega
theorem getD_in {A:Type} (xs:List A) (d:A) {i:Nat} (hi:i<xs.length):xs.getD i d=xs[i]:=by
  simp only[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
def NatTrace (plan:List (Int×Int)) (pos:List Int):Prop:=
  pos.length=plan.length+1 ∧ ∀j:Nat,j<plan.length → |pos.getD (j+1) 0-pos.getD j 0|=moveWeight (plan.getD j (0,0))
theorem trace_nat (plan:List (Int×Int)) (pos:List Int) (hl:Zlength pos=Zlength plan+1)
    (hs:TraceSteps plan pos):NatTrace plan pos:=by
  refine ⟨by simp only[Zlength,Int.ofNat_eq_coe] at hl;omega,?_⟩
  intro j hj
  have h:=hs j ⟨by omega,by simp only[Zlength,Int.ofNat_eq_coe];omega⟩
  dsimp only at h
  have hn:((j:Int)+1).toNat=j+1:=by omega
  simp only[Znth,Int.toNat_natCast,hn] at h
  rcases h with ⟨hd,he,hx⟩|⟨hd,he⟩
  · rw[he];unfold moveWeight;congr 1;omega
  · rw[he];simp only[Int.sub_self,moveWeight,hd,abs_zero]
theorem trace_distance (plan:List (Int×Int)) (pos:List Int) (h:NatTrace plan pos):
    ∀q:Nat,q≤plan.length → |pos.getD q 0-pos.getD 0 0|≤MoveCost (plan.take q):=by
  intro q
  induction q with
  | zero => intro _;simp only[Int.sub_self,abs_zero,List.take_zero,MoveCost,List.map_nil,List.sum_nil];omega
  | succ q ih =>
    intro hq
    have hql:q<plan.length:=by omega
    have ht:=ih (by omega)
    have hd:=h.2 q hql
    have he:pos.getD (q+1) 0-pos.getD 0 0=(pos.getD (q+1) 0-pos.getD q 0)+(pos.getD q 0-pos.getD 0 0):=by omega
    rw[he,List.take_succ_eq_append_getElem hql,move_append]
    have hsingle : MoveCost ([plan[q]]) = moveWeight (plan[q]) := by simp only[MoveCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw[hsingle]
    have hab:=abs_add_le (pos.getD (q+1) 0-pos.getD q 0) (pos.getD q 0-pos.getD 0 0)
    rw[hd,getD_in plan (0,0) hql] at hab
    omega
theorem getD_drop {A:Type} (xs:List A) (i j:Nat) (d:A):(xs.drop i).getD j d=xs.getD (i+j) d:=by
  simp only[List.getD_eq_getElem?_getD,List.getElem?_drop]
theorem trace_drop (plan:List (Int×Int)) (pos:List Int) (h:NatTrace plan pos) (lo:Nat) (hl:lo≤plan.length):
    NatTrace (plan.drop lo) (pos.drop lo):=by
  refine ⟨by simp only[List.length_drop];have:=h.1;omega,?_⟩
  intro j hj
  have hst:=h.2 (j+lo) (by simp only[List.length_drop] at hj;omega)
  simpa only[getD_drop,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hst
theorem trace_between (plan:List (Int×Int)) (pos:List Int) (h:NatTrace plan pos) (lo hi:Nat)
    (hb:lo≤hi ∧ hi≤plan.length):
    |pos.getD hi 0-pos.getD lo 0|≤MoveCost ((plan.drop lo).take (hi-lo)):=by
  have hh:=trace_distance (plan.drop lo) (pos.drop lo) (trace_drop plan pos h lo (by omega)) (hi-lo)
    (by simp only[List.length_drop];omega)
  simpa only[getD_drop,Nat.add_zero,Nat.add_sub_cancel' hb.1] using hh
theorem move_split (plan:List (Int×Int)) (lo hi:Nat) (hb:lo≤hi):
    MoveCost plan=MoveCost (plan.take lo)+MoveCost ((plan.drop lo).take (hi-lo))+MoveCost (plan.drop hi):=by
  have hs:plan=plan.take lo++(plan.drop lo).take (hi-lo)++plan.drop hi:=by
    rw[List.append_assoc,←show (plan.drop lo).drop (hi-lo)=plan.drop hi from by rw[List.drop_drop,Nat.add_sub_cancel' hb],
      List.take_append_drop,List.take_append_drop]
  calc
    MoveCost plan=MoveCost (plan.take lo++(plan.drop lo).take (hi-lo)++plan.drop hi):=congrArg MoveCost hs
    _=_:=by rw[move_append,move_append]

def printLocations:List (Int×Int)→List Int→List Int
  | [],_=>[]
  | _,[]=>[]
  | a::tail,p::ps=>if a.1=0 then p::printLocations tail ps else printLocations tail ps
theorem locations_length (plan:List (Int×Int)) (pos:List Int) (hl:pos.length=plan.length+1):
    Zlength (printLocations plan pos)=PrintCost plan:=by
  induction plan generalizing pos with
  | nil => cases pos <;> rfl
  | cons a tail ih =>
    cases pos with
    | nil => simp only[List.length_nil,List.length_cons] at hl;omega
    | cons p ps =>
      have ht:=ih ps (by simp only[List.length_cons] at hl;omega)
      by_cases hz:a.1=0
      · simp only[printLocations,if_pos hz,Zlength_cons,PrintCost,List.map_cons,List.sum_cons,printWeight,if_pos hz] at ht ⊢
        omega
      · simp only[printLocations,if_neg hz,PrintCost,List.map_cons,List.sum_cons,printWeight,if_neg hz,zero_add]
        exact ht
theorem locations_mem (plan:List (Int×Int)) (pos:List Int) (j:Nat)
    (hl:pos.length=plan.length+1) (hj:j<plan.length) (ha:(plan.getD j (0,0)).1=0):
    pos.getD j 0∈printLocations plan pos:=by
  induction plan generalizing pos j with
  | nil => simp only[List.length_nil] at hj;omega
  | cons a tail ih =>
    cases pos with
    | nil => simp only[List.length_nil,List.length_cons] at hl;omega
    | cons p ps =>
      cases j with
      | zero =>
        change a.1=0 at ha
        simp only[printLocations,if_pos ha,List.getD_cons_zero,List.mem_cons_self]
      | succ j =>
        have hm:=ih ps j (by simp only[List.length_cons] at hl;omega)
          (by simp only[List.length_cons] at hj;omega) ha
        change ps.getD j 0∈_
        by_cases hz:a.1=0
        · rw[printLocations,if_pos hz];exact List.mem_cons_of_mem p hm
        · rw[printLocations,if_neg hz];exact hm
theorem range_length (lo hi:Int) (h:lo≤hi):Zlength (SumLib.Zrange lo hi)=hi-lo:=by
  have aux:∀m:Nat,∀a:Int,Zlength (SumLib.Zrange_aux a m)=(m:Int):=by
    intro m
    induction m with
    | zero => intro a;rfl
    | succ m ih => intro a;rw[SumLib.Zrange_aux,Zlength_cons,ih];omega
  rw[SumLib.Zrange,aux,Int.toNat_of_nonneg (by omega)]
theorem print_lower_bound (k:Int) (s:List Int) (plan:List (Int×Int)) (hv:ValidPlan k s plan):
    Zlength s≤PrintCost plan:=by
  obtain ⟨pos,hl,hstart,hs,hbounds,hcover⟩:=hv
  have hln:pos.length=plan.length+1:=by simp only[Zlength,Int.ofNat_eq_coe] at hl;omega
  have hsub:(SumLib.Zrange 1 (Zlength s+1)).toFinset⊆(printLocations plan pos).toFinset:=by
    intro x hx
    have hx':=(SumLib.In_Zrange 1 (Zlength s+1) x).mpr (List.mem_toFinset.mp hx)
    obtain ⟨j,hj,hjl,ha,hpos⟩:=hcover (x-1) (by omega)
    have hja:j.toNat<plan.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hjl;omega
    have hzero:(plan.getD j.toNat (0,0)).1=0:=by change (Znth j plan (0,0)).1=0;rw[ha]
    have hm:=locations_mem plan pos j.toNat hln hja hzero
    apply List.mem_toFinset.mpr
    have he:pos.getD j.toNat 0=x:=by simpa only[Int.sub_add_cancel] using hpos
    rwa[he] at hm
  have hc:=le_trans (Finset.card_le_card hsub) (List.toFinset_card_le (l:=printLocations plan pos))
  rw[List.toFinset_card_of_nodup (SumLib.NoDup_Zrange 1 (Zlength s+1))] at hc
  have hr:=range_length 1 (Zlength s+1) (by have:=Zlength_nonneg s;omega)
  have hp:=locations_length plan pos hln
  simp only[Zlength,Int.ofNat_eq_coe] at hc hr hp ⊢
  omega
theorem move_lower_bound (k:Int) (s:List Int) (plan:List (Int×Int)) (hk:1≤k ∧ k≤Zlength s)
    (hv:ValidPlan k s plan):Zlength s-1+min (k-1) (Zlength s-k)≤MoveCost plan:=by
  obtain ⟨pos,hl,hstart,hs,hbounds,hcover⟩:=hv
  have ht:=trace_nat plan pos hl hs
  obtain ⟨l,hl0,hll,hal,hpl⟩:=hcover 0 (by omega)
  obtain ⟨r,hr0,hrl,har,hpr⟩:=hcover (Zlength s-1) (by omega)
  have hln:l.toNat≤plan.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hll;omega
  have hrn:r.toNat≤plan.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hrl;omega
  have hpl':pos.getD l.toNat 0=1:=by simpa only[Int.zero_add] using hpl
  have hpr':pos.getD r.toNat 0=Zlength s:=by simpa only[Int.sub_add_cancel] using hpr
  have hs':pos.getD 0 0=k:=hstart
  have hminl:=min_le_left (k-1) (Zlength s-k)
  have hminr:=min_le_right (k-1) (Zlength s-k)
  by_cases hle:l.toNat≤r.toNat
  · have hto:=trace_distance plan pos ht l.toNat hln
    have hac:=trace_between plan pos ht l.toNat r.toNat ⟨hle,hrn⟩
    rw[hpl',hs',abs_of_nonpos (by omega)] at hto
    rw[hpr',hpl',abs_of_nonneg (by omega)] at hac
    have he:=move_split plan l.toNat r.toNat hle
    have htail:=move_nonneg (plan.drop r.toNat)
    omega
  · have hle':r.toNat≤l.toNat:=by omega
    have hto:=trace_distance plan pos ht r.toNat hrn
    have hac:=trace_between plan pos ht r.toNat l.toNat ⟨hle',hln⟩
    rw[hpr',hs',abs_of_nonneg (by omega)] at hto
    rw[hpl',hpr',abs_of_nonpos (by omega)] at hac
    have he:=move_split plan r.toNat l.toNat hle'
    have htail:=move_nonneg (plan.drop l.toNat)
    omega
theorem plan_lower_bound (k:Int) (s:List Int) (plan:List (Int×Int)) (hk:1≤k ∧ k≤Zlength s)
    (hv:ValidPlan k s plan):2*Zlength s-1+min (k-1) (Zlength s-k)≤Zlength plan:=by
  have hm:=move_lower_bound k s plan hk hv
  have hp:=print_lower_bound k s plan hv
  have ha:∀a∈plan,a.1=(-1) ∨ a.1=0 ∨ a.1=1:=by
    obtain ⟨pos,hl,hstart,hs,hbounds,hcover⟩:=hv
    have hf:Forall (fun a:Int×Int=>a.1=(-1) ∨ a.1=0 ∨ a.1=1) plan:=(Forall_Znth _ (0,0) plan).mpr (by
      intro j hj
      have hh:=hs j hj
      dsimp only at hh
      rcases hh with ⟨hd,_,_⟩|⟨hd,_⟩
      · rcases hd with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl hd))
    exact fun a h=>hf.mem h
  have hc:=action_account plan ha
  omega

theorem forward_aux_length (s:List Int) (m:Nat) : ∀lo:Int,1≤lo ∧ lo≤Zlength s →
    lo+(m:Int)=Zlength s+1 →
    Zlength ((SumLib.Zrange_aux lo m).flatMap (forwardPiece s))=2*(m:Int)-1:=by
  induction m with
  | zero => intro lo hlo hspan;omega
  | succ m ih =>
    intro lo hlo hspan
    by_cases hlt:lo<Zlength s
    · have ht:=ih (lo+1) (by omega) (by omega)
      simp only[SumLib.Zrange_aux,List.flatMap_cons,forwardPiece,if_pos hlt,List.cons_append,List.nil_append,Zlength_cons]
      change Zlength ((SumLib.Zrange_aux (lo+1) m).flatMap (forwardPiece s))+1+1=2*((m+1:Nat):Int)-1
      omega
    · have hm:m=0:=by omega
      subst m
      simp only[SumLib.Zrange_aux,List.flatMap_cons,List.flatMap_nil,forwardPiece,if_neg hlt,List.append_nil,Zlength_cons,Zlength_nil]
      norm_num
theorem backward_aux_length (s:List Int) (m:Nat):∀lo:Int,1≤lo →
    Zlength ((SumLib.Zrange_aux lo (m+1)).reverse.flatMap (backwardPiece s))=
      2*((m+1:Nat):Int)-(if 1<lo then 0 else 1):=by
  induction m with
  | zero =>
    intro lo hlo
    by_cases hlt:1<lo
    · simp only[SumLib.Zrange_aux,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,backwardPiece,if_pos hlt,Zlength_cons,Zlength_nil];norm_num
    · simp only[SumLib.Zrange_aux,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,backwardPiece,if_neg hlt,Zlength_cons,Zlength_nil];norm_num
  | succ m ih =>
    intro lo hlo
    have ht:=ih (lo+1) (by omega)
    have hlt:1<lo+1:=by omega
    rw[if_pos hlt] at ht
    rw[SumLib.Zrange_aux,List.reverse_cons]
    rw[List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Zlength_app,ht]
    by_cases hh:1<lo
    · simp only[backwardPiece,if_pos hh,Zlength_cons,Zlength_nil];omega
    · simp only[backwardPiece,if_neg hh,Zlength_cons,Zlength_nil];omega
theorem forward_sweep_length (s:List Int) (hs:1≤Zlength s):
    Zlength (ForwardSweepPlan s (Zlength s+1))=2*Zlength s-1:=by
  have ht:=forward_aux_length s s.length 1 (by omega) (by simp only[Zlength,Int.ofNat_eq_coe];omega)
  simpa only[ForwardSweepPlan,SumLib.Zrange,Int.add_sub_cancel,Zlength,Int.ofNat_eq_coe,Int.toNat_natCast,forwardPiece] using ht
theorem backward_sweep_length (s:List Int) (hs:1≤Zlength s):
    Zlength (BackwardSweepPlan s 0)=2*Zlength s-1:=by
  have he:s.length-1+1=s.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hs;omega
  have ht:=backward_aux_length s (s.length-1) 1 (by omega)
  rw[he] at ht
  simpa only[BackwardSweepPlan,SumLib.Zrange,Int.zero_add,Int.add_sub_cancel,Zlength,Int.ofNat_eq_coe,Int.toNat_natCast,backwardPiece,lt_self_iff_false,ite_false] using ht
theorem left_first_length (k:Int) (s:List Int) (hk:1≤k ∧ k≤Zlength s):
    Zlength (LeftFirstPlan k s)=2*Zlength s-1+(k-1):=by
  rw[LeftFirstPlan,Zlength_app,forward_sweep_length s (by omega)]
  have hw:Zlength (LeftWalkPlan k 1)=k-1:=by
    simp only[LeftWalkPlan,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg (by omega : 0≤k-1)]
  rw[hw];omega
theorem right_first_length (k:Int) (s:List Int) (hk:1≤k ∧ k≤Zlength s):
    Zlength (RightFirstPlan k s)=2*Zlength s-1+(Zlength s-k):=by
  rw[RightFirstPlan,Zlength_app,backward_sweep_length s (by omega)]
  have hw:Zlength (RightWalkPlan k (Zlength s))=Zlength s-k:=by
    have hpos:0≤(s.length:Int)-k:=by simp only[Zlength,Int.ofNat_eq_coe] at hk;omega
    simp only[RightWalkPlan,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg hpos]
  rw[hw];omega
theorem left_first_spec (k:Int) (s:List Int) (hk:1≤k ∧ k≤Zlength s) (hleft:k-1≤Zlength s-k):
    Spec k s (LeftFirstPlan k s):=by
  refine ⟨left_first_valid k s hk,?_⟩
  intro ys hy
  have hh:=plan_lower_bound k s ys hk hy
  rw[min_eq_left hleft] at hh
  rwa[left_first_length k s hk]
theorem right_first_spec (k:Int) (s:List Int) (hk:1≤k ∧ k≤Zlength s) (hright:Zlength s-k≤k-1):
    Spec k s (RightFirstPlan k s):=by
  refine ⟨right_first_valid k s hk,?_⟩
  intro ys hy
  have hh:=plan_lower_bound k s ys hk hy
  rw[min_eq_right hright] at hh
  rwa[right_first_length k s hk]

theorem left_walk_step (k p:Int) (hp:p≤k):LeftWalkPlan k (p-1)=LeftWalkPlan k p++[LeftAction]:=by
  have hn:(k-(p-1)).toNat=(k-p).toNat+1:=by omega
  simp only[LeftWalkPlan,hn,List.replicate_add,List.replicate_one]
theorem right_walk_step (k p:Int) (hp:k≤p):RightWalkPlan k (p+1)=RightWalkPlan k p++[RightAction]:=by
  have hn:(p+1-k).toNat=(p-k).toNat+1:=by omega
  simp only[RightWalkPlan,hn,List.replicate_add,List.replicate_one]
theorem range_snoc (lo hi:Int) (h:lo≤hi):SumLib.Zrange lo (hi+1)=SumLib.Zrange lo hi++[hi]:=by
  have hn:(hi+1-lo).toNat=(hi-lo).toNat+1:=by omega
  have he:lo+Int.ofNat (hi-lo).toNat=hi:=by simp only[Int.ofNat_eq_coe,Int.toNat_of_nonneg (by omega : 0≤hi-lo)];omega
  simp only[SumLib.Zrange,hn,SumLib.Zrange_aux_app,he,SumLib.Zrange_aux]
theorem range_cons (lo hi:Int) (h:lo<hi):SumLib.Zrange lo hi=lo::SumLib.Zrange (lo+1) hi:=by
  have hn:(hi-lo).toNat=(hi-(lo+1)).toNat+1:=by omega
  simp only[SumLib.Zrange,hn,SumLib.Zrange_aux]
theorem forward_step (s:List Int) (p:Int) (hp:1≤p):
    ForwardSweepPlan s (p+1)=ForwardSweepPlan s p++[PrintAction (Znth (p-1) s 0)]++(if p<Zlength s then [RightAction] else []):=by
  rw[ForwardSweepPlan,range_snoc 1 p hp,List.flatMap_append]
  simp only[List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.singleton_append]
  rfl
theorem backward_step (s:List Int) (p:Int) (hp:p≤Zlength s):
    BackwardSweepPlan s (p-1)=BackwardSweepPlan s p++[PrintAction (Znth (p-1) s 0)]++(if 1<p then [LeftAction] else []):=by
  rw[BackwardSweepPlan,Int.sub_add_cancel,range_cons p (Zlength s+1) (by omega),List.reverse_cons,List.flatMap_append]
  simp only[List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.singleton_append]
  rfl
theorem forward_start (s:List Int):ForwardSweepPlan s 1=[]:=rfl
theorem backward_start (s:List Int):BackwardSweepPlan s (Zlength s)=[]:=by
  simp only[BackwardSweepPlan,SumLib.Zrange,Int.sub_self,Int.toNat_zero,SumLib.Zrange_aux,List.reverse_nil,List.flatMap_nil]
theorem left_walk_start (k:Int):LeftWalkPlan k k=[]:=by simp only[LeftWalkPlan,Int.sub_self,Int.toNat_zero,List.replicate_zero]
theorem right_walk_start (k:Int):RightWalkPlan k k=[]:=by simp only[RightWalkPlan,Int.sub_self,Int.toNat_zero,List.replicate_zero]
theorem nth_app_left {A:Type} (l r:List A) (i:Int) (d:A) (hi:0≤i ∧ i<Zlength l):
    Znth i (l++r) d=Znth i l d:=by
  have hn:i.toNat<l.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hi;omega
  simp only[Znth,List.getD_eq_getElem?_getD,List.getElem?_append_left hn]
theorem nth_app_last {A:Type} (l:List A) (a d:A):Znth (Zlength l) (l++[a]) d=a:=by
  simp only[Znth,Zlength,Int.ofNat_eq_coe,Int.toNat_natCast,List.getD_eq_getElem?_getD,List.getElem?_append_right (le_refl l.length),Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
theorem bridge_empty (capacity:Int) (rows:List (List Int)) (hl:Zlength rows=capacity):
    SolverOutputBridge capacity [] 0 rows rows:=by
  refine ⟨rfl,hl,hl,?_,?_⟩
  · intro i hi;omega
  · intro i hi;rfl
theorem bridge_append (capacity t:Int) (plan:List (Int×Int)) (before rows:List (List Int)) (after:List Int) (a:Int×Int)
    (hb:SolverOutputBridge capacity plan t before rows) (ha:ActionSlotBridge a (Znth t rows []) after) (ht:t<capacity):
    SolverOutputBridge capacity (plan++[a]) (t+1) before (replace_Znth t after rows):=by
  obtain ⟨hret,hbefore,hrows,hact,hout⟩:=hb
  have ht0:0≤t:=by rw[hret];exact Zlength_nonneg plan
  have hlen:Zlength (replace_Znth t after rows)=capacity:=by rw[Zlength_replace_Znth,hrows]
  refine ⟨by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,hbefore,hlen,?_,?_⟩
  · intro i hi
    by_cases he:i=t
    · subst i
      rw[hret,nth_app_last]
      rw[←hret,Znth_replace_Znth_Same [] rows t after (by omega),←hout t (by omega)]
      exact ha
    · rw[Znth_replace_Znth_Diff [] rows t i after (by omega) (by omega) (by omega)]
      rw[nth_app_left plan [a] i (0,0) (by omega)]
      exact hact i (by omega)
  · intro i hi
    rw[Znth_replace_Znth_Diff [] rows t i after (by omega) (by omega) (by omega)]
    exact hout i (by omega)
theorem rows_replace_length (rows:List (List Int)) (capacity t:Int) (after:List Int)
    (hlen:Zlength rows=capacity) (ht:0≤t ∧ t<capacity) (ha:Zlength after=8)
    (hrows:∀i,0≤i ∧ i<capacity → Zlength (Znth i rows [])=8):
    ∀i,0≤i ∧ i<capacity → Zlength (Znth i (replace_Znth t after rows) [])=8:=by
  intro i hi
  by_cases he:t=i
  · subst i;rw[Znth_replace_Znth_Same [] rows t after (by omega)];exact ha
  · rw[Znth_replace_Znth_Diff [] rows t i after (by omega) (by omega) he];exact hrows i hi

theorem decompose8 (l:List Int) (hl:Zlength l=8):
    ∃a0 a1 a2 a3 a4 a5 a6 a7:Int,l=[a0,a1,a2,a3,a4,a5,a6,a7]:=by
  simp only[Zlength,Int.ofNat_eq_coe] at hl
  rcases l with _|⟨a0,l⟩
  · simp only[List.length_cons,List.length_nil] at hl;omega
  rcases l with _|⟨a1,l⟩
  · simp only[List.length_cons,List.length_nil] at hl;omega
  rcases l with _|⟨a2,l⟩
  · simp only[List.length_cons,List.length_nil] at hl;omega
  rcases l with _|⟨a3,l⟩
  · simp only[List.length_cons,List.length_nil] at hl;omega
  rcases l with _|⟨a4,l⟩
  · simp only[List.length_cons,List.length_nil] at hl;omega
  rcases l with _|⟨a5,l⟩
  · simp only[List.length_cons,List.length_nil] at hl;omega
  rcases l with _|⟨a6,l⟩
  · simp only[List.length_cons,List.length_nil] at hl;omega
  rcases l with _|⟨a7,l⟩
  · simp only[List.length_cons,List.length_nil] at hl;omega
  have hz:l.length=0:=by simp only[List.length_cons] at hl;omega
  have he:l=[]:=List.length_eq_zero_iff.mp hz
  subst l
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,rfl⟩
theorem slot_left (before:List Int) (hl:Zlength before=8):
    ActionSlotBridge LeftAction before (replace_Znth 4 0 (replace_Znth 3 84 (replace_Znth 2 70 (replace_Znth 1 69 (replace_Znth 0 76 before))))):=by
  refine ⟨hl,[76,69,70,84,0],Or.inl ⟨rfl,rfl,rfl⟩,?_⟩
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,he⟩:=decompose8 before hl
  subst before
  rfl
theorem slot_right (before:List Int) (hl:Zlength before=8):
    ActionSlotBridge RightAction before (replace_Znth 5 0 (replace_Znth 4 84 (replace_Znth 3 72 (replace_Znth 2 71 (replace_Znth 1 73 (replace_Znth 0 82 before)))))):=by
  refine ⟨hl,[82,73,71,72,84,0],Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),?_⟩
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,he⟩:=decompose8 before hl
  subst before
  rfl
theorem slot_print (before:List Int) (ch:Int) (hl:Zlength before=8):
    ActionSlotBridge (PrintAction ch) before (replace_Znth 7 0 (replace_Znth 6 ch (replace_Znth 5 32 (replace_Znth 4 84 (replace_Znth 3 78 (replace_Znth 2 73 (replace_Znth 1 82 (replace_Znth 0 80 before)))))))):=by
  refine ⟨hl,[80,82,73,78,84,32,ch,0],Or.inr (Or.inr ⟨rfl,rfl⟩),?_⟩
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,he⟩:=decompose8 before hl
  subst before
  rfl

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib
