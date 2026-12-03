import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib
import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib
open AUXLib
namespace Card
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib (Card card_empty card_step card_bounds card_sum)
end Card
set_option maxHeartbeats 2000000
theorem length_slice {A:Type} (lo hi:Int) (xs:List A) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength xs):Zlength (sublist lo hi xs)=hi-lo:=ListLib.Zlength_sublist lo hi xs hl hh
theorem app_Znth1 {A:Type} (d:A) (xs ys:List A) (i:Int) (hi:0≤i ∧ i<Zlength xs):Znth i (xs++ys) d=Znth i xs d:=ListLib.app_Znth1 d xs ys i hi
abbrev TrafficQuery := (Int×Int)×Int
def CrossSegment (period times:List Int) (x i:Int):Prop:=
  (Znth (x+i-1) period 2 ∣ Znth i times 0) ∧ Znth (i+1) times 0=Znth i times 0+2 ∨
  ¬(Znth (x+i-1) period 2 ∣ Znth i times 0) ∧ Znth (i+1) times 0=Znth i times 0+1
def RideTimes (period:List Int) (x y:Int) (times:List Int):Prop:=
  Zlength times=y-x+1 ∧ Znth 0 times 0=0 ∧ ∀i,0≤i ∧ i<y-x→CrossSegment period times x i
def RideTime (period:List Int) (x y t:Int):Prop:=
  (1≤x ∧ x<y) ∧ y≤Zlength period+1 ∧ ∃times:List Int,RideTimes period x y times ∧ t=Znth (y-x) times 0
noncomputable def AskCount (qs:List TrafficQuery) (i:Int):Int:=Card.Card 0 i (fun j=>(Znth j qs ((0,0),0)).1.1=65)
def QueryStep (qs:List TrafficQuery) (states:List (List Int)) (i:Int):Prop:=
  let ((c,x),y):=Znth i qs ((0,0),0)
  c=67 ∧ Znth (i+1) states []=replace_Znth (x-1) y (Znth i states []) ∨ c=65 ∧ Znth (i+1) states []=Znth i states []
noncomputable def TrafficTrace (init:List Int) (qs:List TrafficQuery) (states:List (List Int)) (answers:List Int):Prop:=
  Zlength states=Zlength qs+1 ∧ Znth 0 states []=init ∧ Zlength answers=AskCount qs (Zlength qs) ∧
  (∀i,0≤i ∧ i<Zlength qs→QueryStep qs states i) ∧
  ∀i,0≤i ∧ i<Zlength qs→let ((c,x),y):=Znth i qs ((0,0),0);c=65→∃t,RideTime (Znth i states []) x y t ∧ Znth (AskCount qs i) answers 0=t
def Pre (_init:List Int) (_qs:List TrafficQuery):Prop:=True
noncomputable def Spec (init:List Int) (qs:List TrafficQuery) (out:List Int):Prop:=∃states,TrafficTrace init qs states out
def cross : List Int→Int→Int
  | [],t=>t
  | p::ps,t=>cross ps (if t%p=0 then t+2 else t+1)
def delta (ps:List Int) (r:Int):Int:=cross ps r-r
def PeriodsOK (ps:List Int):Prop:=∀p∈ps,2≤p ∧ p≤6
def NodeSlice (arr:List Int) (lo hi:Int):List Int:=sublist (lo-1) hi arr
def NodeFits (v lo hi:Int):Prop:=1≤v ∧ 1≤lo ∧ lo≤hi ∧ ∃k:Int,0≤k ∧ hi-lo+1≤Z.pow 2 k ∧ (v+1)*Z.pow 2 k≤400020
inductive InSub : Int→Int→Int→Int→Int→Int→Prop
  | self (v lo hi):InSub v lo hi v lo hi
  | left {v lo hi u a b}:lo<hi→InSub (2*v) lo ((lo+hi)/2) u a b→InSub v lo hi u a b
  | right {v lo hi u a b}:lo<hi→InSub (2*v+1) ((lo+hi)/2+1) hi u a b→InSub v lo hi u a b
def NodeIn (v lo hi u:Int):Prop:=∃a b,InSub v lo hi u a b
def RowIs (cells:List (List (Option Int))) (v:Int) (ps:List Int):Prop:=∀r,0≤r ∧ r<60→Znth r (Znth v cells []) none=some (delta ps r)
def RowPrefixIs (cells:List (List (Option Int))) (v:Int) (ps:List Int) (k:Int):Prop:=∀r,0≤r ∧ r<k→Znth r (Znth v cells []) none=some (delta ps r)
def TreeOK (cells:List (List (Option Int))) (arr:List Int) (v lo hi:Int):Prop:=∀u a b,InSub v lo hi u a b→RowIs cells u (NodeSlice arr a b)
def RowsAgreeExcept (v:Int) (cells cells':List (List (Option Int))):Prop:=∀u,u≠v→Znth u cells' []=Znth u cells []
def CellsAgreeOutside (v lo hi:Int) (cells cells':List (List (Option Int))):Prop:=∀u,¬NodeIn v lo hi u→Znth u cells' []=Znth u cells []
def CellsShaped (cells:List (List (Option Int))):Prop:=Zlength cells=400020 ∧ ∀i,0≤i ∧ i<400020→Zlength (Znth i cells [])=60
def AgreeExceptIdx (k:Int) (arr0 arr:List Int):Prop:=Zlength arr0=Zlength arr ∧ ∀j,0≤j→j≠k→Znth j arr0 0=Znth j arr 0
def QueryStepsOK (qs:List TrafficQuery) (states:List (List Int)) (i:Int):Prop:=∀j,0≤j ∧ j<i→QueryStep qs states j
noncomputable def AnswersOK (qs:List TrafficQuery) (states:List (List Int)) (answers:List Int) (i:Int):Prop:=
  ∀j,0≤j ∧ j<i→let ((c,x),y):=Znth j qs ((0,0),0);c=65→∃t,RideTime (Znth j states []) x y t ∧ Znth (AskCount qs j) answers 0=t
def QuerySlice (arr:List Int) (lo hi ql qr:Int):List Int:=NodeSlice arr (max lo ql) (min hi qr)
def TreeStaleAt (cells:List (List (Option Int))) (arr:List Int) (v lo hi pos:Int):Prop:=∃arr0,AgreeExceptIdx (pos-1) arr0 arr ∧ TreeOK cells arr0 v lo hi
theorem cross_nil (t:Int):cross [] t=t:=rfl
theorem cross_app (ps1 ps2:List Int) (t:Int):cross (ps1++ps2) t=cross ps2 (cross ps1 t):=by
  induction ps1 generalizing t with
  | nil=>rfl
  | cons p ps ih=>simp only[List.cons_append,cross];exact ih _
theorem delta_single (p r:Int):delta [p] r=if r%p=0 then 2 else 1:=by
  unfold delta cross
  split_ifs <;> simp only[cross] <;> omega
theorem delta_merge (a b:List Int) (r:Int):delta (a++b) r=delta a r+delta b (r+delta a r):=by
  unfold delta
  rw[cross_app]
  rw[show r+(cross a r-r)=cross a r from by omega]
  omega
theorem small_period_divides_60 (p:Int) (hp:2≤p ∧ p≤6):p∣60:=by
  have hh:p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6:=by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl <;> norm_num
theorem cross_mod60 (ps:List Int) (r t:Int) (hp:PeriodsOK ps) (h:r%60=t%60):cross ps r-r=cross ps t-t:=by
  induction ps generalizing r t with
  | nil=>simp only[cross,Int.sub_self]
  | cons p ps ih=>
    have pp:=hp p (by simp only[List.mem_cons, true_or])
    have tail:PeriodsOK ps:=by intro q hq;exact hp q (List.mem_cons_of_mem p hq)
    have he:r%p=t%p:=by
      rw[←Int.emod_emod_of_dvd r (small_period_divides_60 p pp),←Int.emod_emod_of_dvd t (small_period_divides_60 p pp),h]
    simp only[cross]
    rw[he]
    split_ifs
    · have hh:=ih (r+2) (t+2) tail (by omega)
      omega
    · have hh:=ih (r+1) (t+1) tail (by omega)
      omega
theorem delta_mod60 (ps:List Int) (r:Int) (hp:PeriodsOK ps):delta ps (r%60)=delta ps r:=by
  exact cross_mod60 ps (r%60) r hp (Int.emod_emod _ _)
theorem delta_bounds (ps:List Int) (r:Int):Zlength ps≤delta ps r ∧ delta ps r≤2*Zlength ps:=by
  induction ps generalizing r with
  | nil=>simp only[delta,cross,Zlength_nil,Int.sub_self,Int.mul_zero,le_refl, and_self]
  | cons p ps ih=>
    rw[Zlength_cons]
    unfold delta cross
    split_ifs
    · have hh:=ih (r+2);unfold delta at hh;omega
    · have hh:=ih (r+1);unfold delta at hh;omega
theorem ask_count_zero (qs:List TrafficQuery):AskCount qs 0=0:=Card.card_empty 0 0 _ (by omega)
theorem ask_count_step (qs:List TrafficQuery) (i:Int) (hi:0≤i):AskCount qs (i+1)=AskCount qs i+(if (Znth i qs ((0,0),0)).1.1=65 then 1 else 0):=by
  have hh:=Card.card_step 0 i (fun j=>(Znth j qs ((0,0),0)).1.1=65) hi
  by_cases he:(Znth i qs ((0,0),0)).1.1=65
  · simp only[if_pos he] at hh ⊢;exact hh
  · simp only[if_neg he] at hh ⊢;exact hh
theorem ask_count_bounds (qs:List TrafficQuery) (i:Int) (hi:0≤i):0≤AskCount qs i ∧ AskCount qs i≤i:=by
  simpa only[Int.sub_zero] using Card.card_bounds 0 i (fun j=>(Znth j qs ((0,0),0)).1.1=65) hi
theorem row_is_value (cells:List (List (Option Int))) (v:Int) (ps:List Int) (r d:Int)
    (hr:0≤r ∧ r<60) (hs:RowIs cells v ps) (hd:Znth r (Znth v cells []) none=some d):d=delta ps r:=by
  exact Option.some.inj (hd.symm.trans (hs r hr))
theorem tree_ok_left (cells:List (List (Option Int))) (arr:List Int) (v lo hi:Int) (hh:lo<hi)
    (ht:TreeOK cells arr v lo hi):TreeOK cells arr (2*v) lo ((lo+hi)/2):=by
  intro u a b hu;exact ht u a b (InSub.left hh hu)
theorem tree_ok_right (cells:List (List (Option Int))) (arr:List Int) (v lo hi:Int) (hh:lo<hi)
    (ht:TreeOK cells arr v lo hi):TreeOK cells arr (2*v+1) ((lo+hi)/2+1) hi:=by
  intro u a b hu;exact ht u a b (InSub.right hh hu)
theorem insub_range (v lo hi u a b:Int) (h:InSub v lo hi u a b) (hv:1≤v) (hl:lo≤hi):lo≤a ∧ a≤b ∧ b≤hi ∧ v≤u:=by
  induction h with
  | self=>omega
  | @left v lo hi u a b hlt h ih=>have hh:=ih (by omega) (by omega);omega
  | @right v lo hi u a b hlt h ih=>have hh:=ih (by omega) (by omega);omega
theorem insub_leaf (v hi u a b:Int) (h:InSub v hi hi u a b):u=v ∧ a=hi ∧ b=hi:=by
  cases h with
  | self=>exact ⟨rfl,rfl,rfl⟩
  | left h _=>omega
  | right h _=>omega
theorem periods_sublist (arr:List Int) (lo hi:Int) (hp:PeriodsOK arr):PeriodsOK (sublist lo hi arr):=by
  intro p h
  exact hp p (List.mem_of_mem_take (List.mem_of_mem_drop h))
theorem node_slice_facts (arr:List Int) (lo hi:Int) (h:1≤lo ∧ lo≤hi ∧ hi≤Zlength arr) (hp:PeriodsOK arr):
    Zlength (NodeSlice arr lo hi)=hi-lo+1 ∧ PeriodsOK (NodeSlice arr lo hi):=by
  refine ⟨?_,periods_sublist arr (lo-1) hi hp⟩
  have hh:Zlength (NodeSlice arr lo hi)=hi-(lo-1):=length_slice (lo-1) hi arr (by omega) h.2.2
  omega
theorem node_slice_split (arr:List Int) (lo mid hi:Int) (h:1≤lo ∧ lo≤mid ∧ mid<hi ∧ hi≤Zlength arr):
    NodeSlice arr lo hi=NodeSlice arr lo mid++NodeSlice arr (mid+1) hi:=by
  unfold NodeSlice
  rw[show mid+1-1=mid from by omega]
  exact sublist_split (lo-1) hi mid arr (by omega) (by omega)
theorem node_slice_single (arr:List Int) (hi:Int) (h:1≤hi ∧ hi≤Zlength arr):NodeSlice arr hi hi=[Znth (hi-1) arr 0]:=by
  unfold NodeSlice
  convert sublist_single 0 (hi-1) arr (by omega) using 1 <;> congr 1 <;> omega
theorem periods_znth (arr:List Int) (j:Int) (hp:PeriodsOK arr) (hj:0≤j ∧ j<Zlength arr):2≤Znth j arr 0 ∧ Znth j arr 0≤6:=by
  apply hp
  have hn:j.toNat<arr.length:=Int.ofNat_lt.mp (by rw[Int.toNat_of_nonneg hj.1];exact hj.2)
  simp only[Znth,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn,Option.getD_some]
  exact List.getElem_mem hn
theorem leaf_delta (arr:List Int) (hi r:Int) (h:1≤hi ∧ hi≤Zlength arr):
    delta (NodeSlice arr hi hi) r=if r%(Znth (hi-1) arr 0)=0 then 2 else 1:=by
  rw[node_slice_single arr hi h,delta_single]
def write_cell (cells:List (List (Option Int))) (v r:Int) (x:Option Int):List (List (Option Int)):=replace_Znth v (replace_Znth r x (Znth v cells [])) cells
theorem cells_shaped_write (cells:List (List (Option Int))) (v r:Int) (x:Option Int) (hs:CellsShaped cells) (hv:0≤v ∧ v<400020):CellsShaped (write_cell cells v r x):=by
  constructor
  · rw[write_cell,Zlength_replace_Znth];exact hs.1
  · intro i hi
    unfold write_cell
    by_cases he:v=i
    · subst i;rw[Znth_replace_Znth_Same [] cells v _ (by rw[hs.1];exact hv),Zlength_replace_Znth];exact hs.2 v hv
    · rw[Znth_replace_Znth_Diff [] cells v i _ (by rw[hs.1];exact hv) (by rw[hs.1];exact hi) he];exact hs.2 i hi
theorem getD_replace_other {A:Type} (xs:List A) (i j:Nat) (value d:A) (h:i≠j):
    (replace_nth i xs value).getD j d=xs.getD j d:=by
  induction xs generalizing i j with
  | nil=>cases i <;> rfl
  | cons a xs ih=>
    cases i with
    | zero=>cases j with
      | zero=>exact False.elim (h rfl)
      | succ j=>rfl
    | succ i=>cases j with
      | zero=>rfl
      | succ j=>exact ih i j (by omega)
theorem write_row (cells:List (List (Option Int))) (v r u:Int) (x:Option Int) (hv:0<v) (hvu:u≠v):Znth u (write_cell cells v r x) []=Znth u cells []:=by
  exact getD_replace_other cells v.toNat u.toNat _ [] (by omega)
theorem row_prefix_write (cells:List (List (Option Int))) (v r:Int) (ps:List Int)
    (hs:CellsShaped cells) (hv:0≤v ∧ v<400020) (hr:0≤r ∧ r<60) (hp:RowPrefixIs cells v ps r):
    RowPrefixIs (write_cell cells v r (some (delta ps r))) v ps (r+1):=by
  intro j hj
  unfold write_cell
  rw[Znth_replace_Znth_Same [] cells v _ (by rw[hs.1];exact hv)]
  by_cases he:j=r
  · subst j;exact Znth_replace_Znth_Same none (Znth v cells []) r _ (by rw[hs.2 v hv];exact hr)
  · rw[Znth_replace_Znth_Diff none (Znth v cells []) r j _ (by rw[hs.2 v hv];exact hr) (by rw[hs.2 v hv];omega) (Ne.symm he)]
    exact hp j (by omega)
theorem rows_agree_write (v r:Int) (x:Option Int) (cells cells':List (List (Option Int)))
    (hv:0<v) (hf:RowsAgreeExcept v cells cells'):RowsAgreeExcept v cells (write_cell cells' v r x):=by
  intro u hu;rw[write_row cells' v r u x hv hu];exact hf u hu
theorem row_is_write_other (cells:List (List (Option Int))) (v r u:Int) (x:Option Int) (ps:List Int)
    (hv:0<v) (hvu:u≠v) (hu:RowIs cells u ps):RowIs (write_cell cells v r x) u ps:=by
  intro j hj;rw[write_row cells v r u x hv hvu];exact hu j hj
theorem row_prefix_done (cells:List (List (Option Int))) (v r:Int) (ps:List Int) (hr:60≤r)
    (hh:RowPrefixIs cells v ps r):RowIs cells v ps:=by intro j hj;exact hh j (by omega)
theorem leaf_tree_ok (cells:List (List (Option Int))) (arr:List Int) (v hi:Int)
    (hr:RowIs cells v (NodeSlice arr hi hi)):TreeOK cells arr v hi hi:=by
  intro u a b h;obtain ⟨rfl,rfl,rfl⟩:=insub_leaf v hi u a b h;exact hr
theorem leaf_frame (cells cells':List (List (Option Int))) (v hi:Int) (hf:RowsAgreeExcept v cells cells'):
    CellsAgreeOutside v hi hi cells cells':=by
  intro u hu;apply hf u;intro he;subst u;exact hu ⟨hi,hi,InSub.self v hi hi⟩
theorem row_frame (cells cells':List (List (Option Int))) (u:Int) (ps:List Int) (he:Znth u cells' []=Znth u cells [])
    (hr:RowIs cells u ps):RowIs cells' u ps:=by intro r hh;rw[he];exact hr r hh
theorem tree_frame (cells cells':List (List (Option Int))) (arr:List Int) (v lo hi:Int)
    (he:∀u,NodeIn v lo hi u→Znth u cells' []=Znth u cells []) (ht:TreeOK cells arr v lo hi):TreeOK cells' arr v lo hi:=by
  intro u a b hu;exact row_frame cells cells' u _ (he u ⟨a,b,hu⟩) (ht u a b hu)
theorem node_in_left (v lo hi u:Int) (hh:lo<hi) (hu:NodeIn (2*v) lo ((lo+hi)/2) u):NodeIn v lo hi u:=by
  obtain ⟨a,b,h⟩:=hu;exact ⟨a,b,InSub.left hh h⟩
theorem node_in_right (v lo hi u:Int) (hh:lo<hi) (hu:NodeIn (2*v+1) ((lo+hi)/2+1) hi u):NodeIn v lo hi u:=by
  obtain ⟨a,b,h⟩:=hu;exact ⟨a,b,InSub.right hh h⟩
theorem cells_frame_trans (a b c:List (List (Option Int))) (v lo hi:Int) (hab:CellsAgreeOutside v lo hi a b)
    (hbc:CellsAgreeOutside v lo hi b c):CellsAgreeOutside v lo hi a c:=by intro u hu;exact (hbc u hu).trans (hab u hu)
theorem cells_frame_left (a b:List (List (Option Int))) (v lo hi:Int) (hh:lo<hi)
    (hf:CellsAgreeOutside (2*v) lo ((lo+hi)/2) a b):CellsAgreeOutside v lo hi a b:=by
  intro u hu;exact hf u (fun hc=>hu (node_in_left v lo hi u hh hc))
theorem cells_frame_right (a b:List (List (Option Int))) (v lo hi:Int) (hh:lo<hi)
    (hf:CellsAgreeOutside (2*v+1) ((lo+hi)/2+1) hi a b):CellsAgreeOutside v lo hi a b:=by
  intro u hu;exact hf u (fun hc=>hu (node_in_right v lo hi u hh hc))
theorem cells_frame_row (a b:List (List (Option Int))) (v lo hi:Int) (hf:RowsAgreeExcept v a b):CellsAgreeOutside v lo hi a b:=by
  intro u hu;exact hf u (by intro he;subst u;exact hu ⟨lo,hi,InSub.self v lo hi⟩)

theorem pow_nat (x k:Int) (hk:0≤k):Z.pow x k=x^k.toNat:=by
  cases k with
  | ofNat k=>rfl
  | negSucc k=>omega
theorem fits_nat (v lo hi:Int):NodeFits v lo hi↔1≤v ∧ 1≤lo ∧ lo≤hi ∧ ∃k:Nat,hi-lo+1≤(2:Int)^k ∧ (v+1)*(2:Int)^k≤400020:=by
  constructor
  · rintro ⟨hv,hl,hhi,k,hk,hlen,hcap⟩
    rw[pow_nat 2 k hk] at hlen hcap
    exact ⟨hv,hl,hhi,k.toNat,hlen,hcap⟩
  · rintro ⟨hv,hl,hhi,k,hlen,hcap⟩
    exact ⟨hv,hl,hhi,(k:Int),by omega,hlen,hcap⟩
theorem node_fits_bounds (v lo hi:Int) (hf:NodeFits v lo hi):1≤v ∧ v<400020 ∧ 1≤lo ∧ lo≤hi:=by
  obtain ⟨hv,hl,hhi,k,hlen,hcap⟩:=(fits_nat v lo hi).mp hf
  have hp:1≤(2:Int)^k:=one_le_pow₀ (by omega)
  exact ⟨hv,by nlinarith,hl,hhi⟩
theorem node_fits_child (v lo hi:Int) (hf:NodeFits v lo hi) (hlt:lo<hi):
    NodeFits (2*v) lo ((lo+hi)/2) ∧ NodeFits (2*v+1) ((lo+hi)/2+1) hi:=by
  obtain ⟨hv,hl,hhi,k,hlen,hcap⟩:=(fits_nat v lo hi).mp hf
  cases k with
  | zero=>simp only[pow_zero] at hlen;omega
  | succ k=>
    simp only[pow_succ] at hlen hcap
    have hp:0<(2:Int)^k:=pow_pos (by omega) _
    constructor
    · apply (fits_nat _ _ _).mpr
      exact ⟨by omega,hl,by omega,k,by omega,by nlinarith⟩
    · apply (fits_nat _ _ _).mpr
      exact ⟨by omega,by omega,by omega,k,by omega,by nlinarith⟩
theorem node_fits_root (n:Int) (hn:1≤n ∧ n≤100000):NodeFits 1 1 n:=by
  apply (fits_nat _ _ _).mpr
  refine ⟨by omega,by omega,hn.1,17,?_,?_⟩ <;> norm_num <;> omega
theorem mid_quot_div (lo hi:Int) (h:1≤lo ∧ lo≤hi):Z.quot (lo+hi) 2=(lo+hi)/2:=by
  exact Int.tdiv_eq_ediv_of_nonneg (by omega)
theorem insub_window (v lo hi u a b:Int) (h:InSub v lo hi u a b):∃k:Nat,v*(2:Int)^k≤u ∧ u<(v+1)*(2:Int)^k:=by
  induction h with
  | self=>exact ⟨0,by simp only[pow_zero,Int.mul_one];omega⟩
  | @left v lo hi u a b hlt h ih=>
    obtain ⟨k,hk⟩:=ih
    refine ⟨k+1,?_⟩
    rw[pow_succ]
    have hp:0<(2:Int)^k:=pow_pos (by omega) _
    constructor <;> nlinarith
  | @right v lo hi u a b hlt h ih=>
    obtain ⟨k,hk⟩:=ih
    refine ⟨k+1,?_⟩
    rw[pow_succ]
    have hp:0<(2:Int)^k:=pow_pos (by omega) _
    constructor <;> nlinarith
theorem subtree_root_le (v lo hi u:Int) (hv:1≤v) (hu:NodeIn v lo hi u):v≤u:=by
  obtain ⟨a,b,hh⟩:=hu
  obtain ⟨k,hk⟩:=insub_window v lo hi u a b hh
  have hp:1≤(2:Int)^k:=one_le_pow₀ (by omega)
  nlinarith
theorem child_subtrees_disjoint (v lo1 hi1 lo2 hi2 u:Int) (hv:1≤v)
    (ha:NodeIn (2*v) lo1 hi1 u) (hb:NodeIn (2*v+1) lo2 hi2 u):False:=by
  obtain ⟨a,b,ha⟩:=ha
  obtain ⟨c,d,hb⟩:=hb
  obtain ⟨k,hk⟩:=insub_window _ _ _ _ _ _ ha
  obtain ⟨j,hj⟩:=insub_window _ _ _ _ _ _ hb
  by_cases hkj:k≤j
  · have hp:(2:Int)^k≤(2:Int)^j:=pow_le_pow_right₀ (by omega) hkj
    nlinarith
  · have hp:(2:Int)^j≤(2:Int)^(k-1):=pow_le_pow_right₀ (by omega) (by omega)
    have he:(2:Int)^k=(2:Int)^(k-1)*2:=by rw[←pow_succ];congr 1;omega
    rw[he] at hk
    nlinarith
theorem tree_ok_compose (cells2 cells1:List (List (Option Int))) (arr:List Int) (v lo hi:Int)
    (hv:1≤v) (hh:lo<hi)
    (hl:TreeOK cells1 arr (2*v) lo ((lo+hi)/2))
    (hr:TreeOK cells2 arr (2*v+1) ((lo+hi)/2+1) hi)
    (hf:CellsAgreeOutside (2*v+1) ((lo+hi)/2+1) hi cells1 cells2)
    (hrow:RowIs cells2 v (NodeSlice arr lo hi)):
    TreeOK cells2 arr v lo hi:=by
  intro u a b hu
  cases hu with
  | self=>exact hrow
  | left _ hu=>
    apply row_frame cells1 cells2 u _ ?_ (hl u a b hu)
    exact hf u (fun hb=>child_subtrees_disjoint v lo ((lo+hi)/2) ((lo+hi)/2+1) hi u hv ⟨a,b,hu⟩ hb)
  | right _ hu=>exact hr u a b hu

theorem sublist_ext (xs ys:List Int) (lo hi:Int) (hlo:0≤lo ∧ lo≤hi) (hhi:hi≤Zlength xs)
    (hlen:Zlength xs=Zlength ys) (he:∀j,lo≤j ∧ j<hi→Znth j xs 0=Znth j ys 0):sublist lo hi xs=sublist lo hi ys:=by
  apply (ListLib.list_eq_ext _ _ 0).mpr
  change Zlength (sublist lo hi xs)=Zlength (sublist lo hi ys) ∧ ∀i,0≤i ∧ i<Zlength (sublist lo hi xs)→Znth i (sublist lo hi xs) 0=Znth i (sublist lo hi ys) 0
  have hx:Zlength (sublist lo hi xs)=hi-lo:=length_slice lo hi xs hlo hhi
  have hy:Zlength (sublist lo hi ys)=hi-lo:=length_slice lo hi ys hlo (show hi≤Zlength ys from by omega)
  constructor
  · omega
  · intro i hi'
    rw[hx] at hi'
    rw[Znth_sublist 0 lo i hi xs hlo.1 hi',Znth_sublist 0 lo i hi ys hlo.1 hi']
    exact he (i+lo) (by omega)

theorem slice_stable_outside (arr0 arr:List Int) (k a b:Int) (ha:AgreeExceptIdx k arr0 arr)
    (hr:1≤a ∧ a≤b ∧ b≤Zlength arr0) (hk:k<a-1 ∨ b≤k):NodeSlice arr0 a b=NodeSlice arr a b:=by
  apply sublist_ext arr0 arr (a-1) b (by omega) hr.2.2 ha.1
  intro j hj;exact ha.2 j (by omega) (by omega)
theorem stale_left (cells:List (List (Option Int))) (arr:List Int) (v lo hi pos:Int) (hh:lo<hi)
    (hs:TreeStaleAt cells arr v lo hi pos):TreeStaleAt cells arr (2*v) lo ((lo+hi)/2) pos:=by
  obtain ⟨old,ha,ht⟩:=hs
  exact ⟨old,ha,tree_ok_left cells old v lo hi hh ht⟩
theorem stale_right (cells:List (List (Option Int))) (arr:List Int) (v lo hi pos:Int) (hh:lo<hi)
    (hs:TreeStaleAt cells arr v lo hi pos):TreeStaleAt cells arr (2*v+1) ((lo+hi)/2+1) hi pos:=by
  obtain ⟨old,ha,ht⟩:=hs
  exact ⟨old,ha,tree_ok_right cells old v lo hi hh ht⟩
theorem stale_outside (cells:List (List (Option Int))) (arr:List Int) (v lo hi pos:Int)
    (hv:1≤v) (hr:1≤lo ∧ lo≤hi ∧ hi≤Zlength arr) (hpos:pos<lo ∨ hi<pos)
    (hs:TreeStaleAt cells arr v lo hi pos):TreeOK cells arr v lo hi:=by
  obtain ⟨old,ha,ht⟩:=hs
  intro u a b hu
  have hb:=insub_range v lo hi u a b hu hv hr.2.1
  rw[←slice_stable_outside old arr (pos-1) a b ha (by have hh:=ha.1;omega) (by omega)]
  exact ht u a b hu
theorem tree_after_pull (before after:List (List (Option Int))) (arr:List Int) (v lo hi:Int)
    (hv:1≤v) (hh:lo<hi)
    (hl:TreeOK before arr (2*v) lo ((lo+hi)/2)) (hr:TreeOK before arr (2*v+1) ((lo+hi)/2+1) hi)
    (hf:RowsAgreeExcept v before after) (hrow:RowIs after v (NodeSlice arr lo hi)):TreeOK after arr v lo hi:=by
  intro u a b hu
  cases hu with
  | self=>exact hrow
  | left _ hu=>
    have hh:=subtree_root_le (2*v) lo ((lo+hi)/2) u (by omega) ⟨a,b,hu⟩
    exact row_frame before after u _ (hf u (by omega)) (hl u a b hu)
  | right _ hu=>
    have hh:=subtree_root_le (2*v+1) ((lo+hi)/2+1) hi u (by omega) ⟨a,b,hu⟩
    exact row_frame before after u _ (hf u (by omega)) (hr u a b hu)
theorem query_slice_full (arr:List Int) (lo hi ql qr:Int) (hl:ql≤lo) (hr:hi≤qr):QuerySlice arr lo hi ql qr=NodeSlice arr lo hi:=by
  rw[QuerySlice,max_eq_left hl,min_eq_left hr]
theorem query_slice_split (arr:List Int) (lo mid hi ql qr:Int)
    (h:1≤lo ∧ lo≤mid ∧ mid≤hi ∧ hi≤Zlength arr) (hq:ql≤mid ∧ mid<qr):
    QuerySlice arr lo hi ql qr=QuerySlice arr lo mid ql qr++QuerySlice arr (mid+1) hi ql qr:=by
  unfold QuerySlice NodeSlice
  rw[min_eq_left (by omega:mid≤qr),max_eq_left (by omega:ql≤mid+1),show mid+1-1=mid from by omega]
  apply sublist_split <;> omega
theorem query_slice_right (arr:List Int) (lo mid hi ql qr:Int) (hl:lo≤mid) (hq:mid<ql):
    QuerySlice arr lo hi ql qr=QuerySlice arr (mid+1) hi ql qr:=by
  unfold QuerySlice
  rw[max_eq_right (by omega:lo≤ql),max_eq_right (by omega:mid+1≤ql)]
theorem query_slice_left (arr:List Int) (lo mid hi ql qr:Int) (hh:mid≤hi) (hq:qr≤mid):
    QuerySlice arr lo hi ql qr=QuerySlice arr lo mid ql qr:=by
  unfold QuerySlice
  rw[min_eq_right (by omega:qr≤hi),min_eq_right hq]
theorem root_row_cell (cells:List (List (Option Int))) (arr:List Int) (v lo hi r:Int) (d:List (Option Int))
    (hv:0≤v ∧ v<Zlength cells) (ht:TreeOK cells arr v lo hi) (hr:0≤r ∧ r<60):
    Znth r (Znth v cells d) none=some (delta (NodeSlice arr lo hi) r):=by
  rw[Znth_indep cells v d [] hv]
  exact ht v lo hi (InSub.self v lo hi) r hr
theorem cross_bounds (ps:List Int) (t:Int):t+Zlength ps≤cross ps t ∧ cross ps t≤t+2*Zlength ps:=by
  have h:=delta_bounds ps t;unfold delta at h;omega
theorem cross_as_table (ps:List Int) (t:Int) (hp:PeriodsOK ps) (ht:0≤t):cross ps t=t+delta ps (Z.rem t 60):=by
  have he:Z.rem t 60=t%60:=Int.tmod_eq_emod_of_nonneg ht
  rw[he,delta_mod60 ps t hp,delta];omega
theorem query_slice_facts (arr:List Int) (lo hi ql qr:Int) (hp:PeriodsOK arr)
    (h:1≤lo ∧ lo≤hi ∧ hi≤Zlength arr) (hq:ql≤qr ∧ ql≤hi ∧ lo≤qr):
    Zlength (QuerySlice arr lo hi ql qr)=min hi qr-max lo ql+1 ∧ PeriodsOK (QuerySlice arr lo hi ql qr):=by
  apply node_slice_facts arr (max lo ql) (min hi qr) (by omega) hp

def scan : List Int→Int→List Int
  | [],t=>[t]
  | p::ps,t=>t::scan ps (if t%p=0 then t+2 else t+1)
theorem scan_length (ps:List Int) (t:Int):(scan ps t).length=ps.length+1:=by
  induction ps generalizing t with
  | nil=>rfl
  | cons p ps ih=>simp only[scan,List.length_cons,ih]
theorem scan_head (ps:List Int) (t:Int):(scan ps t).getD 0 0=t:=by cases ps <;> rfl
theorem scan_last (ps:List Int) (t:Int):(scan ps t).getD ps.length 0=cross ps t:=by
  induction ps generalizing t with
  | nil=>rfl
  | cons p ps ih=>exact ih _
theorem scan_step (ps:List Int) (t:Int) (i:Nat) (hi:i<ps.length):
    (scan ps t).getD (i+1) 0=if (scan ps t).getD i 0%ps.getD i 2=0 then (scan ps t).getD i 0+2 else (scan ps t).getD i 0+1:=by
  induction ps generalizing t i with
  | nil=>simp only[List.length_nil] at hi;omega
  | cons p ps ih=>cases i with
    | zero=>simp only[scan,List.getD_cons_zero,List.getD_cons_succ,scan_head]
    | succ i=>exact ih _ i (by simp only[List.length_cons] at hi;omega)
theorem ride_time_cross (arr:List Int) (x y:Int) (h:1≤x ∧ x<y ∧ y≤Zlength arr+1):RideTime arr x y (cross (NodeSlice arr x (y-1)) 0):=by
  let ps:=NodeSlice arr x (y-1)
  have hlen:Zlength ps=y-x:=by
    have hh:Zlength ps=(y-1)-(x-1):=length_slice (x-1) (y-1) arr (by omega) (by omega)
    omega
  refine ⟨⟨h.1,h.2.1⟩,h.2.2,scan ps 0,⟨?_,?_,?_⟩,?_⟩
  · change ((scan ps 0).length:Int)=y-x+1
    rw[scan_length];change (ps.length:Int)+1=y-x+1;exact congrArg (·+1) hlen
  · exact scan_head ps 0
  · intro i hi
    have hn:i.toNat<ps.length:=Int.ofNat_lt.mp (by rw[Int.toNat_of_nonneg hi.1];change i<Zlength ps;omega)
    have hh:=scan_step ps 0 i.toNat hn
    have hperiod:Znth (x+i-1) arr 2=Znth i ps 2:=by
      change _=Znth i (sublist (x-1) (y-1) arr) 2
      rw[Znth_sublist 2 (x-1) i (y-1) arr (by omega) (by omega)]
      congr 1 <;> omega
    unfold CrossSegment
    rw[hperiod]
    have hnext:(i+1).toNat=i.toNat+1:=by omega
    change (ps.getD i.toNat 2∣(scan ps 0).getD i.toNat 0) ∧ (scan ps 0).getD (i+1).toNat 0=(scan ps 0).getD i.toNat 0+2 ∨ ¬(ps.getD i.toNat 2∣(scan ps 0).getD i.toNat 0) ∧ (scan ps 0).getD (i+1).toNat 0=(scan ps 0).getD i.toNat 0+1
    rw[hnext]
    by_cases he:(scan ps 0).getD i.toNat 0%ps.getD i.toNat 2=0
    · rw[if_pos he] at hh;exact Or.inl ⟨Int.dvd_of_emod_eq_zero he,hh⟩
    · rw[if_neg he] at hh;exact Or.inr ⟨fun hd=>he (Int.emod_eq_zero_of_dvd hd),hh⟩
  · have he:(y-x).toNat=ps.length:=by change (ps.length:Int)=y-x at hlen;omega
    change cross ps 0=(scan ps 0).getD (y-x).toNat 0
    rw[he,scan_last]
theorem ask_count_mono (qs:List TrafficQuery) (j i:Int) (hj:0≤j) (hi:j≤i):AskCount qs j≤AskCount qs i:=by
  have aux:∀k:Nat,AskCount qs j≤AskCount qs (j+k):=by
    intro k;induction k with
    | zero=>simp only[Nat.cast_zero,Int.add_zero,le_refl]
    | succ k ih=>
      rw[Nat.cast_add,Nat.cast_one,←Int.add_assoc,ask_count_step qs (j+k) (by omega)]
      split_ifs <;> omega
  have hh:=aux (i-j).toNat
  have he:j+((i-j).toNat:Int)=i:=by omega
  rw[he] at hh;exact hh
theorem ask_count_strict (qs:List TrafficQuery) (j i:Int) (hj:0≤j) (hi:j<i)
    (ha:(Znth j qs ((0,0),0)).1.1=65):AskCount qs j<AskCount qs i:=by
  have hh:=ask_count_mono qs (j+1) i (by omega) (by omega)
  rw[ask_count_step qs j hj,if_pos ha] at hh;omega
theorem query_steps_extend (qs:List TrafficQuery) (states:List (List Int)) (v:List Int) (i:Int)
    (hi:0≤i) (hlen:Zlength states=i+1) (hh:QueryStepsOK qs states i):QueryStepsOK qs (states++[v]) i:=by
  intro j hj
  have hold:=hh j hj
  rcases hq:Znth j qs ((0,0),0) with ⟨⟨c,x⟩,y⟩
  simp only[QueryStep,hq] at hold ⊢
  rw[app_Znth1 [] states [v] j (by omega),app_Znth1 [] states [v] (j+1) (by omega)]
  exact hold
theorem answers_extend (qs:List TrafficQuery) (states:List (List Int)) (answers v:List Int) (i:Int)
    (hi:0≤i) (hlen:Zlength states=i+1) (hh:AnswersOK qs states answers i):AnswersOK qs (states++[v]) answers i:=by
  intro j hj
  rcases hq:Znth j qs ((0,0),0) with ⟨⟨c,x⟩,y⟩
  have hold:=hh j hj
  simp only[hq] at hold ⊢
  rw[app_Znth1 [] states [v] j (by omega)]
  exact hold
theorem query_steps_next (qs:List TrafficQuery) (states:List (List Int)) (v:List Int) (i:Int)
    (hi:0≤i) (hlen:Zlength states=i+1) (hh:QueryStepsOK qs states i)
    (hnext:QueryStep qs (states++[v]) i):QueryStepsOK qs (states++[v]) (i+1):=by
  intro j hj
  by_cases he:j=i
  · subst j;exact hnext
  · exact query_steps_extend qs states v i hi hlen hh j (by omega)
theorem answers_change (qs:List TrafficQuery) (states:List (List Int)) (answers v:List Int) (i x y:Int)
    (hi:0≤i) (hlen:Zlength states=i+1) (hq:Znth i qs ((0,0),0)=((67,x),y))
    (hh:AnswersOK qs states answers i):AnswersOK qs (states++[v]) answers (i+1):=by
  intro j hj
  by_cases he:j=i
  · subst j;simp only[hq];intro he;omega
  · exact answers_extend qs states answers v i hi hlen hh j (by omega)
theorem answers_ask (qs:List TrafficQuery) (states:List (List Int)) (answers v:List Int) (i x y t:Int)
    (hi:0≤i) (hlen:Zlength states=i+1) (ha:Zlength answers=AskCount qs i)
    (hq:Znth i qs ((0,0),0)=((65,x),y)) (hh:AnswersOK qs states answers i)
    (hr:RideTime (Znth i states []) x y t):AnswersOK qs (states++[v]) (answers++[t]) (i+1):=by
  intro j hj
  by_cases he:j=i
  · subst j;simp only[hq];intro _
    rw[app_Znth1 [] states [v] i (by omega)]
    refine ⟨t,hr,?_⟩
    rw[←ha,app_Znth2 0 answers [t] (Zlength answers) (by omega)]
    simp only[Int.sub_self,Znth,Int.toNat_zero,List.getD_cons_zero]
  · have hj':0≤j ∧ j<i:=by omega
    have hold:=hh j hj'
    rcases hc:Znth j qs ((0,0),0) with ⟨⟨c,a⟩,b⟩
    simp only[hc] at hold ⊢
    intro hca
    have hc':(Znth j qs ((0,0),0)).1.1=65:=by rw[hc];exact hca
    have hb:=ask_count_strict qs j i hj'.1 hj'.2 hc'
    have hnonneg:0≤AskCount qs j:=(ask_count_bounds qs j hj'.1).1
    rw[app_Znth1 [] states [v] j (by omega),app_Znth1 0 answers [t] (AskCount qs j) (by omega)]
    exact hold hca

theorem periods_of_znth (arr:List Int) (hh:∀i,0≤i ∧ i<Zlength arr→2≤Znth i arr 0 ∧ Znth i arr 0≤6):PeriodsOK arr:=by
  intro p hp
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hp
  have h:=hh (i:Int) ⟨by omega,Int.ofNat_lt.mpr hi⟩
  simpa only[Znth,Int.toNat_natCast,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using h
theorem periods_replace (arr:List Int) (k value:Int) (hp:PeriodsOK arr) (hv:2≤value ∧ value≤6):PeriodsOK (replace_Znth k value arr):=by
  have aux:∀(xs:List Int) (i:Nat),PeriodsOK xs→PeriodsOK (replace_nth i xs value):=by
    intro xs;induction xs with
    | nil=>intro i _ p hh;cases i <;> simp only[replace_nth,List.not_mem_nil] at hh
    | cons a xs ih=>
      intro i hh
      have ha:=hh a (List.mem_cons_self)
      have hx:PeriodsOK xs:=by intro p hp;exact hh p (List.mem_cons_of_mem a hp)
      cases i with
      | zero=>
        intro p hp;rcases List.mem_cons.mp hp with rfl|hp
        · exact hv
        · exact hx p hp
      | succ i=>
        intro p hp;rcases List.mem_cons.mp hp with rfl|hp
        · exact ha
        · exact ih i hx p hp
  exact aux arr k.toNat hp
theorem agree_replace (arr:List Int) (k value:Int) (hk:0≤k):AgreeExceptIdx k arr (replace_Znth k value arr):=by
  constructor
  · exact (Zlength_replace_Znth arr k value).symm
  · intro j hj hne
    exact (getD_replace_other arr k.toNat j.toNat value 0 (by omega)).symm
theorem stale_after_write (cells:List (List (Option Int))) (arr:List Int) (v lo hi pos value:Int)
    (hp:1≤pos) (ht:TreeOK cells arr v lo hi):TreeStaleAt cells (replace_Znth (pos-1) value arr) v lo hi pos:=
  ⟨arr,agree_replace arr (pos-1) value (by omega),ht⟩
theorem node_slice_empty (arr:List Int):NodeSlice arr 1 0=[]:=rfl
theorem node_slice_all (arr:List Int):NodeSlice arr 1 (Zlength arr)=arr:=by
  change sublist 0 (Zlength arr) arr=arr
  exact sublist_self arr (Zlength arr) rfl
theorem node_slice_prefix (arr:List Int) (i:Int) (hi:1≤i ∧ i≤Zlength arr):NodeSlice arr 1 i=NodeSlice arr 1 (i-1)++[Znth (i-1) arr 0]:=by
  unfold NodeSlice
  rw[show (1:Int)-1=0 from by omega,sublist_split 0 i (i-1) arr (by omega) (by omega)]
  congr 1
  convert sublist_single 0 (i-1) arr (by omega) using 1 <;> congr 1 <;> omega
theorem initial_cells_shaped :CellsShaped (List.replicate 400020 (List.replicate 60 (none:Option Int))):=by
  constructor
  · norm_num[Zlength]
  · intro i hi
    rw[Znth_repeat_lt [] 400020 i (List.replicate 60 (none:Option Int)) (by omega)]
    norm_num[Zlength]

theorem mixed_val_of_some (row:List (Option Int)) (r value:Int) (hh:Znth r row none=some value):Array2.mixed_val row r=value:=by
  unfold Array2.mixed_val
  rw[hh];rfl
theorem restore_mixed_cell (cells:List (List (Option Int))) (v r value:Int) (d:List (Option Int))
    (hh:Znth r (Znth v cells d) none=some value):
    Array2.replace_mixed_row v (replace_Znth r (some (Array2.mixed_val (Znth v cells d) r)) (Znth v cells d)) cells=cells:=by
  rw[mixed_val_of_some _ r value hh,←hh,replace_Znth_Znth]
  exact replace_Znth_Znth v cells d
theorem row_cell_default (cells:List (List (Option Int))) (v r:Int) (d:List (Option Int)) (ps:List Int)
    (hs:CellsShaped cells) (hv:0≤v ∧ v<400020) (hr:0≤r ∧ r<60) (hp:RowIs cells v ps):
    Znth r (Znth v cells d) none=some (delta ps r):=by
  rw[Znth_indep cells v d [] (by rw[hs.1];exact hv)]
  exact hp r hr
theorem write_cell_default (cells:List (List (Option Int))) (v r:Int) (d:List (Option Int)) (value:Int)
    (hs:CellsShaped cells) (hv:0≤v ∧ v<400020):
    Array2.replace_mixed_row v (replace_Znth r (some value) (Znth v cells d)) cells=write_cell cells v r (some value):=by
  unfold Array2.replace_mixed_row write_cell
  rw[Znth_indep cells v d [] (by rw[hs.1];exact hv)]
theorem pull_value (arr:List Int) (lo mid hi r left:Int) (hp:PeriodsOK arr)
    (hr:1≤lo ∧ lo≤mid ∧ mid<hi ∧ hi≤Zlength arr) (ht:0≤r+left)
    (hl:left=delta (NodeSlice arr lo mid) r):
    left+delta (NodeSlice arr (mid+1) hi) (Z.rem (r+left) 60)=delta (NodeSlice arr lo hi) r:=by
  rw[show Z.rem (r+left) 60=(r+left)%60 from Int.tmod_eq_emod_of_nonneg ht,
     delta_mod60 (NodeSlice arr (mid+1) hi) (r+left) (periods_sublist arr (mid+1-1) hi hp),node_slice_split arr lo mid hi hr,delta_merge,hl]

theorem left_tree_after_right (before after:List (List (Option Int))) (arr:List Int) (v lo hi:Int)
    (hv:1≤v) (ht:TreeOK before arr (2*v) lo ((lo+hi)/2))
    (hf:CellsAgreeOutside (2*v+1) ((lo+hi)/2+1) hi before after):TreeOK after arr (2*v) lo ((lo+hi)/2):=by
  apply tree_frame before after arr (2*v) lo ((lo+hi)/2) ?_ ht
  intro u hu;exact hf u (fun hh=>child_subtrees_disjoint v lo ((lo+hi)/2) ((lo+hi)/2+1) hi u hv hu hh)
theorem right_tree_after_left (before after:List (List (Option Int))) (arr:List Int) (v lo hi:Int)
    (hv:1≤v) (ht:TreeOK before arr (2*v+1) ((lo+hi)/2+1) hi)
    (hf:CellsAgreeOutside (2*v) lo ((lo+hi)/2) before after):TreeOK after arr (2*v+1) ((lo+hi)/2+1) hi:=by
  apply tree_frame before after arr (2*v+1) ((lo+hi)/2+1) hi ?_ ht
  intro u hu;exact hf u (fun hh=>child_subtrees_disjoint v lo ((lo+hi)/2) ((lo+hi)/2+1) hi u hv hh hu)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P085_498D_traffic_jams_in_the_land_lib
