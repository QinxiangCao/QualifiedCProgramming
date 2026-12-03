import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import AUXLib.MonotonicList
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib
open AUXLib
abbrev Quad:=((Int×Int)×Int)×Int
def zquad_1 (q:Quad):Int:=q.1.1.1
def zquad_2 (q:Quad):Int:=q.1.1.2
def zquad_3 (q:Quad):Int:=q.1.2
def zquad_4 (q:Quad):Int:=q.2
def MatrixCell (matrix:List Int) (n i j:Int):Int:=Znth (i*n+j) matrix 0
def MatrixValuesBounded (matrix:List Int) (n:Int):Prop:=∀k,0 ≤ k ∧ k < n*n → 1 ≤ Znth k matrix 0 ∧ Znth k matrix 0 ≤ 1000000
def QueriesBounded (queries:List Quad) (n:Int):Prop:=Forall (fun q=>(0 ≤ zquad_1 q ∧ zquad_1 q ≤ zquad_3 q) ∧ zquad_3 q < n ∧
  (0 ≤ zquad_2 q ∧ zquad_2 q ≤ zquad_4 q) ∧ zquad_4 q < n) queries
def RawQueriesEncode (queries:List Quad) (raw:List Int):Prop:=Zlength raw=4*Zlength queries ∧
  ∀i,0 ≤ i ∧ i < Zlength queries → let q:=Znth i queries (((0,0),0),0)
    Znth (4*i) raw 0=zquad_1 q+1 ∧ Znth (4*i+1) raw 0=zquad_2 q+1 ∧
    Znth (4*i+2) raw 0=zquad_3 q+1 ∧ Znth (4*i+3) raw 0=zquad_4 q+1
noncomputable def Range (l h:Int) (f:Int → Int):Int:=SumLib.sum (fun i=>l ≤ i ∧ i < h) f
noncomputable def Rect (xl xh yl yh:Int) (f:Int → Int → Int):Int:=Range xl xh (fun i=>Range yl yh (f i))
noncomputable def PrefixSumValue (a:List Int) (n r c:Int):Int:=Rect 0 r 0 c (MatrixCell a n)
noncomputable def PrefixRowValue (a:List Int) (n r c:Int):Int:=Rect 0 r 0 c (fun i j=>MatrixCell a n i j*(i+1))
noncomputable def PrefixColValue (a:List Int) (n r c:Int):Int:=Rect 0 r 0 c (fun i j=>MatrixCell a n i j*(j+1))
noncomputable def PrefixTables (a sums rows cols:List Int) (n stride upto:Int):Prop:=
  Zlength sums=stride*stride ∧ Zlength rows=stride*stride ∧ Zlength cols=stride*stride ∧
  (∀r,0 ≤ r ∧ r < stride → Znth (r*stride) sums 0=0 ∧ Znth (r*stride) rows 0=0 ∧ Znth (r*stride) cols 0=0) ∧
  ∀r c,0 ≤ r ∧ r < stride → 0 ≤ c ∧ c < stride → r*stride+c < upto →
  Znth (r*stride+c) sums 0=PrefixSumValue a n r c ∧ Znth (r*stride+c) rows 0=PrefixRowValue a n r c ∧ Znth (r*stride+c) cols 0=PrefixColValue a n r c
def RectLookup (v:List Int) (stride x1 y1 x2 y2:Int):Int:=
  Znth (x2*stride+y2) v 0-Znth ((x1-1)*stride+y2) v 0-Znth (x2*stride+y1-1) v 0+Znth ((x1-1)*stride+y1-1) v 0
def RectanglesBounded (v:List Int) (stride bound:Int):Prop:=∀x1 y1 x2 y2,
  1 ≤ x1 ∧ x1 ≤ x2 → x2 < stride → 1 ≤ y1 ∧ y1 ≤ y2 → y2 < stride → 0 ≤ RectLookup v stride x1 y1 x2 y2 ∧ RectLookup v stride x1 y1 x2 y2 ≤ bound
def RectIntermediatesSafe (v:List Int) (stride:Int):Prop:=∀x1 y1 x2 y2,
  1 ≤ x1 ∧ x1 ≤ x2 → x2 < stride → 1 ≤ y1 ∧ y1 ≤ y2 → y2 < stride →
  let ur:=Znth (x2*stride+y2) v 0
  let ul:=Znth ((x1-1)*stride+y2) v 0
  let lr:=Znth (x2*stride+y1-1) v 0
  (-9223372036854775808 ≤ ur-ul ∧ ur-ul ≤ 9223372036854775807) ∧
  (-9223372036854775808 ≤ ur-ul-lr ∧ ur-ul-lr ≤ 9223372036854775807)
def QueryArithmeticSafe (sums rows cols:List Int) (stride x1 y1 x2 y2:Int):Prop:=
  let sm:=RectLookup sums stride x1 y1 x2 y2
  let rs:=RectLookup rows stride x1 y1 x2 y2
  let cs:=RectLookup cols stride x1 y1 x2 y2
  (0 ≤ rs-x1*sm ∧ rs-x1*sm ≤ 4000000000000000) ∧
  (0 ≤ cs-(y1-1)*sm ∧ cs-(y1-1)*sm ≤ 4002000000000000) ∧
  (0 ≤ (y2-y1+1)*(rs-x1*sm)+cs-(y1-1)*sm ∧ (y2-y1+1)*(rs-x1*sm)+cs-(y1-1)*sm ≤ 8000002000000000000)
noncomputable def TablesReady (a sums rows cols:List Int) (n stride:Int):Prop:=
  PrefixTables a sums rows cols n stride (stride*stride) ∧ RectanglesBounded sums stride 4000000000000 ∧
  RectanglesBounded rows stride 4002000000000000 ∧ RectanglesBounded cols stride 4002000000000000 ∧
  RectIntermediatesSafe sums stride ∧ RectIntermediatesSafe rows stride ∧ RectIntermediatesSafe cols stride ∧
  ∀x1 y1 x2 y2,1 ≤ x1 ∧ x1 ≤ x2 → x2 < stride → 1 ≤ y1 ∧ y1 ≤ y2 → y2 < stride → QueryArithmeticSafe sums rows cols stride x1 y1 x2 y2
noncomputable def FlattenedWeightedSum (a:List Int) (n:Int) (q:Quad) (v:Int):Prop:=
  v=Rect (zquad_1 q) (zquad_3 q+1) (zquad_2 q) (zquad_4 q+1)
    (fun i j=>MatrixCell a n i j*((i-zquad_1 q)*(zquad_4 q-zquad_2 q+1)+(j-zquad_2 q)+1))
noncomputable def OutputPrefix (a:List Int) (n:Int) (qs:List Quad) (out:List Int) (done:Int):Prop:=
  Zlength out=done ∧ Forall2 (FlattenedWeightedSum a n) (sublist 0 done qs) out
noncomputable def Spec (a:List Int) (n:Int) (qs:List Quad) (out:List Int):Prop:=Forall2 (FlattenedWeightedSum a n) qs out

theorem range_empty (l h:Int) (f:Int → Int) (he:h ≤ l):Range l h f=0:=SumLib.sum_Z_range_empty l h f he
theorem range_ext (l h:Int) (f g:Int → Int) (he:∀i,l ≤ i ∧ i < h → f i=g i):Range l h f=Range l h g:=SumLib.sum_Z_range_ext l h f g he
theorem range_step (l h:Int) (f:Int → Int) (he:l ≤ h):Range l (h+1) f=Range l h f+f h:=SumLib.sum_Z_range_extend_right l h f he
theorem range_split (l m h:Int) (f:Int → Int) (he:l ≤ m ∧ m ≤ h):Range l h f=Range l m f+Range m h f:=SumLib.sum_Z_range_split l m h f he
theorem range_add (l h:Int) (f g:Int → Int):Range l h (fun i=>f i+g i)=Range l h f+Range l h g:=SumLib.sum_Z_range_add l h f g
theorem range_sub (l h:Int) (f g:Int → Int):Range l h (fun i=>f i-g i)=Range l h f-Range l h g:=SumLib.sum_Z_range_sub l h f g
theorem range_mul (l h k:Int) (f:Int → Int):Range l h (fun i=>k*f i)=k*Range l h f:=SumLib.sum_Z_range_factor_l l h k f
theorem range_bounds (l h:Int) (f:Int → Int) (b:Int) (he:l ≤ h) (hf:∀i,l ≤ i ∧ i < h → 0 ≤ f i ∧ f i ≤ b):
    0 ≤ Range l h f ∧ Range l h f ≤ (h-l)*b := by
  have hh:=SumLib.sum_Z_range_bounds l h f 0 b he hf
  simpa only[mul_zero] using hh
theorem rect_ext (xl xh yl yh:Int) (f g:Int → Int → Int)
    (he:∀i j,xl ≤ i ∧ i < xh → yl ≤ j ∧ j < yh → f i j=g i j):Rect xl xh yl yh f=Rect xl xh yl yh g := by
  apply range_ext;intro i hi;apply range_ext;intro j hj;exact he i j hi hj
theorem rect_add (xl xh yl yh:Int) (f g:Int → Int → Int):Rect xl xh yl yh (fun i j=>f i j+g i j)=Rect xl xh yl yh f+Rect xl xh yl yh g := by
  unfold Rect
  simp only[range_add]
theorem rect_sub (xl xh yl yh:Int) (f g:Int → Int → Int):Rect xl xh yl yh (fun i j=>f i j-g i j)=Rect xl xh yl yh f-Rect xl xh yl yh g := by
  unfold Rect
  simp only[range_sub]
theorem rect_mul (xl xh yl yh k:Int) (f:Int → Int → Int):Rect xl xh yl yh (fun i j=>k*f i j)=k*Rect xl xh yl yh f := by
  unfold Rect
  simp only[range_mul]
theorem rect_zero_row (c:Int) (f:Int → Int → Int):Rect 0 0 0 c f=0:=range_empty 0 0 _ (by omega)
theorem rect_zero_col (r:Int) (f:Int → Int → Int):Rect 0 r 0 0 f=0 := by
  unfold Rect
  simp only[range_empty 0 0 _ (by omega)]
  exact SumLib.sum_zero _
theorem rect_step (r c:Int) (f:Int → Int → Int) (hr:0 ≤ r) (hc:0 ≤ c):
    Rect 0 (r+1) 0 (c+1) f=Rect 0 r 0 (c+1) f+Rect 0 (r+1) 0 c f-Rect 0 r 0 c f+f r c := by
  unfold Rect
  rw[range_step 0 r _ hr,range_step 0 r _ hr,range_step 0 c _ hc]
  ring
theorem rect_formula (xl xh yl yh:Int) (f:Int → Int → Int) (hx:0 ≤ xl ∧ xl ≤ xh) (hy:0 ≤ yl ∧ yl ≤ yh):
    Rect 0 xh 0 yh f-Rect 0 xl 0 yh f-Rect 0 xh 0 yl f+Rect 0 xl 0 yl f=Rect xl xh yl yh f := by
  unfold Rect
  rw[range_split 0 xl xh _ hx,range_split 0 xl xh _ hx]
  have he:Range xl xh (fun i=>Range 0 yh (f i))=Range xl xh (fun i=>Range 0 yl (f i))+Range xl xh (fun i=>Range yl yh (f i)):=by
    rw[←range_add];apply range_ext;intro i hi;exact range_split 0 yl yh (f i) hy
  rw[he];ring
theorem rect_bounds (xl xh yl yh:Int) (f:Int → Int → Int) (b:Int) (hx:xl ≤ xh) (hy:yl ≤ yh)
    (hf:∀i j,xl ≤ i ∧ i < xh → yl ≤ j ∧ j < yh → 0 ≤ f i j ∧ f i j ≤ b):
    0 ≤ Rect xl xh yl yh f ∧ Rect xl xh yl yh f ≤ (xh-xl)*(yh-yl)*b := by
  have hh:=range_bounds xl xh (fun i=>Range yl yh (f i)) ((yh-yl)*b) hx (fun i hi=>range_bounds yl yh (f i) b hy (fun j hj=>hf i j hi hj))
  simpa only[mul_assoc] using hh
theorem range_const (l h v:Int) (he:l ≤ h):Range l h (fun _=>v)=(h-l)*v:=SumLib.sum_Z_range_const l h v he
theorem range_le (l h:Int) (f g:Int → Int) (he:∀i,l ≤ i ∧ i < h → f i ≤ g i):Range l h f ≤ Range l h g:=SumLib.sum_Z_range_le l h f g he
theorem rect_le (xl xh yl yh:Int) (f g:Int → Int → Int)
    (he:∀i j,xl ≤ i ∧ i < xh → yl ≤ j ∧ j < yh → f i j ≤ g i j):Rect xl xh yl yh f ≤ Rect xl xh yl yh g := by
  apply range_le;intro i hi;apply range_le;intro j hj;exact he i j hi hj
theorem rect_const (xl xh yl yh v:Int) (hx:xl ≤ xh) (hy:yl ≤ yh):Rect xl xh yl yh (fun _ _=>v)=(xh-xl)*(yh-yl)*v := by
  unfold Rect
  simp only[range_const yl yh v hy,range_const xl xh _ hx,mul_assoc]
theorem rect_nonneg (xl xh yl yh:Int) (f:Int → Int → Int) (hx:xl ≤ xh) (hy:yl ≤ yh)
    (he:∀i j,xl ≤ i ∧ i < xh → yl ≤ j ∧ j < yh → 0 ≤ f i j):0 ≤ Rect xl xh yl yh f := by
  have hh:=rect_le xl xh yl yh (fun _ _=>0) f he
  rw[rect_const xl xh yl yh 0 hx hy,mul_zero] at hh;exact hh
theorem range_offset_twice (l h:Int) (he:l ≤ h):2*Range l h (fun i=>i-l)=(h-l)*(h-l-1) := by
  have aux:∀k:Nat,2*Range l (l+k) (fun i=>i-l)=(k:Int)*(k-1):=by
    intro k;induction k with
    | zero=>rw[show l+(0:Nat)=l by omega,range_empty l l _ (by omega)];norm_num
    | succ k ih=>
      rw[show l+((k+1:Nat):Int)=(l+k)+1 by omega,range_step l (l+k) _ (by omega)]
      push_cast
      nlinarith
  have hh:=aux (h-l).toNat
  have heq:l+(h-l)=h:=by omega
  simpa only[Int.toNat_of_nonneg (by omega:0 ≤ h-l),heq] using hh
theorem rect_row_weight (xl xh yl yh:Int) (hx:xl ≤ xh) (hy:yl ≤ yh):
    2*Rect xl xh yl yh (fun i _=>i-xl)=(yh-yl)*(xh-xl)*(xh-xl-1) := by
  unfold Rect
  simp only[range_const yl yh _ hy,range_mul]
  have hh:=range_offset_twice xl xh hx
  nlinarith
theorem rect_col_weight (xl xh yl yh:Int) (hx:xl ≤ xh) (hy:yl ≤ yh):
    2*Rect xl xh yl yh (fun _ j=>j-yl+1)=(xh-xl)*(yh-yl)*(yh-yl+1) := by
  unfold Rect
  simp only[range_add,range_const yl yh 1 hy,range_const xl xh _ hx]
  have hh:=range_offset_twice yl yh hy
  nlinarith
theorem rect_flat_weight (xl xh yl yh:Int) (hx:xl ≤ xh) (hy:yl ≤ yh):
    2*Rect xl xh yl yh (fun i j=>(i-xl)*(yh-yl)+(j-yl)+1)=((xh-xl)*(yh-yl))*((xh-xl)*(yh-yl)+1) := by
  have he:=rect_ext xl xh yl yh (fun i j=>(i-xl)*(yh-yl)+(j-yl)+1) (fun i j=>(yh-yl)*(i-xl)+(j-yl+1)) (by intros;ring)
  rw[he,rect_add,rect_mul]
  have hr:=rect_row_weight xl xh yl yh hx hy
  have hc:=rect_col_weight xl xh yl yh hx hy
  nlinarith
theorem cell_bound (a:List Int) (n i j:Int) (hn:0 ≤ n) (hi:0 ≤ i ∧ i < n) (hj:0 ≤ j ∧ j < n) (hb:MatrixValuesBounded a n):
    1 ≤ MatrixCell a n i j ∧ MatrixCell a n i j ≤ 1000000 := by
  apply hb
  constructor
  · nlinarith[mul_nonneg hi.1 hn]
  · nlinarith[mul_nonneg (show 0 ≤ n-i-1 by omega) hn]
theorem weighted_rect_bounds (a:List Int) (n xl xh yl yh:Int) (w:Int → Int → Int)
    (hx:0 ≤ xl ∧ xl ≤ xh ∧ xh ≤ n) (hy:0 ≤ yl ∧ yl ≤ yh ∧ yh ≤ n) (hb:MatrixValuesBounded a n)
    (hw:∀i j,xl ≤ i ∧ i < xh → yl ≤ j ∧ j < yh → 0 ≤ w i j):
    0 ≤ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*w i j) ∧
    Rect xl xh yl yh (fun i j=>MatrixCell a n i j*w i j) ≤ 1000000*Rect xl xh yl yh w := by
  constructor
  · apply rect_nonneg _ _ _ _ _ hx.2.1 hy.2.1
    intro i j hi hj
    have hc:=cell_bound a n i j (by omega) (by omega) (by omega) hb
    exact mul_nonneg (by omega) (hw i j hi hj)
  · rw[←rect_mul]
    apply rect_le
    intro i j hi hj
    have hc:=cell_bound a n i j (by omega) (by omega) (by omega) hb
    exact mul_le_mul_of_nonneg_right hc.2 (hw i j hi hj)
theorem weighted_query_bounds (a:List Int) (n xl xh yl yh:Int) (hn:n ≤ 2000)
    (hx:0 ≤ xl ∧ xl ≤ xh ∧ xh ≤ n) (hy:0 ≤ yl ∧ yl ≤ yh ∧ yh ≤ n) (hb:MatrixValuesBounded a n):
    (0 ≤ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(i-xl)) ∧ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(i-xl)) ≤ 4000000000000000) ∧
    (0 ≤ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(j-yl+1)) ∧ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(j-yl+1)) ≤ 4002000000000000) ∧
    (0 ≤ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*((i-xl)*(yh-yl)+(j-yl)+1)) ∧ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*((i-xl)*(yh-yl)+(j-yl)+1)) ≤ 8000002000000000000) := by
  have hr:=weighted_rect_bounds a n xl xh yl yh (fun i _=>i-xl) hx hy hb (by intro i j hi hj;change 0 ≤ i-xl;omega)
  have hc:=weighted_rect_bounds a n xl xh yl yh (fun _ j=>j-yl+1) hx hy hb (by intro i j hi hj;change 0 ≤ j-yl+1;omega)
  have hf:=weighted_rect_bounds a n xl xh yl yh (fun i j=>(i-xl)*(yh-yl)+(j-yl)+1) hx hy hb (by
    intro i j hi hj;change 0 ≤ (i-xl)*(yh-yl)+(j-yl)+1;have hp:=mul_nonneg (show 0 ≤ i-xl by omega) (show 0 ≤ yh-yl by omega);omega)
  have hrt:=rect_row_weight xl xh yl yh hx.2.1 hy.2.1
  have hct:=rect_col_weight xl xh yl yh hx.2.1 hy.2.1
  have hft:=rect_flat_weight xl xh yl yh hx.2.1 hy.2.1
  have harea:0 ≤ (xh-xl)*(yh-yl) ∧ (xh-xl)*(yh-yl) ≤ 4000000:=by
    constructor
    · exact mul_nonneg (by omega) (by omega)
    · nlinarith[mul_nonneg (show 0 ≤ 2000-(xh-xl) by omega) (show 0 ≤ yh-yl by omega)]
  refine ⟨⟨hr.1,?_⟩,⟨hc.1,?_⟩,⟨hf.1,?_⟩⟩
  · have ha:=mul_le_mul_of_nonneg_right harea.2 (show 0 ≤ xh-xl by omega)
    nlinarith
  · have ha:=mul_le_mul_of_nonneg_right harea.2 (show 0 ≤ yh-yl+1 by omega)
    nlinarith
  · have ha:=mul_le_mul_of_nonneg_right harea.2 (show 0 ≤ (xh-xl)*(yh-yl)+1 by omega)
    nlinarith
theorem flat_bound (stride r c:Int) (hs:0 ≤ stride) (hr:0 ≤ r ∧ r < stride) (hc:0 ≤ c ∧ c < stride):
    0 ≤ r*stride+c ∧ r*stride+c < stride*stride := by
  constructor
  · nlinarith[mul_nonneg hr.1 hs]
  · nlinarith[mul_nonneg (show 0 ≤ stride-r-1 by omega) hs]
theorem flat_inj (stride r c i j:Int) (hc:0 ≤ c ∧ c < stride) (hj:0 ≤ j ∧ j < stride)
    (he:r*stride+c=i*stride+j):r=i ∧ c=j := by
  have hs:0 < stride:=by omega
  have hr:r=i:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · nlinarith[mul_nonneg (show 0 ≤ i-r-1 by omega) (le_of_lt hs)]
    · nlinarith[mul_nonneg (show 0 ≤ r-i-1 by omega) (le_of_lt hs)]
  exact ⟨hr,by rw[hr] at he;omega⟩
theorem prefix_initial (a:List Int) (n stride:Int) (hs:1 ≤ stride):
    PrefixTables a (repeat_Z (0:Int) (stride*stride)) (repeat_Z (0:Int) (stride*stride)) (repeat_Z (0:Int) (stride*stride)) n stride stride := by
  have hlen:Zlength (repeat_Z (0:Int) (stride*stride))=stride*stride:=by
    change ((List.replicate (stride*stride).toNat (0:Int)).length:Int)=stride*stride
    rw[List.length_replicate,Int.toNat_of_nonneg (mul_self_nonneg stride)]
  refine ⟨hlen,hlen,hlen,?_,?_⟩
  · intro r hr
    have hb:=flat_bound stride r 0 (by omega) hr (by omega)
    have hz:Znth (r*stride) (repeat_Z (0:Int) (stride*stride)) 0=0:=by
      unfold repeat_Z
      exact Znth_repeat (0:Int) _ _
    exact ⟨hz,hz,hz⟩
  · intro r c hr hc hlt
    have hr0:r=0:=by by_contra hne;nlinarith[mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ stride by omega)]
    subst r
    have hz:Znth (0*stride+c) (repeat_Z (0:Int) (stride*stride)) 0=0:=by unfold repeat_Z;exact Znth_repeat (0:Int) _ _
    simp only[PrefixSumValue,PrefixRowValue,PrefixColValue,rect_zero_row,hz,true_and]
theorem table_update (a:List Int) (stride i j:Int) (value:Int) (f:Int → Int → Int)
    (hl:Zlength a=stride*stride) (hi:0 ≤ i ∧ i < stride) (hj:1 ≤ j ∧ j < stride)
    (hz:∀r,0 ≤ r ∧ r < stride → Znth (r*stride) a 0=0)
    (hp:∀r c,0 ≤ r ∧ r < stride → 0 ≤ c ∧ c < stride → r*stride+c < i*stride+j → Znth (r*stride+c) a 0=f r c)
    (hv:value=f i j):
    (∀r,0 ≤ r ∧ r < stride → Znth (r*stride) (replace_Znth (i*stride+j) value a) 0=0) ∧
    (∀r c,0 ≤ r ∧ r < stride → 0 ≤ c ∧ c < stride → r*stride+c < i*stride+j+1 → Znth (r*stride+c) (replace_Znth (i*stride+j) value a) 0=f r c) := by
  have hs:0 ≤ stride:=by omega
  have hb:0 ≤ i*stride+j ∧ i*stride+j < Zlength a:=by rw[hl];exact flat_bound stride i j hs hi (by omega)
  constructor
  · intro r hr
    have hrb:0 ≤ r*stride ∧ r*stride < Zlength a:=by have hh:=flat_bound stride r 0 hs hr (by omega);rw[hl];omega
    have hne:i*stride+j≠r*stride:=by
      intro he
      have hh:=flat_inj stride i j r 0 (by omega) (by omega) (by omega);omega
    rw[Znth_replace_Znth_Diff 0 a (i*stride+j) (r*stride) value hb hrb hne]
    exact hz r hr
  · intro r c hr hc hlt
    have hrb:0 ≤ r*stride+c ∧ r*stride+c < Zlength a:=by rw[hl];exact flat_bound stride r c hs hr hc
    by_cases he:i*stride+j=r*stride+c
    · have hrc:=flat_inj stride i j r c (by omega) hc he
      obtain ⟨rfl,rfl⟩:=hrc
      rw[Znth_replace_Znth_Same 0 a (i*stride+j) value hrb];exact hv
    · rw[Znth_replace_Znth_Diff 0 a (i*stride+j) (r*stride+c) value hb hrb he]
      exact hp r c hr hc (by omega)
theorem prefix_update (a sums rows cols:List Int) (n stride i j vs vr vc:Int)
    (hi:0 ≤ i ∧ i < stride) (hj:1 ≤ j ∧ j < stride)
    (hp:PrefixTables a sums rows cols n stride (i*stride+j))
    (hs:vs=PrefixSumValue a n i j) (hr:vr=PrefixRowValue a n i j) (hc:vc=PrefixColValue a n i j):
    PrefixTables a (replace_Znth (i*stride+j) vs sums) (replace_Znth (i*stride+j) vr rows) (replace_Znth (i*stride+j) vc cols) n stride (i*stride+j+1) := by
  have hs':=table_update sums stride i j vs (PrefixSumValue a n) hp.1 hi hj (fun r hr=>(hp.2.2.2.1 r hr).1) (fun r c hr hc hb=>(hp.2.2.2.2 r c hr hc hb).1) hs
  have hr':=table_update rows stride i j vr (PrefixRowValue a n) hp.2.1 hi hj (fun r hr=>(hp.2.2.2.1 r hr).2.1) (fun r c hr hc hb=>(hp.2.2.2.2 r c hr hc hb).2.1) hr
  have hc':=table_update cols stride i j vc (PrefixColValue a n) hp.2.2.1 hi hj (fun r hr=>(hp.2.2.2.1 r hr).2.2) (fun r c hr hc hb=>(hp.2.2.2.2 r c hr hc hb).2.2) hc
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw[Zlength_replace_Znth];exact hp.1
  · rw[Zlength_replace_Znth];exact hp.2.1
  · rw[Zlength_replace_Znth];exact hp.2.2.1
  · intro r hr;exact ⟨hs'.1 r hr,hr'.1 r hr,hc'.1 r hr⟩
  · intro r c hr hc hb;exact ⟨hs'.2 r c hr hc hb,hr'.2 r c hr hc hb,hc'.2 r c hr hc hb⟩
theorem prefix_zero_column (a sums rows cols:List Int) (n stride i:Int) (hs:0 < stride)
    (hp:PrefixTables a sums rows cols n stride (i*stride)):
    PrefixTables a sums rows cols n stride (i*stride+1) := by
  refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,?_⟩
  intro r c hr hc hlt
  by_cases hb:r*stride+c < i*stride
  · exact hp.2.2.2.2 r c hr hc hb
  · have he:r*stride+c=i*stride+0:=by omega
    have hh:=flat_inj stride r c i 0 hc (by omega) he
    obtain ⟨rfl,rfl⟩:=hh
    simpa only[Int.add_zero,PrefixSumValue,PrefixRowValue,PrefixColValue,rect_zero_col] using hp.2.2.2.1 r hr
theorem range_subinterval (l h n:Int) (f:Int → Int) (hh:0 ≤ l ∧ l ≤ h ∧ h ≤ n)
    (hf:∀i,0 ≤ i ∧ i < n → 0 ≤ f i):Range l h f ≤ Range 0 n f := by
  rw[range_split 0 h n f (by omega),range_split 0 l h f (by omega)]
  have h1:=SumLib.sum_Z_range_lower_bound 0 l f 0 (by omega) (fun i hi=>hf i (by omega))
  have h2:=SumLib.sum_Z_range_lower_bound h n f 0 (by omega) (fun i hi=>hf i (by omega))
  change (l-0)*0 ≤ Range 0 l f at h1
  change (n-h)*0 ≤ Range h n f at h2
  omega
theorem rect_subrectangle (xl xh yl yh n:Int) (f:Int → Int → Int)
    (hx:0 ≤ xl ∧ xl ≤ xh ∧ xh ≤ n) (hy:0 ≤ yl ∧ yl ≤ yh ∧ yh ≤ n)
    (hf:∀i j,0 ≤ i ∧ i < n → 0 ≤ j ∧ j < n → 0 ≤ f i j):Rect xl xh yl yh f ≤ Rect 0 n 0 n f := by
  apply le_trans (range_le xl xh _ _ (fun i hi=>range_subinterval yl yh n (f i) hy (fun j hj=>hf i j (by omega) hj)))
  apply range_subinterval xl xh n _ hx
  intro i hi
  have hh:=SumLib.sum_Z_range_lower_bound 0 n (f i) 0 (by omega) (fun j hj=>hf i j hi hj)
  simpa only[mul_zero] using hh
theorem prefix_coarse_bounds (a:List Int) (n r c:Int) (hn:0 ≤ n ∧ n ≤ 2000) (hr:0 ≤ r ∧ r ≤ n)
    (hc:0 ≤ c ∧ c ≤ n) (hb:MatrixValuesBounded a n):
    (0 ≤ PrefixSumValue a n r c ∧ PrefixSumValue a n r c ≤ 4000000000000) ∧
    (0 ≤ PrefixRowValue a n r c ∧ PrefixRowValue a n r c ≤ 4002000000000000) ∧
    (0 ≤ PrefixColValue a n r c ∧ PrefixColValue a n r c ≤ 4002000000000000) := by
  have hs:=rect_bounds 0 r 0 c (MatrixCell a n) 1000000 hr.1 hc.1 (fun i j hi hj=>by
    have hh:=cell_bound a n i j hn.1 (by omega) (by omega) hb;exact ⟨by omega,hh.2⟩)
  have hrow:=weighted_rect_bounds a n 0 r 0 c (fun i _=>i+1) (by omega) (by omega) hb (by intro i j hi hj;change 0 ≤ i+1;omega)
  have hcol:=(weighted_query_bounds a n 0 r 0 c hn.2 (by omega) (by omega) hb).2.1
  have hrweight:2*Rect 0 r 0 c (fun i _=>i+1)=c*r*(r+1):=by
    have he:=rect_ext 0 r 0 c (fun i _=>i+1) (fun i _=>(i-0)+1) (by intros;ring)
    rw[he,rect_add,rect_const 0 r 0 c 1 hr.1 hc.1]
    have ht:=rect_row_weight 0 r 0 c hr.1 hc.1
    simp only[Int.sub_zero] at ht ⊢
    nlinarith
  have harea:0 ≤ r*c ∧ r*c ≤ 4000000:=by
    constructor
    · exact mul_nonneg hr.1 hc.1
    · nlinarith[mul_nonneg (show 0 ≤ 2000-r by omega) hc.1]
  refine ⟨⟨hs.1,?_⟩,⟨hrow.1,?_⟩,?_⟩
  · change Rect 0 r 0 c (MatrixCell a n) ≤ 4000000000000
    simp only[Int.sub_zero] at hs;nlinarith
  · change Rect 0 r 0 c (fun i j=>MatrixCell a n i j*(i+1)) ≤ 4002000000000000
    have ha:=mul_le_mul_of_nonneg_right harea.2 (show 0 ≤ r+1 by omega)
    nlinarith
  · simpa only[Int.sub_zero] using hcol
theorem prefix_rectangles (a:List Int) (n xl xh yl yh:Int) (hn:0 ≤ n ∧ n ≤ 2000)
    (hx:0 ≤ xl ∧ xl ≤ xh ∧ xh ≤ n) (hy:0 ≤ yl ∧ yl ≤ yh ∧ yh ≤ n) (hb:MatrixValuesBounded a n):
    (0 ≤ Rect xl xh yl yh (MatrixCell a n) ∧ Rect xl xh yl yh (MatrixCell a n) ≤ 4000000000000) ∧
    (0 ≤ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(i+1)) ∧ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(i+1)) ≤ 4002000000000000) ∧
    (0 ≤ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(j+1)) ∧ Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(j+1)) ≤ 4002000000000000) := by
  have hp:=prefix_coarse_bounds a n n n hn ⟨hn.1,le_refl _⟩ ⟨hn.1,le_refl _⟩ hb
  have hc:∀i j,0 ≤ i ∧ i < n → 0 ≤ j ∧ j < n → 0 ≤ MatrixCell a n i j:=by
    intro i j hi hj;have hh:=cell_bound a n i j hn.1 hi hj hb;omega
  have hr:∀i j,0 ≤ i ∧ i < n → 0 ≤ j ∧ j < n → 0 ≤ MatrixCell a n i j*(i+1):=by
    intro i j hi hj;exact mul_nonneg (hc i j hi hj) (by omega)
  have hcol:∀i j,0 ≤ i ∧ i < n → 0 ≤ j ∧ j < n → 0 ≤ MatrixCell a n i j*(j+1):=by
    intro i j hi hj;exact mul_nonneg (hc i j hi hj) (by omega)
  exact ⟨⟨rect_nonneg _ _ _ _ _ hx.2.1 hy.2.1 (fun i j hi hj=>hc i j (by omega) (by omega)),
    le_trans (rect_subrectangle _ _ _ _ n _ hx hy hc) hp.1.2⟩,
    ⟨rect_nonneg _ _ _ _ _ hx.2.1 hy.2.1 (fun i j hi hj=>hr i j (by omega) (by omega)),
    le_trans (rect_subrectangle _ _ _ _ n _ hx hy hr) hp.2.1.2⟩,
    ⟨rect_nonneg _ _ _ _ _ hx.2.1 hy.2.1 (fun i j hi hj=>hcol i j (by omega) (by omega)),
    le_trans (rect_subrectangle _ _ _ _ n _ hx hy hcol) hp.2.2.2⟩⟩
theorem lookup_formula (v:List Int) (stride x1 y1 x2 y2:Int) (f:Int → Int → Int)
    (hx:1 ≤ x1 ∧ x1 ≤ x2 ∧ x2 < stride) (hy:1 ≤ y1 ∧ y1 ≤ y2 ∧ y2 < stride)
    (hp:∀r c,0 ≤ r ∧ r < stride → 0 ≤ c ∧ c < stride → Znth (r*stride+c) v 0=Rect 0 r 0 c f):
    RectLookup v stride x1 y1 x2 y2=Rect (x1-1) x2 (y1-1) y2 f := by
  unfold RectLookup
  rw[show x2*stride+y1-1=x2*stride+(y1-1) by ring,show (x1-1)*stride+y1-1=(x1-1)*stride+(y1-1) by ring]
  rw[hp x2 y2 (by omega) (by omega),hp (x1-1) y2 (by omega) (by omega),hp x2 (y1-1) (by omega) (by omega),hp (x1-1) (y1-1) (by omega) (by omega)]
  exact rect_formula (x1-1) x2 (y1-1) y2 f (by omega) (by omega)
theorem weighted_identity (a:List Int) (n xl xh yl yh:Int):
    (yh-yl)*(Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(i+1))-(xl+1)*Rect xl xh yl yh (MatrixCell a n))+
    Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(j+1))-yl*Rect xl xh yl yh (MatrixCell a n)=
    Rect xl xh yl yh (fun i j=>MatrixCell a n i j*((i-xl)*(yh-yl)+(j-yl)+1)) := by
  rw[←rect_mul,←rect_sub,←rect_mul,←rect_add,←rect_mul,←rect_sub]
  apply rect_ext;intros;ring
theorem table_full_values (a sums rows cols:List Int) (n stride:Int) (hs:0 ≤ stride)
    (hp:PrefixTables a sums rows cols n stride (stride*stride)) (r c:Int) (hr:0 ≤ r ∧ r < stride) (hc:0 ≤ c ∧ c < stride):
    Znth (r*stride+c) sums 0=PrefixSumValue a n r c ∧ Znth (r*stride+c) rows 0=PrefixRowValue a n r c ∧ Znth (r*stride+c) cols 0=PrefixColValue a n r c :=
  hp.2.2.2.2 r c hr hc (flat_bound stride r c hs hr hc).2
theorem table_intermediates (v:List Int) (stride:Int)
    (hp:∀r c,0 ≤ r ∧ r < stride → 0 ≤ c ∧ c < stride → 0 ≤ Znth (r*stride+c) v 0 ∧ Znth (r*stride+c) v 0 ≤ 4002000000000000):
    RectIntermediatesSafe v stride := by
  intro x1 y1 x2 y2 hx hx' hy hy'
  have h1:=hp x2 y2 (by omega) (by omega)
  have h2:=hp (x1-1) y2 (by omega) (by omega)
  have h3:=hp x2 (y1-1) (by omega) (by omega)
  have he:x2*stride+(y1-1)=x2*stride+y1-1:=by ring
  rw[he] at h3
  dsimp only
  omega
theorem adjusted_row (a:List Int) (n xl xh yl yh:Int):
    Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(i+1))-(xl+1)*Rect xl xh yl yh (MatrixCell a n)=
    Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(i-xl)) := by
  rw[←rect_mul,←rect_sub];apply rect_ext;intros;ring
theorem adjusted_col (a:List Int) (n xl xh yl yh:Int):
    Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(j+1))-yl*Rect xl xh yl yh (MatrixCell a n)=
    Rect xl xh yl yh (fun i j=>MatrixCell a n i j*(j-yl+1)) := by
  rw[←rect_mul,←rect_sub];apply rect_ext;intros;ring
theorem tables_lookup (a sums rows cols:List Int) (n stride x1 y1 x2 y2:Int) (hs:0 ≤ stride)
    (hp:PrefixTables a sums rows cols n stride (stride*stride))
    (hx:1 ≤ x1 ∧ x1 ≤ x2 ∧ x2 < stride) (hy:1 ≤ y1 ∧ y1 ≤ y2 ∧ y2 < stride):
    RectLookup sums stride x1 y1 x2 y2=Rect (x1-1) x2 (y1-1) y2 (MatrixCell a n) ∧
    RectLookup rows stride x1 y1 x2 y2=Rect (x1-1) x2 (y1-1) y2 (fun i j=>MatrixCell a n i j*(i+1)) ∧
    RectLookup cols stride x1 y1 x2 y2=Rect (x1-1) x2 (y1-1) y2 (fun i j=>MatrixCell a n i j*(j+1)) := by
  have hv:=table_full_values a sums rows cols n stride hs hp
  exact ⟨lookup_formula sums stride x1 y1 x2 y2 _ hx hy (fun r c hr hc=>(hv r c hr hc).1),
    lookup_formula rows stride x1 y1 x2 y2 _ hx hy (fun r c hr hc=>(hv r c hr hc).2.1),
    lookup_formula cols stride x1 y1 x2 y2 _ hx hy (fun r c hr hc=>(hv r c hr hc).2.2)⟩
theorem tables_query (a sums rows cols:List Int) (n x1 y1 x2 y2:Int) (hn:1 ≤ n ∧ n ≤ 2000)
    (hb:MatrixValuesBounded a n) (hp:PrefixTables a sums rows cols n (n+1) ((n+1)*(n+1)))
    (hx:1 ≤ x1 ∧ x1 ≤ x2 ∧ x2 < n+1) (hy:1 ≤ y1 ∧ y1 ≤ y2 ∧ y2 < n+1):
    QueryArithmeticSafe sums rows cols (n+1) x1 y1 x2 y2 := by
  obtain ⟨hs,hr,hc⟩:=tables_lookup a sums rows cols n (n+1) x1 y1 x2 y2 (by omega) hp hx hy
  have hw:=weighted_query_bounds a n (x1-1) x2 (y1-1) y2 hn.2 (by omega) (by omega) hb
  have hrow:=adjusted_row a n (x1-1) x2 (y1-1) y2
  have hcol:=adjusted_col a n (x1-1) x2 (y1-1) y2
  have hflat:=weighted_identity a n (x1-1) x2 (y1-1) y2
  rw[Int.sub_add_cancel] at hrow hflat
  have he:y2-(y1-1)=y2-y1+1:=by ring
  rw[he] at hflat hw
  dsimp only[QueryArithmeticSafe]
  rw[hs,hr,hc,hrow,hcol]
  rw[hrow] at hflat
  have hf: (y2-y1+1)*Rect (x1-1) x2 (y1-1) y2 (fun i j=>MatrixCell a n i j*(i-(x1-1)))+
      Rect (x1-1) x2 (y1-1) y2 (fun i j=>MatrixCell a n i j*(j+1))-(y1-1)*Rect (x1-1) x2 (y1-1) y2 (MatrixCell a n)=_:=hflat
  exact ⟨hw.1,hw.2.1,by rw[hf];exact hw.2.2⟩
theorem tables_ready (a sums rows cols:List Int) (n:Int) (hn:1 ≤ n ∧ n ≤ 2000)
    (hb:MatrixValuesBounded a n) (hp:PrefixTables a sums rows cols n (n+1) ((n+1)*(n+1))):TablesReady a sums rows cols n (n+1) := by
  have hv:=table_full_values a sums rows cols n (n+1) (by omega) hp
  have hvb:∀r c,0 ≤ r ∧ r < n+1 → 0 ≤ c ∧ c < n+1 →
      (0 ≤ Znth (r*(n+1)+c) sums 0 ∧ Znth (r*(n+1)+c) sums 0 ≤ 4000000000000) ∧
      (0 ≤ Znth (r*(n+1)+c) rows 0 ∧ Znth (r*(n+1)+c) rows 0 ≤ 4002000000000000) ∧
      (0 ≤ Znth (r*(n+1)+c) cols 0 ∧ Znth (r*(n+1)+c) cols 0 ≤ 4002000000000000):=by
    intro r c hr hc
    obtain ⟨he1,he2,he3⟩:=hv r c hr hc
    rw[he1,he2,he3]
    exact prefix_coarse_bounds a n r c (by omega) (by omega) (by omega) hb
  have hrect:∀x1 y1 x2 y2,1 ≤ x1 ∧ x1 ≤ x2 → x2 < n+1 → 1 ≤ y1 ∧ y1 ≤ y2 → y2 < n+1 →
      (0 ≤ RectLookup sums (n+1) x1 y1 x2 y2 ∧ RectLookup sums (n+1) x1 y1 x2 y2 ≤ 4000000000000) ∧
      (0 ≤ RectLookup rows (n+1) x1 y1 x2 y2 ∧ RectLookup rows (n+1) x1 y1 x2 y2 ≤ 4002000000000000) ∧
      (0 ≤ RectLookup cols (n+1) x1 y1 x2 y2 ∧ RectLookup cols (n+1) x1 y1 x2 y2 ≤ 4002000000000000):=by
    intro x1 y1 x2 y2 hx hx' hy hy'
    obtain ⟨hs,hr,hc⟩:=tables_lookup a sums rows cols n (n+1) x1 y1 x2 y2 (by omega) hp (by omega) (by omega)
    rw[hs,hr,hc]
    exact prefix_rectangles a n (x1-1) x2 (y1-1) y2 (by omega) (by omega) (by omega) hb
  refine ⟨hp,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x1 y1 x2 y2 hx hx' hy hy';exact (hrect x1 y1 x2 y2 hx hx' hy hy').1
  · intro x1 y1 x2 y2 hx hx' hy hy';exact (hrect x1 y1 x2 y2 hx hx' hy hy').2.1
  · intro x1 y1 x2 y2 hx hx' hy hy';exact (hrect x1 y1 x2 y2 hx hx' hy hy').2.2
  · apply table_intermediates;intro r c hr hc;have hh:=(hvb r c hr hc).1;omega
  · apply table_intermediates;intro r c hr hc;exact (hvb r c hr hc).2.1
  · apply table_intermediates;intro r c hr hc;exact (hvb r c hr hc).2.2
  · intro x1 y1 x2 y2 hx hx' hy hy';exact tables_query a sums rows cols n x1 y1 x2 y2 hn hb hp (by omega) (by omega)
theorem known_bounds (a sums rows cols:List Int) (n stride upto r c:Int) (hn:1 ≤ n ∧ n ≤ 2000) (hs:stride=n+1)
    (hb:MatrixValuesBounded a n) (hp:PrefixTables a sums rows cols n stride upto)
    (hr:0 ≤ r ∧ r < stride) (hc:0 ≤ c ∧ c < stride) (hu:r*stride+c < upto):
    (0 ≤ Znth (r*stride+c) sums 0 ∧ Znth (r*stride+c) sums 0 ≤ 4000000000000) ∧
    (0 ≤ Znth (r*stride+c) rows 0 ∧ Znth (r*stride+c) rows 0 ≤ 4002000000000000) ∧
    (0 ≤ Znth (r*stride+c) cols 0 ∧ Znth (r*stride+c) cols 0 ≤ 4002000000000000) := by
  obtain ⟨he1,he2,he3⟩:=hp.2.2.2.2 r c hr hc hu
  rw[he1,he2,he3]
  exact prefix_coarse_bounds a n r c (by omega) (by omega) (by omega) hb
theorem table_cell_recurrence (v:List Int) (stride i j:Int) (f:Int → Int → Int)
    (hi:1 ≤ i ∧ i < stride) (hj:1 ≤ j ∧ j < stride)
    (hp:∀r c,0 ≤ r ∧ r < stride → 0 ≤ c ∧ c < stride → r*stride+c < i*stride+j → Znth (r*stride+c) v 0=Rect 0 r 0 c f):
    f (i-1) (j-1)+Znth (i*stride+j-stride) v 0+Znth (i*stride+j-1) v 0-Znth (i*stride+j-stride-1) v 0=Rect 0 i 0 j f := by
  have h1:=hp (i-1) j (by omega) (by omega) (by nlinarith)
  have h2:=hp i (j-1) (by omega) (by omega) (by omega)
  have h3:=hp (i-1) (j-1) (by omega) (by omega) (by nlinarith)
  rw[show (i-1)*stride+j=i*stride+j-stride by ring] at h1
  rw[show i*stride+(j-1)=i*stride+j-1 by ring] at h2
  rw[show (i-1)*stride+(j-1)=i*stride+j-stride-1 by ring] at h3
  rw[h1,h2,h3]
  have he:=rect_step (i-1) (j-1) f (by omega) (by omega)
  rw[Int.sub_add_cancel,Int.sub_add_cancel] at he
  omega
theorem prefix_cell_recurrence (a sums rows cols:List Int) (n stride i j:Int)
    (hi:1 ≤ i ∧ i < stride) (hj:1 ≤ j ∧ j < stride)
    (hp:PrefixTables a sums rows cols n stride (i*stride+j)):
    (Znth ((i-1)*n+j-1) a 0+Znth (i*stride+j-stride) sums 0+Znth (i*stride+j-1) sums 0-Znth (i*stride+j-stride-1) sums 0=PrefixSumValue a n i j) ∧
    (Znth ((i-1)*n+j-1) a 0*i+Znth (i*stride+j-stride) rows 0+Znth (i*stride+j-1) rows 0-Znth (i*stride+j-stride-1) rows 0=PrefixRowValue a n i j) ∧
    (Znth ((i-1)*n+j-1) a 0*j+Znth (i*stride+j-stride) cols 0+Znth (i*stride+j-1) cols 0-Znth (i*stride+j-stride-1) cols 0=PrefixColValue a n i j) := by
  have hs:=table_cell_recurrence sums stride i j (MatrixCell a n) hi hj (fun r c hr hc hu=>(hp.2.2.2.2 r c hr hc hu).1)
  have hr:=table_cell_recurrence rows stride i j (fun r c=>MatrixCell a n r c*(r+1)) hi hj (fun r c hr hc hu=>(hp.2.2.2.2 r c hr hc hu).2.1)
  have hc:=table_cell_recurrence cols stride i j (fun r c=>MatrixCell a n r c*(c+1)) hi hj (fun r c hr hc hu=>(hp.2.2.2.2 r c hr hc hu).2.2)
  dsimp only[MatrixCell] at hs hr hc
  rw[show (i-1)*n+(j-1)=(i-1)*n+j-1 by ring] at hs hr hc
  simp only[Int.sub_add_cancel] at hr hc
  exact ⟨hs,hr,hc⟩
theorem raw_nth (qs:List Quad) (raw:List Int) (n i:Int) (d:Quad) (hi:0 ≤ i ∧ i < Zlength qs)
    (hb:QueriesBounded qs n) (he:RawQueriesEncode qs raw):
    (1 ≤ Znth (4*i) raw 0 ∧ Znth (4*i) raw 0 ≤ Znth (4*i+2) raw 0 ∧ Znth (4*i+2) raw 0 < n+1) ∧
    (1 ≤ Znth (4*i+1) raw 0 ∧ Znth (4*i+1) raw 0 ≤ Znth (4*i+3) raw 0 ∧ Znth (4*i+3) raw 0 < n+1) ∧
    Znth (4*i) raw 0=zquad_1 (Znth i qs d)+1 ∧ Znth (4*i+1) raw 0=zquad_2 (Znth i qs d)+1 ∧
    Znth (4*i+2) raw 0=zquad_3 (Znth i qs d)+1 ∧ Znth (4*i+3) raw 0=zquad_4 (Znth i qs d)+1 := by
  have hq:=(Forall_Znth _ d qs).mp hb i hi
  change (0 ≤ zquad_1 (Znth i qs d) ∧ zquad_1 (Znth i qs d) ≤ zquad_3 (Znth i qs d)) ∧ zquad_3 (Znth i qs d) < n ∧ (0 ≤ zquad_2 (Znth i qs d) ∧ zquad_2 (Znth i qs d) ≤ zquad_4 (Znth i qs d)) ∧ zquad_4 (Znth i qs d) < n at hq
  have hraw:=he.2 i hi
  have hind:Znth i qs (((0,0),0),0)=Znth i qs d:=Znth_indep qs i _ d hi
  change Znth (4*i) raw 0=zquad_1 (Znth i qs (((0,0),0),0))+1 ∧ _ at hraw
  rw[hind] at hraw
  exact ⟨by omega,by omega,hraw⟩
theorem query_answer (a sums rows cols:List Int) (n:Int) (q:Quad)
    (hp:PrefixTables a sums rows cols n (n+1) ((n+1)*(n+1)))
    (hx:0 ≤ zquad_1 q ∧ zquad_1 q ≤ zquad_3 q ∧ zquad_3 q < n)
    (hy:0 ≤ zquad_2 q ∧ zquad_2 q ≤ zquad_4 q ∧ zquad_4 q < n):
    FlattenedWeightedSum a n q
      ((zquad_4 q-zquad_2 q+1)*(RectLookup rows (n+1) (zquad_1 q+1) (zquad_2 q+1) (zquad_3 q+1) (zquad_4 q+1)-
      (zquad_1 q+1)*RectLookup sums (n+1) (zquad_1 q+1) (zquad_2 q+1) (zquad_3 q+1) (zquad_4 q+1))+
      RectLookup cols (n+1) (zquad_1 q+1) (zquad_2 q+1) (zquad_3 q+1) (zquad_4 q+1)-
      zquad_2 q*RectLookup sums (n+1) (zquad_1 q+1) (zquad_2 q+1) (zquad_3 q+1) (zquad_4 q+1)) := by
  obtain ⟨hs,hr,hc⟩:=tables_lookup a sums rows cols n (n+1) (zquad_1 q+1) (zquad_2 q+1) (zquad_3 q+1) (zquad_4 q+1) (by omega) hp (by omega) (by omega)
  unfold FlattenedWeightedSum
  rw[hs,hr,hc]
  simp only[Int.add_sub_cancel]
  have he:=weighted_identity a n (zquad_1 q) (zquad_3 q+1) (zquad_2 q) (zquad_4 q+1)
  have hwidth:zquad_4 q+1-zquad_2 q=zquad_4 q-zquad_2 q+1:=by ring
  simpa only[hwidth] using he
theorem output_zero (a:List Int) (n:Int) (qs:List Quad):OutputPrefix a n qs [] 0 := by
  refine ⟨rfl,?_⟩
  rw[Zsublist_nil qs 0 0 (by omega)];exact .nil
theorem output_step (a:List Int) (n:Int) (qs:List Quad) (out:List Int) (i v:Int) (d:Quad)
    (hi:0 ≤ i ∧ i < Zlength qs) (hp:OutputPrefix a n qs out i) (hv:FlattenedWeightedSum a n (Znth i qs d) v):
    OutputPrefix a n qs (out++[v]) (i+1) := by
  refine ⟨?_,?_⟩
  · rw[Zlength_app,Zlength_cons,Zlength_nil,hp.1];rfl
  · rw[sublist_split 0 (i+1) i qs (by omega) (by omega),sublist_single d i qs hi]
    exact hp.2.append (.cons hv .nil)
theorem output_complete (a:List Int) (n:Int) (qs:List Quad) (out:List Int)
    (hp:OutputPrefix a n qs out (Zlength qs)):Spec a n qs out := by
  have hh:=hp.2
  rw[sublist_self qs (Zlength qs) rfl] at hh
  exact hh
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib
