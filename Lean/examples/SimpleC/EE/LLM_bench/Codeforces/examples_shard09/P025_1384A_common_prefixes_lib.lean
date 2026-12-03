import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import ListLib.Base.Positional
set_option maxHeartbeats 1500000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_lib
open AUXLib

def LCP (a b : List Int) (k : Int) : Prop :=
  (0≤k ∧ k≤min (Zlength a) (Zlength b)) ∧
  (∀ i,0≤i ∧ i<k → Znth i a 0=Znth i b 0) ∧
  ∀ j,(0≤j ∧ j≤min (Zlength a) (Zlength b)) →
    (∀ i,0≤i ∧ i<j → Znth i a 0=Znth i b 0) → j≤k
def Pre (_a : List Int) : Prop := True
def ValidAnswerString (s : List Int) : Prop :=
  (1≤Zlength s ∧ Zlength s≤200) ∧ Forall (fun c=>97≤c ∧ c≤122) s
def Spec (a : List Int) (out : List (List Int)) : Prop :=
  Zlength out=Zlength a+1 ∧ Forall ValidAnswerString out ∧
  ∀ i,0≤i ∧ i<Zlength a → LCP (Znth i out []) (Znth (i+1) out []) (Znth i a 0)
def BinaryAnswerString (s : List Int) : Prop :=
  Zlength s=200 ∧ ∀ q,0≤q ∧ q<200 → Znth q s 0=97 ∨ Znth q s 0=98
def EncodedRow (s : List Int) : List (Option Int) := (s++[0]).map some
def UnwrittenRow : List (Option Int) := List.replicate 201 none
def PrefixSpec (a : List Int) (done : Int) (out : List (List Int)) : Prop :=
  Zlength out=done ∧ Forall BinaryAnswerString out ∧
  ∀ i,0≤i ∧ i<done-1 → LCP (Znth i out []) (Znth (i+1) out []) (Znth i a 0)
def ProducedRows (a : List Int) (done : Int) (rows : List (List (Option Int))) : Prop :=
  (0≤done ∧ done≤Zlength a+1) ∧ ∃ out,PrefixSpec a done out ∧
    rows=out.map EncodedRow++List.replicate (Zlength a+1-done).toNat UnwrittenRow
def InitialRowProgress (n j : Int) (rows : List (List (Option Int))) : Prop :=
  (0≤j ∧ j≤200) ∧ rows=((List.replicate j.toNat 97).map some++List.replicate (201-j).toNat none)::List.replicate n.toNat UnwrittenRow
def CopyRowPrefix (s : List Int) (j : Int) : List (Option Int) :=
  (sublist 0 j (s++[0])).map some++List.replicate (201-j).toNat none
def CopyProgress (a : List Int) (i j : Int) (rows : List (List (Option Int))) : Prop :=
  (0≤i ∧ i<Zlength a) ∧ (0≤j ∧ j≤201) ∧ ∃ out,PrefixSpec a (i+1) out ∧
    rows=out.map EncodedRow++CopyRowPrefix (Znth i out []) j::List.replicate (Zlength a-i-1).toNat UnwrittenRow

theorem nth_map {A B : Type} (f : A→B) (xs : List A) (i : Int) (d : A) (e : B)
    (hi : 0≤i ∧ i<Zlength xs) : Znth i (xs.map f) e=f (Znth i xs d) :=
  ListLib.Znth_map f xs i d e hi
theorem nth_left {A : Type} (xs ys : List A) (i : Int) (d : A) (hi : 0≤i ∧ i<Zlength xs) :
    Znth i (xs++ys) d=Znth i xs d := ListLib.app_Znth1 d xs ys i hi
theorem length_map {A B : Type} (f : A→B) (xs : List A) : Zlength (xs.map f)=Zlength xs :=
  ListLib.Zlength_map f xs
theorem length_encoded (s : List Int) : Zlength (EncodedRow s)=Zlength s+1 := by
  unfold EncodedRow
  rw [length_map,Zlength_app]
  rfl
theorem encoded_nth (s : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength s+1) :
    Znth i (EncodedRow s) none=some (Znth i (s++[0]) 0) :=
  nth_map some (s++[0]) i 0 none (by rw[Zlength_app];exact hi)
theorem binary_valid (s : List Int) (h : BinaryAnswerString s) : ValidAnswerString s := by
  refine ⟨by rw[h.1];omega,(Forall_Znth _ 0 s).mpr ?_⟩
  intro i hi
  have hh:=h.2 i (by rw[←h.1];exact hi)
  rcases hh with hh|hh <;> omega
theorem binary_read (out : List (List Int)) (i : Int) (h : Forall BinaryAnswerString out)
    (hi : 0≤i ∧ i<Zlength out) : BinaryAnswerString (Znth i out []) :=
  (Forall_Znth _ [] out).mp h i hi
theorem repeat_binary : BinaryAnswerString (List.replicate 200 97) := by
  refine ⟨rfl,?_⟩
  intro i hi
  left
  exact Znth_repeat_lt 0 200 i 97 hi
theorem toggle (s : List Int) (k v : Int) (hs : BinaryAnswerString s)
    (hk : 0≤k ∧ k<200) (hv : v=97 ∨ v=98) (hne : Znth k s 0≠v) :
    BinaryAnswerString (replace_Znth k v s) ∧ LCP s (replace_Znth k v s) k := by
  have hlen:=Zlength_replace_Znth s k v
  have hk' : 0≤k ∧ k<Zlength s := by rw[hs.1];exact hk
  refine ⟨⟨hlen.trans hs.1,?_⟩,⟨by rw[hlen,hs.1];omega,?_,?_⟩⟩
  · intro i hi
    by_cases he : i=k
    · rw[he,Znth_replace_Znth_Same 0 s k v hk'];exact hv
    · rw[Znth_replace_Znth_Diff 0 s k i v hk' (by rw[hs.1];exact hi) (Ne.symm he)]
      exact hs.2 i hi
  · intro i hi
    symm
    exact Znth_replace_Znth_Diff 0 s k i v hk' (by omega) (by omega)
  · intro j hj he
    by_contra hn
    have hh:=he k ⟨hk.1,by omega⟩
    rw[Znth_replace_Znth_Same 0 s k v hk'] at hh
    exact hne hh
theorem encoded_replace (s : List Int) (k v : Int) (hk : 0≤k ∧ k<Zlength s) :
    replace_Znth k (some v) (EncodedRow s)=EncodedRow (replace_Znth k v s) := by
  unfold EncodedRow
  have he : replace_Znth k (some v) ((s++[0]).map some)=(replace_Znth k v (s++[0])).map some := (ListLib.map_replace_Znth some k (s++[0]) v).symm
  rw[he]
  have hh : replace_Znth k v (s++[0])=replace_Znth k v s++[0] := ListLib.replace_Znth_app_l k v s [0] hk.1 hk.2
  rw[hh]
theorem append_row (a : List Int) (out : List (List Int)) (i : Int) (row : List Int)
    (hp : PrefixSpec a (i+1) out) (hi : 0≤i) (hr : BinaryAnswerString row)
    (hlcp : LCP (Znth i out []) row (Znth i a 0)) : PrefixSpec a (i+2) (out++[row]) := by
  refine ⟨?_,?_,?_⟩
  · rw[Zlength_app,hp.1];change i+1+1=i+2;omega
  · apply (Forall_Znth _ [] (out++[row])).mpr
    intro q hq
    have hl : Zlength (out++[row])=Zlength out+1 := by rw[Zlength_app];rfl
    by_cases hlt : q<Zlength out
    · rw[nth_left out [row] q [] ⟨hq.1,hlt⟩]
      exact binary_read out q hp.2.1 ⟨hq.1,hlt⟩
    · have he : q=Zlength out := by omega
      rw[he,app_Znth2 [] out [row] (Zlength out) (Int.le_refl _),Int.sub_self]
      exact hr
  · intro q hq
    rw[nth_left out [row] q [] (by rw[hp.1];omega)]
    by_cases he : q=i
    · rw[he,app_Znth2 [] out [row] (i+1) (by rw[hp.1]),hp.1,Int.sub_self]
      exact hlcp
    · rw[nth_left out [row] (q+1) [] (by rw[hp.1];omega)]
      exact hp.2.2 q (by omega)
theorem produced_final (a : List Int) (rows : List (List (Option Int)))
    (h : ProducedRows a (Zlength a+1) rows) :
    ∃ out,Spec a out ∧ (∀ i,0≤i ∧ i<Zlength out → Zlength (Znth i out [])=200) ∧ rows=out.map EncodedRow := by
  obtain ⟨_,out,hp,he⟩:=h
  refine ⟨out,⟨hp.1,?_,?_⟩,?_,?_⟩
  · exact (Forall_Znth _ [] out).mpr (fun i hi=>binary_valid _ (binary_read out i hp.2.1 hi))
  · intro i hi;exact hp.2.2 i (by omega)
  · intro i hi;exact (binary_read out i hp.2.1 hi).1
  · simpa only [Int.sub_self,Int.toNat_zero,List.replicate_zero,List.append_nil] using he

theorem replace_frontier {A : Type} (xs ys : List A) (old v : A) :
    replace_Znth (Zlength xs) v (xs++old::ys)=xs++v::ys := by
  change replace_nth xs.length (xs++old::ys) v=xs++v::ys
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.length_cons,List.cons_append,replace_nth,ih]
theorem nth_frontier {A : Type} (xs ys : List A) (v d : A) :
    Znth (Zlength xs) (xs++v::ys) d=v := by
  rw[app_Znth2 d xs (v::ys) (Zlength xs) (Int.le_refl _),Int.sub_self]
  rfl
theorem prefix_length (s : List Int) (j : Int) (hj : 0≤j ∧ j≤Zlength s+1) :
    Zlength (sublist 0 j (s++[0]))=j := by
  unfold Zlength
  rw[sublist_length 0 j (s++[0]) ⟨Int.le_refl _,hj.1⟩ (by rw[Zlength_app];exact hj.2)]
  rw[Int.sub_zero]
  exact Int.toNat_of_nonneg hj.1
theorem copy_row_zero (s : List Int) : CopyRowPrefix s 0=UnwrittenRow := by
  unfold CopyRowPrefix
  rw[Zsublist_nil (s++[0]) 0 0 (Int.le_refl _)]
  rfl
theorem copy_row_complete (s : List Int) (hs : Zlength s=200) : CopyRowPrefix s 201=EncodedRow s := by
  unfold CopyRowPrefix
  rw[sublist_self (s++[0]) 201 (by rw[Zlength_app,hs];rfl)]
  exact List.append_nil _
theorem copy_row_step (s : List Int) (j : Int) (hs : Zlength s=200) (hj : 0≤j ∧ j<201) :
    replace_Znth j (some (Znth j (s++[0]) 0)) (CopyRowPrefix s j)=CopyRowPrefix s (j+1) := by
  have hlen:=prefix_length s j (by rw[hs];omega)
  have hm : Zlength ((sublist 0 j (s++[0])).map some)=j := (length_map _ _).trans hlen
  have hn : (201-j).toNat=(200-j).toNat+1 := by omega
  have hn' : (201-(j+1)).toNat=(200-j).toNat := by omega
  have hsplit : sublist 0 (j+1) (s++[0])=sublist 0 j (s++[0])++[Znth j (s++[0]) 0] := by
    rw[sublist_split 0 (j+1) j (s++[0]) (by omega) (by rw[Zlength_app,hs];change j≤j+1 ∧ j+1≤200+1;omega),sublist_single 0 j (s++[0]) (by rw[Zlength_app,hs];change 0≤j ∧ j<200+1;omega)]
  unfold CopyRowPrefix
  have hw:=replace_frontier ((sublist 0 j (s++[0])).map some) (List.replicate (200-j).toNat none) none (some (Znth j (s++[0]) 0))
  rw[hm] at hw
  rw[hn,List.replicate_succ,hw,hsplit,List.map_append]
  rw[hn']
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
theorem initial_zero (n : Int) (hn : 0≤n) :
    InitialRowProgress n 0 (List.replicate (n+1).toNat UnwrittenRow) := by
  refine ⟨by omega,?_⟩
  rw[show (n+1).toNat=n.toNat+1 by omega,List.replicate_succ]
  rfl
theorem initial_step (n j : Int) (rows : List (List (Option Int))) (d : List (Option Int))
    (hj : j<200) (h : InitialRowProgress n j rows) :
    InitialRowProgress n (j+1) (replace_Znth 0 (replace_Znth j (some 97) (Znth 0 rows d)) rows) := by
  obtain ⟨hb,rfl⟩:=h
  refine ⟨by omega,?_⟩
  have hm : Zlength ((List.replicate j.toNat (97:Int)).map some)=j := by
    rw[length_map];change (List.replicate j.toNat (97:Int)).length=j;rw[List.length_replicate];omega
  have hn : (201-j).toNat=(200-j).toNat+1 := by omega
  change (replace_Znth j (some 97) ((List.replicate j.toNat (97:Int)).map some++List.replicate (201-j).toNat none))::_=_
  have hw:=replace_frontier ((List.replicate j.toNat (97:Int)).map some) (List.replicate (200-j).toNat none) none (some 97)
  rw[hm] at hw
  rw[hn,List.replicate_succ,hw]
  rw[show (j+1).toNat=j.toNat+1 by omega,show (201-(j+1)).toNat=(200-j).toNat by omega]
  have hs : List.replicate (j.toNat+1) (97:Int)=List.replicate j.toNat 97++[97] := by
    rw[List.replicate_add];rfl
  rw[hs,List.map_append]
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
theorem initial_finish (a : List Int) (n : Int) (rows : List (List (Option Int))) (d : List (Option Int))
    (hn : n=Zlength a) (h : InitialRowProgress n 200 rows) :
    ProducedRows a 1 (replace_Znth 0 (replace_Znth 200 (some 0) (Znth 0 rows d)) rows) := by
  obtain ⟨_,rfl⟩:=h
  refine ⟨⟨by omega,by have hh:=Zlength_nonneg a;omega⟩,[List.replicate 200 97],⟨rfl,?_,?_⟩,?_⟩
  · apply (Forall_Znth _ [] _).mpr
    intro i hi
    have he : i=0 := by change 0≤i ∧ i<1 at hi;omega
    rw[he];exact repeat_binary
  · intro i hi;omega
  · have hm : Zlength ((List.replicate 200 (97:Int)).map some)=200 := rfl
    change (replace_Znth 200 (some 0) ((List.replicate 200 (97:Int)).map some++[none]))::_=_
    rw[←hm,replace_frontier]
    unfold EncodedRow
    rw[show Zlength a+1-1=n by omega]
    simp only [List.map_cons,List.map_nil,List.map_append,List.cons_append,List.nil_append]
theorem copy_start (a : List Int) (i : Int) (rows : List (List (Option Int)))
    (hi : 0≤i ∧ i<Zlength a) (h : ProducedRows a (i+1) rows) : CopyProgress a i 0 rows := by
  obtain ⟨_,out,hp,rfl⟩:=h
  refine ⟨hi,by omega,out,hp,?_⟩
  rw[copy_row_zero,show (Zlength a+1-(i+1)).toNat=(Zlength a-i-1).toNat+1 by omega,List.replicate_succ]
theorem copy_source (a : List Int) (i j : Int) (rows : List (List (Option Int)))
    (d : List (Option Int)) (h : CopyProgress a i j rows) :
    ∃ out,PrefixSpec a (i+1) out ∧ BinaryAnswerString (Znth i out []) ∧
      Znth i rows d=EncodedRow (Znth i out []) ∧
      Znth (i+1) rows d=CopyRowPrefix (Znth i out []) j := by
  obtain ⟨hi,_,out,hp,rfl⟩:=h
  have hh : 0≤i ∧ i<Zlength out := by rw[hp.1];omega
  refine ⟨out,hp,binary_read out i hp.2.1 hh,?_,?_⟩
  · rw[nth_left _ _ i d (by rw[length_map];exact hh),nth_map EncodedRow out i [] d hh]
  · rw[←hp.1,←length_map EncodedRow out,nth_frontier]

theorem copy_step (a : List Int) (i j v : Int) (rows : List (List (Option Int))) (d : List (Option Int))
    (hj : j<201) (h : CopyProgress a i j rows) (hv : Znth j (Znth i rows d) none=some v) :
    CopyProgress a i (j+1) (replace_Znth (i+1) (replace_Znth j (some v) (Znth (i+1) rows d)) rows) := by
  obtain ⟨hi,hj0,out,hp,rfl⟩:=h
  have hb:=binary_read out i hp.2.1 (by rw[hp.1];omega)
  have hlen : Zlength (out.map EncodedRow)=i+1 := (length_map _ _).trans hp.1
  have hsrc : Znth i (out.map EncodedRow++CopyRowPrefix (Znth i out []) j::List.replicate (Zlength a-i-1).toNat UnwrittenRow) d=EncodedRow (Znth i out []) := by
    rw[nth_left _ _ i d (by rw[hlen];omega),nth_map EncodedRow out i [] d (by rw[hp.1];omega)]
  rw[hsrc,encoded_nth _ j (by rw[hb.1];omega)] at hv
  have hv' : Znth j (Znth i out []++[0]) 0=v := Option.some.inj hv
  have ht:=nth_frontier (out.map EncodedRow) (List.replicate (Zlength a-i-1).toNat UnwrittenRow) (CopyRowPrefix (Znth i out []) j) d
  rw[hlen] at ht
  rw[ht,←hv',copy_row_step _ j hb.1 ⟨hj0.1,hj⟩]
  have hw:=replace_frontier (out.map EncodedRow) (List.replicate (Zlength a-i-1).toNat UnwrittenRow) (CopyRowPrefix (Znth i out []) j) (CopyRowPrefix (Znth i out []) (j+1))
  rw[hlen] at hw
  rw[hw]
  exact ⟨hi,by omega,out,hp,rfl⟩
theorem copy_flip (a : List Int) (i k v : Int) (rows : List (List (Option Int))) (d : List (Option Int))
    (h : CopyProgress a i 201 rows) (hk : k=Znth i a 0) (hk0 : 0≤k ∧ k<200)
    (hv : v=97 ∨ v=98) (hne : Znth k (Znth i rows d) none≠some v) :
    ProducedRows a (i+2) (replace_Znth (i+1) (replace_Znth k (some v) (Znth (i+1) rows d)) rows) := by
  obtain ⟨hi,_,out,hp,rfl⟩:=h
  have hb:=binary_read out i hp.2.1 (by rw[hp.1];omega)
  rw[copy_row_complete _ hb.1] at hne ⊢
  have hlen : Zlength (out.map EncodedRow)=i+1 := (length_map _ _).trans hp.1
  have hsrc : Znth i (out.map EncodedRow++EncodedRow (Znth i out [])::List.replicate (Zlength a-i-1).toNat UnwrittenRow) d=EncodedRow (Znth i out []) := by
    rw[nth_left _ _ i d (by rw[hlen];omega),nth_map EncodedRow out i [] d (by rw[hp.1];omega)]
  rw[hsrc,encoded_nth _ k (by rw[hb.1];omega),nth_left _ [0] k 0 (by rw[hb.1];exact hk0)] at hne
  have hne' : Znth k (Znth i out []) 0≠v := fun he=>hne (congrArg some he)
  obtain ⟨hnew,hlcp⟩:=toggle _ k v hb hk0 hv hne'
  have ht:=nth_frontier (out.map EncodedRow) (List.replicate (Zlength a-i-1).toNat UnwrittenRow) (EncodedRow (Znth i out [])) d
  rw[hlen] at ht
  rw[ht,encoded_replace _ k v (by rw[hb.1];exact hk0)]
  have hw:=replace_frontier (out.map EncodedRow) (List.replicate (Zlength a-i-1).toNat UnwrittenRow) (EncodedRow (Znth i out [])) (EncodedRow (replace_Znth k v (Znth i out [])))
  rw[hlen] at hw
  rw[hw]
  refine ⟨by omega,out++[replace_Znth k v (Znth i out [])],append_row a out i _ hp hi.1 hnew (by rw[←hk];exact hlcp),?_⟩
  rw[List.map_append,show Zlength a+1-(i+2)=Zlength a-i-1 by omega]
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
theorem copy_defined (a : List Int) (i j : Int) (rows : List (List (Option Int))) (d : List (Option Int))
    (h : CopyProgress a i j rows) (hq : 0≤j ∧ j<201) :
    ∃ v,Znth j (Znth i rows d) none=some v := by
  obtain ⟨out,hp,hb,he,_⟩:=copy_source a i j rows d h
  rw[he,encoded_nth _ j (by rw[hb.1];exact hq)]
  exact ⟨_,rfl⟩
theorem flip_defined (a : List Int) (i k : Int) (rows : List (List (Option Int))) (d : List (Option Int))
    (h : CopyProgress a i 201 rows) (hk : 0≤k ∧ k<200) :
    ∃ v,Znth k (Znth i rows d) none=some v ∧ (v=97 ∨ v=98) := by
  obtain ⟨out,hp,hb,he,_⟩:=copy_source a i 201 rows d h
  rw[he,encoded_nth _ k (by rw[hb.1];omega),nth_left _ [0] k 0 (by rw[hb.1];exact hk)]
  exact ⟨_,rfl,hb.2 k hk⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P025_1384A_common_prefixes_lib
