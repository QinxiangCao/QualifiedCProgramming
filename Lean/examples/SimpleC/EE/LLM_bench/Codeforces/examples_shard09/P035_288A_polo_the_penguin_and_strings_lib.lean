import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm
import ListLib.General.Presuffix
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def LexLE (a b : List Int) : Prop := a=b ∨
  (∃ i,(0≤i ∧ i<min (Zlength a) (Zlength b)) ∧ (∀ j,0≤j ∧ j<i → Znth j a 0=Znth j b 0) ∧ Znth i a 0<Znth i b 0) ∨
  (Zlength a<Zlength b ∧ ListLib.is_prefix a b)
noncomputable def Symbols (s : List Int) : Int := SumLib.sum (fun c:Int=>(97≤c ∧ c<123) ∧ c∈s) (fun _=>1)
noncomputable def PoloString (n k : Int) (s : List Int) : Prop := Zlength s=n ∧ Forall (fun c=>97≤c ∧ c≤122) s ∧
  Symbols s=k ∧ ∀ i,0≤i ∧ i<n-1 → Znth i s 0≠Znth (i+1) s 0
def Pre (_n _k : Int) : Prop := True
noncomputable def Spec (n k : Int) (out : Option (List Int)) : Prop :=
  (out=none ∧ ¬∃ s,PoloString n k s) ∨ (∃ s,out=some s ∧ PoloString n k s ∧ ∀ q,PoloString n k q → LexLE s q)
def P035ReturnBridge (out : Option (List Int)) (ret : Int) : Prop :=
  (out=none ∧ ret=0) ∨ ∃ xs,out=some xs ∧ ret=1
def AlternatingPrefix (m : Int) : List Int := (SumLib.Zrange 0 m).map (fun i=>97+Z.modulo i 2)
def IncreasingTail (m : Int) : List Int := (SumLib.Zrange 0 m).map (fun i=>99+i)
def PoloCandidate (n k : Int) : List Int := if k=1 then [97] else AlternatingPrefix (n-(k-2))++IncreasingTail (k-2)

theorem fold_ones {A : Type} (xs : List A) : xs.foldr (fun _ (acc : Int)=>1+acc) 0=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,List.length_cons,ih];omega

theorem card_bijection {A B : Type} (P : A→Prop) (Q : B→Prop) [SumLib.Finite P] [SumLib.Finite Q]
    (f : A→B) (g : B→A) (hf : ∀ x,P x → Q (f x)) (hg : ∀ y,Q y → P (g y))
    (hgf : ∀ x,P x → g (f x)=x) (hfg : ∀ y,Q y → f (g y)=y) :
    SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) := by
  let xs:=SumLib.enum (P:=P)
  let ys:=SumLib.enum (P:=Q)
  have hnd : (xs.map f).Nodup := List.Nodup.map_on (fun x hx y hy he=>by
    have hx':= (SumLib.enum_ok x).mpr hx
    have hy':= (SumLib.enum_ok y).mpr hy
    rw [←hgf x hx',←hgf y hy',he]) SumLib.enum_nodup
  have hm : ∀ y,y∈xs.map f ↔ y∈ys := by
    intro y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact (SumLib.enum_ok _).mp (hf x ((SumLib.enum_ok x).mpr hx))
    · intro hy
      have hy':=(SumLib.enum_ok y).mpr hy
      exact List.mem_map.mpr ⟨g y,(SumLib.enum_ok _).mp (hg y hy'),hfg y hy'⟩
  have h1 := List.Subperm.length_le (List.subperm_of_subset hnd (fun y hy=>(hm y).mp hy))
  have h2 := List.Subperm.length_le (List.subperm_of_subset (show ys.Nodup from SumLib.enum_nodup) (fun y hy=>(hm y).mpr hy))
  unfold SumLib.sum
  rw [fold_ones,fold_ones]
  change (xs.length:Int)=(ys.length:Int)
  rw [List.length_map] at h1 h2
  omega
theorem card_ext {A : Type} (P Q : A→Prop) [SumLib.Finite P] [SumLib.Finite Q] (he : ∀ x,P x ↔ Q x) :
    SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) :=
  card_bijection P Q id id (fun x=>(he x).mp) (fun x=>(he x).mpr) (fun _ _=>rfl) (fun _ _=>rfl)
theorem card_empty {A : Type} (P : A→Prop) [SumLib.Finite P] (he : ∀ x,¬P x) : SumLib.sum P (fun _=>1)=0 := by
  have hn : SumLib.enum (P:=P)=[] := by
    cases h:SumLib.enum (P:=P) with
    | nil => rfl
    | cons x xs =>
      have hx : x∈SumLib.enum (P:=P) := by rw[h];exact List.mem_cons_self
      exact False.elim (he x ((SumLib.enum_ok x).mpr hx))
  unfold SumLib.sum
  rw [hn]
  rfl

theorem range_length_aux (m : Nat) (lo : Int) : Zlength (SumLib.Zrange_aux lo m)=(m:Int) := by
  induction m generalizing lo with
  | zero => rfl
  | succ m ih => change Zlength (lo::SumLib.Zrange_aux (lo+1) m)=_;rw[Zlength_cons,ih];omega
theorem range_length (lo hi : Int) (h:lo≤hi) : Zlength (SumLib.Zrange lo hi)=hi-lo := by
  rw[SumLib.Zrange,range_length_aux,Int.toNat_of_nonneg (by omega)]
theorem range_nth_aux (m : Nat) (lo i : Int) (hi:0≤i ∧ i<(m:Int)) : Znth i (SumLib.Zrange_aux lo m) 0=lo+i := by
  induction m generalizing lo i with
  | zero => omega
  | succ m ih =>
    change Znth i (lo::SumLib.Zrange_aux (lo+1) m) 0=lo+i
    by_cases he:i=0
    · subst i;rw[Znth0_cons];omega
    · rw[Znth_cons 0 i lo _ (by omega),ih (lo+1) (i-1) (by omega)];omega
theorem range_nth (lo hi i : Int) (hr:lo≤hi) (h:0≤i ∧ i<hi-lo) : Znth i (SumLib.Zrange lo hi) 0=lo+i := by
  exact range_nth_aux (hi-lo).toNat lo i (by omega)
theorem range_snoc (i : Int) (hi:0≤i) : SumLib.Zrange 0 (i+1)=SumLib.Zrange 0 i++[i] := by
  unfold SumLib.Zrange
  rw[show (i+1-0).toNat=i.toNat+1 by omega,show (i-0).toNat=i.toNat by omega,SumLib.Zrange_aux_app]
  rw[Int.ofNat_eq_coe,Int.toNat_of_nonneg hi,Int.zero_add]
  rfl
theorem alt_snoc (i : Int) (hi:0≤i) : AlternatingPrefix i++[97+Z.modulo i 2]=AlternatingPrefix (i+1) := by
  rw[AlternatingPrefix,AlternatingPrefix,range_snoc i hi,List.map_append];rfl
theorem tail_snoc (i : Int) (hi:0≤i) : IncreasingTail i++[99+i]=IncreasingTail (i+1) := by
  rw[IncreasingTail,IncreasingTail,range_snoc i hi,List.map_append];rfl

theorem alt_length (m : Int) (hm:0≤m) : Zlength (AlternatingPrefix m)=m := by
  unfold AlternatingPrefix
  change ((List.map _ (SumLib.Zrange 0 m)).length:Int)=m
  rw[List.length_map]
  have h:=range_length 0 m hm
  change ((SumLib.Zrange 0 m).length:Int)=m-0 at h;omega
theorem tail_length (m : Int) (hm:0≤m) : Zlength (IncreasingTail m)=m := by
  unfold IncreasingTail
  change ((List.map _ (SumLib.Zrange 0 m)).length:Int)=m
  rw[List.length_map]
  have h:=range_length 0 m hm
  change ((SumLib.Zrange 0 m).length:Int)=m-0 at h;omega
theorem alt_nth (m i : Int) (hm:0≤m) (hi:0≤i ∧ i<m) : Znth i (AlternatingPrefix m) 0=97+Z.modulo i 2 := by
  have hl:=range_length 0 m hm
  have hr:0≤i ∧ i<Zlength (SumLib.Zrange 0 m) := by omega
  have h : Znth i (AlternatingPrefix m) 0=97+Z.modulo (Znth i (SumLib.Zrange 0 m) 0) 2 := ListLib.Znth_map _ _ i 0 0 hr
  rw[range_nth 0 m i hm (by omega),Int.zero_add] at h;exact h
theorem tail_nth (m i : Int) (hm:0≤m) (hi:0≤i ∧ i<m) : Znth i (IncreasingTail m) 0=99+i := by
  have hl:=range_length 0 m hm
  have hr:0≤i ∧ i<Zlength (SumLib.Zrange 0 m) := by omega
  have h : Znth i (IncreasingTail m) 0=99+Znth i (SumLib.Zrange 0 m) 0 := ListLib.Znth_map _ _ i 0 0 hr
  rw[range_nth 0 m i hm (by omega),Int.zero_add] at h;exact h

theorem candidate_multi (n k : Int) (hk:2≤k) : PoloCandidate n k=AlternatingPrefix (n-(k-2))++IncreasingTail (k-2) := by
  rw[PoloCandidate,if_neg (by omega)]
theorem candidate_length (n k : Int) (hk:2≤k) (hn:k≤n) : Zlength (PoloCandidate n k)=n := by
  rw[candidate_multi n k hk,Zlength_app,alt_length _ (by omega),tail_length _ (by omega)];omega
theorem candidate_nth (n k i : Int) (hk:2≤k) (hn:k≤n) (hi:0≤i ∧ i<n) :
    Znth i (PoloCandidate n k) 0=if i<n-(k-2) then 97+Z.modulo i 2 else 99+(i-(n-(k-2))) := by
  rw[candidate_multi n k hk]
  have hl:=alt_length (n-(k-2)) (by omega)
  by_cases he:i<n-(k-2)
  · rw[if_pos he]
    have h : Znth i (AlternatingPrefix (n-(k-2))++IncreasingTail (k-2)) 0=Znth i (AlternatingPrefix (n-(k-2))) 0 := ListLib.app_Znth1 0 _ _ i (show 0≤i ∧ i<Zlength (AlternatingPrefix (n-(k-2))) by omega)
    rw[h,alt_nth _ i (by omega) (by omega)]
  · rw[if_neg he,app_Znth2 0 _ _ i (by omega),hl,tail_nth _ _ (by omega) (by omega)]
theorem modulo_two (i : Int) : Z.modulo i 2=i%2 := Int.fmod_eq_emod_of_nonneg i (by omega)
theorem candidate_alpha (n k : Int) (hk:2≤k ∧ k≤26) (hn:k≤n) : Forall (fun c=>97≤c ∧ c≤122) (PoloCandidate n k) := by
  apply (Forall_Znth _ 0 _).mpr;intro i hi
  rw[candidate_length n k hk.1 hn] at hi
  rw[candidate_nth n k i hk.1 hn hi]
  split_ifs with hh
  · rw[modulo_two];omega
  · omega

theorem candidate_adjacent (n k i : Int) (hk:2≤k) (hn:k≤n) (hi:0≤i ∧ i<n-1) : Znth i (PoloCandidate n k) 0≠Znth (i+1) (PoloCandidate n k) 0 := by
  rw[candidate_nth n k i hk hn (by omega),candidate_nth n k (i+1) hk hn (by omega)]
  split_ifs <;> (try simp only[modulo_two]) <;> omega

theorem candidate_mem (n k c : Int) (hk:2≤k) (hn:k≤n) : c∈PoloCandidate n k ↔ 97≤c ∧ c<97+k := by
  rw[candidate_multi n k hk,List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨i,hi,he⟩:=List.mem_map.mp h
      have hb:0≤i ∧ i<n-(k-2) := (SumLib.In_Zrange 0 _ i).mpr hi
      rw[modulo_two] at he;omega
    · obtain ⟨i,hi,he⟩:=List.mem_map.mp h
      have hb:0≤i ∧ i<k-2 := (SumLib.In_Zrange 0 _ i).mpr hi
      omega
  · intro hc
    by_cases h:c<99
    · left
      have he:c=97 ∨ c=98 := by omega
      rcases he with rfl|rfl
      · exact List.mem_map.mpr ⟨0,(SumLib.In_Zrange 0 _ 0).mp (by omega),rfl⟩
      · exact List.mem_map.mpr ⟨1,(SumLib.In_Zrange 0 _ 1).mp (by omega),rfl⟩
    · right
      exact List.mem_map.mpr ⟨c-99,(SumLib.In_Zrange 0 _ _).mp (by omega),by omega⟩
theorem candidate_symbols (n k : Int) (hk:2≤k ∧ k≤26) (hn:k≤n) : Symbols (PoloCandidate n k)=k := by
  have h:=card_ext (fun c:Int=>(97≤c ∧ c<123) ∧ c∈PoloCandidate n k) (fun c:Int=>97≤c ∧ c<97+k) (by
    intro c;dsimp only;rw[candidate_mem n k c hk.1 hn];omega)
  unfold Symbols;rw[h,SumLib.sum_Z_range_const 97 (97+k) 1 (by omega)];ring

theorem symbols_length (s : List Int) : Symbols s≤Zlength s := by
  let P:=fun c:Int=>(97≤c ∧ c<123) ∧ c∈s
  have hs:(SumLib.enum (P:=P)).length≤s.length := List.Subperm.length_le (List.subperm_of_subset SumLib.enum_nodup (fun c hc=>((SumLib.enum_ok c).mpr hc).2))
  unfold Symbols SumLib.sum;rw[fold_ones]
  change ((SumLib.enum (P:=P)).length:Int)≤(s.length:Int)
  omega

theorem prefix_symbols_bound (q : List Int) (x lo hi : Int) (hx:0≤x ∧ x<Zlength q)
    (hb:∀ j,0≤j ∧ j≤x → lo≤Znth j q 0 ∧ Znth j q 0<hi) : Symbols q≤hi-lo+(Zlength q-(x+1)) := by
  let P:=fun c:Int=>(97≤c ∧ c<123) ∧ c∈q
  have hpre:Forall (fun c=>lo≤c ∧ c<hi) (sublist 0 (x+1) q) := by
    apply (Forall_Znth _ 0 _).mpr;intro j hj
    have hl:Zlength (sublist 0 (x+1) q)=x+1 := ListLib.Zlength_sublist0 _ q (show 0≤x+1 ∧ x+1≤Zlength q by omega)
    rw[hl] at hj
    have he : Znth j (sublist 0 (x+1) q) 0=Znth j q 0 := ListLib.Znth_sublist0 0 j (x+1) q (by omega)
    rw[he]
    exact hb j (by omega)
  have hsplit:q=sublist 0 (x+1) q++sublist (x+1) (Zlength q) q := by
    rw[←sublist_split 0 (Zlength q) (x+1) q (by omega) (by omega),sublist_self q _ rfl]
  have hin:(SumLib.enum (P:=P))⊆SumLib.Zrange lo hi++sublist (x+1) (Zlength q) q := by
    intro c hc
    have hm:=((SumLib.enum_ok c).mpr hc).2
    rw[hsplit,List.mem_append] at hm
    rcases hm with hm|hm
    · exact List.mem_append.mpr (Or.inl ((SumLib.In_Zrange lo hi c).mp (hpre.mem hm)))
    · exact List.mem_append.mpr (Or.inr hm)
  have hn:=List.Subperm.length_le (List.subperm_of_subset SumLib.enum_nodup hin)
  have hr:=hb 0 (by omega)
  have hl:=range_length lo hi (by omega)
  have ht:Zlength (sublist (x+1) (Zlength q) q)=Zlength q-(x+1) := ListLib.Zlength_sublist _ _ q (by omega) (le_refl _)
  unfold Symbols SumLib.sum;rw[fold_ones]
  change ((SumLib.enum (P:=P)).length:Int)≤hi-lo+(Zlength q-(x+1))
  rw[List.length_append] at hn
  change ((SumLib.Zrange lo hi).length:Int)=hi-lo at hl
  change ((sublist (x+1) (Zlength q) q).length:Int)=Zlength q-(x+1) at ht
  unfold SumLib.enum at *
  omega

theorem first_difference (a b : List Int) (hl:Zlength a=Zlength b) (hne:a≠b) :
    ∃ i,(0≤i ∧ i<Zlength a) ∧ (∀ j,0≤j ∧ j<i → Znth j a 0=Znth j b 0) ∧ Znth i a 0≠Znth i b 0 := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact False.elim (hne rfl)
    | cons y ys => rw[Zlength_nil,Zlength_cons] at hl;have hh:=Zlength_nonneg ys;omega
  | cons x xs ih => cases b with
    | nil => rw[Zlength_cons,Zlength_nil] at hl;have hh:=Zlength_nonneg xs;omega
    | cons y ys =>
      rw[Zlength_cons,Zlength_cons] at hl
      by_cases he:x=y
      · subst y
        have ht:xs≠ys := fun he=>hne (congrArg (List.cons x) he)
        rcases ih ys (by omega) ht with ⟨i,hi,hp,hd⟩
        refine ⟨i+1,?_,?_,?_⟩
        · rw[Zlength_cons];omega
        · intro j hj;by_cases hz:j=0
          · subst j;rfl
          · rw[Znth_cons 0 j x xs (by omega),Znth_cons 0 j x ys (by omega)];exact hp (j-1) (by omega)
        · rw[Znth_cons 0 (i+1) x xs (by omega),Znth_cons 0 (i+1) x ys (by omega),show i+1-1=i by omega];exact hd
      · exact ⟨0,by rw[Zlength_cons];have hh:=Zlength_nonneg xs;omega,fun j hj=>by omega,he⟩

theorem candidate_lex (n k : Int) (q : List Int) (hk:2≤k ∧ k≤26) (hn:k≤n) (hq:PoloString n k q) : LexLE (PoloCandidate n k) q := by
  by_cases he:PoloCandidate n k=q
  · exact Or.inl he
  · rcases hq with ⟨hql,hqa,hqc,hqadj⟩
    have hcl:=candidate_length n k hk.1 hn
    rcases first_difference (PoloCandidate n k) q (by omega) he with ⟨x,hx,hpre,hdiff⟩
    refine Or.inr (Or.inl ⟨x,by rw[hcl,hql,min_self];omega,hpre,?_⟩)
    have hqx:= (Forall_Znth _ 0 q).mp hqa x (by omega)
    have hcx:=candidate_nth n k x hk.1 hn (by omega)
    rw[hcx] at hdiff ⊢
    by_cases hpx:x<n-(k-2)
    · rw[if_pos hpx,modulo_two] at hdiff ⊢
      by_cases hz:x%2=0
      · omega
      · have hodd:x%2=1 := by omega
        have hpos:1≤x := by omega
        have hp:=hpre (x-1) (by omega)
        rw[candidate_nth n k (x-1) hk.1 hn (by omega),if_pos (by omega),modulo_two] at hp
        have hadj:=hqadj (x-1) (by omega)
        rw[show x-1+1=x by omega] at hadj
        omega
    · rw[if_neg hpx] at hdiff ⊢
      by_contra hbad
      have hsmall:Znth x q 0<99+(x-(n-(k-2))) := by omega
      have hbound:=prefix_symbols_bound q x 97 (99+(x-(n-(k-2)))) (by omega) (by
        intro p hp
        have hpa:97≤Znth p q 0 ∧ Znth p q 0≤122 := (Forall_Znth _ 0 q).mp hqa p (by omega)
        refine ⟨hpa.1,?_⟩
        by_cases he:p=x
        · subst p;exact hsmall
        · have hpq:=hpre p (by omega)
          rw[candidate_nth n k p hk.1 hn (by omega)] at hpq
          split_ifs at hpq with hb
          · rw[modulo_two] at hpq;omega
          · omega)
      omega

theorem candidate_spec (n k : Int) (hk:2≤k ∧ k≤26) (hn:k≤n) : Spec n k (some (PoloCandidate n k)) := by
  exact Or.inr ⟨PoloCandidate n k,rfl,⟨candidate_length n k hk.1 hn,candidate_alpha n k hk hn,candidate_symbols n k hk hn,
    fun i hi=>candidate_adjacent n k i hk.1 hn hi⟩,fun q hq=>candidate_lex n k q hk hn hq⟩

theorem card_one_equal {A : Type} (P : A → Prop) [SumLib.Finite P] (x y : A) (h:SumLib.sum P (fun _=>1)=1) (hx:P x) (hy:P y) : x=y := by
  have hx':= (SumLib.enum_ok x).mp hx
  have hy':= (SumLib.enum_ok y).mp hy
  change x∈SumLib.enum (P:=P) at hx'
  change y∈SumLib.enum (P:=P) at hy'
  unfold SumLib.sum at h;rw[fold_ones] at h
  cases he:SumLib.enum (P:=P) with
  | nil => rw[he,List.length_nil] at h;omega
  | cons a xs => cases xs with
    | nil => rw[he,List.mem_singleton] at hx' hy';exact hx'.trans hy'.symm
    | cons b bs => rw[he,List.length_cons,List.length_cons] at h;omega

theorem one_symbol_short (n : Int) (s : List Int) (h:PoloString n 1 s) : n≤1 := by
  rcases h with ⟨hl,ha,hc,hadj⟩
  cases s with
  | nil => rw[Zlength_nil] at hl;omega
  | cons a xs => cases xs with
    | nil => have he : Zlength ([a] : List Int)=1 := rfl;rw[he] at hl;omega
    | cons b bs =>
      have ha':97≤a ∧ a≤122 := ha.mem List.mem_cons_self
      have hb':97≤b ∧ b≤122 := ha.mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hab:=card_one_equal (fun c:Int=>(97≤c ∧ c<123) ∧ c∈a::b::bs) a b hc
        ⟨by omega,List.mem_cons_self⟩ ⟨by omega,List.mem_cons_of_mem _ List.mem_cons_self⟩
      have hlen:2≤Zlength (a::b::bs) := by rw[Zlength_cons,Zlength_cons];have hh:=Zlength_nonneg bs;omega
      have hneq:=hadj 0 (by omega)
      exact False.elim (hneq hab)

theorem impossible_many (n k : Int) (hn:n<k) : Spec n k none := by
  left;refine ⟨rfl,?_⟩;rintro ⟨s,hl,ha,hc,hadj⟩
  have hh:=symbols_length s;omega
theorem impossible_one (n : Int) (hn:1<n) : Spec n 1 none := by
  left;refine ⟨rfl,?_⟩;rintro ⟨s,hs⟩;have hh:=one_symbol_short n s hs;omega

theorem singleton_spec : Spec 1 1 (some [97]) := by
  have hsym : Symbols ([97] : List Int)=1 := by
    have hh:=card_ext (fun c:Int=>(97≤c ∧ c<123) ∧ c∈([97]:List Int)) (fun c:Int=>97≤c ∧ c<98) (by
      intro c;dsimp only;rw[List.mem_singleton];omega)
    unfold Symbols;rw[hh,SumLib.sum_Z_range_const 97 98 1 (by omega)];rfl
  right;refine ⟨[97],rfl,⟨rfl,Forall.cons (by omega) Forall.nil,hsym,fun i hi=>by omega⟩,?_⟩
  intro q hq
  by_cases he:([97]:List Int)=q
  · exact Or.inl he
  · have hlen:Zlength ([97]:List Int)=Zlength q := by have h:=hq.1;change (1:Int)=Zlength q;omega
    rcases first_difference [97] q hlen he with ⟨i,hi,hp,hd⟩
    have hz:i=0 := by change 0≤i ∧ i<1 at hi;omega
    subst i
    have hq0:97≤Znth 0 q 0 ∧ Znth 0 q 0≤122 := (Forall_Znth _ 0 q).mp hq.2.1 0 (by rw[←hlen];exact ⟨by omega,by decide⟩)
    exact Or.inr (Or.inl ⟨0,by rw[hq.1];exact ⟨by omega,by decide⟩,fun j hj=>by omega,by change 97<Znth 0 q 0;change (97:Int)≠Znth 0 q 0 at hd;omega⟩)
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib
