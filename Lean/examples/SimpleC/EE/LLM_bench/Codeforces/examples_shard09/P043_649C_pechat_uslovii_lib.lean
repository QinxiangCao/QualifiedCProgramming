import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib
open AUXLib
namespace Wood
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib (slice_length slice_read slice_snoc append_read append_last)
end Wood

def CanPrint (pages:List Int) (x y teams:Int) : Prop := ∃chosen doubles singles:List Int,
  Zlength chosen=Zlength pages ∧ Zlength doubles=Zlength pages ∧ Zlength singles=Zlength pages ∧
  Forall (fun z=>z=0 ∨ z=1) chosen ∧ Forall (fun z=>0≤z) doubles ∧ Forall (fun z=>0≤z) singles ∧
  sum chosen=teams ∧ sum doubles≤x ∧ sum singles≤y ∧
  ∀i,0≤i ∧ i<Zlength pages→ (Znth i chosen 0=1→Znth i pages 0≤2*Znth i doubles 0+Znth i singles 0) ∧
    (Znth i chosen 0=0→Znth i doubles 0=0 ∧ Znth i singles 0=0)
def Pre (_pages:List Int) (_x _y:Int) : Prop := True
def Spec (pages:List Int) (x y out:Int) : Prop := CanPrint pages x y out ∧ ∀k,CanPrint pages x y k→k≤out
def CanPrintAll (pages:List Int) (x y:Int) : Prop := CanPrint pages x y (Zlength pages)
def PrefixResourceState (pages:List Int) (x0 y0 processed x y:Int) : Prop :=
  ∀suffix,CanPrintAll (sublist 0 processed pages++suffix) x0 y0 ↔ CanPrintAll suffix x y

theorem nonnegative_sum (xs:List Int) (hn:Forall (fun x=>0≤x) xs) : 0≤sum xs := by
  induction hn with
  | nil => exact le_refl 0
  | @cons x xs hx ht ih => change 0≤x+sum xs;omega

theorem binary_sum_bounds (xs:List Int) (hn:Forall (fun x=>x=0 ∨ x=1) xs) : 0≤sum xs ∧ sum xs≤Zlength xs := by
  induction hn with
  | nil => exact ⟨le_refl 0,le_refl 0⟩
  | @cons x xs hx ht ih =>
    rw[Zlength_cons]
    change 0≤x+sum xs ∧ x+sum xs≤Zlength xs+1
    rcases hx with rfl|rfl <;> omega

theorem print_bounds (pages:List Int) (x y teams:Int) (hp:CanPrint pages x y teams) :
    0≤x ∧ 0≤y ∧ 0≤teams ∧ teams≤Zlength pages := by
  obtain ⟨cs,ds,ss,hlc,hld,hls,hc,hd,hs,hct,hdt,hst,hi⟩:=hp
  have :=nonnegative_sum ds hd
  have :=nonnegative_sum ss hs
  have :=binary_sum_bounds cs hc
  omega

theorem print_nil (x y teams:Int) : CanPrint [] x y teams ↔ 0≤x ∧ 0≤y ∧ teams=0 := by
  constructor
  · intro hp
    have hb:=print_bounds [] x y teams hp
    change 0≤x ∧ 0≤y ∧ 0≤teams ∧ teams≤0 at hb
    omega
  · intro ⟨hx,hy,he⟩
    subst teams
    exact ⟨[],[],[],rfl,rfl,rfl,Forall.nil,Forall.nil,Forall.nil,rfl,hx,hy,fun i hi=>False.elim (by change 0≤i ∧ i<0 at hi;omega)⟩

theorem forall_cons_tail {α:Type} (P:α→Prop) (a:α) (xs:List α) (h:Forall P (a::xs)) : Forall P xs :=
  Forall.iff_forall_mem.mpr (fun x hx=>h.mem (List.mem_cons.mpr (Or.inr hx)))

theorem print_cons (p:Int) (pages:List Int) (x y teams:Int) :
    CanPrint (p::pages) x y teams ↔ CanPrint pages x y teams ∨
      ∃d s,0≤d ∧ 0≤s ∧ p≤2*d+s ∧ CanPrint pages (x-d) (y-s) (teams-1) := by
  constructor
  · intro hp
    obtain ⟨cs,ds,ss,hlc,hld,hls,hc,hd,hs,hct,hdt,hst,hi⟩:=hp
    have hlen:=Zlength_nonneg pages
    cases cs with
    | nil => rw[Zlength_nil,Zlength_cons] at hlc;omega
    | cons c cs =>
      cases ds with
      | nil => rw[Zlength_nil,Zlength_cons] at hld;omega
      | cons d ds =>
        cases ss with
        | nil => rw[Zlength_nil,Zlength_cons] at hls;omega
        | cons s ss =>
          have hhead:=hi 0 (by rw[Zlength_cons];omega)
          simp only[Znth0_cons] at hhead
          have hc0:c=0 ∨ c=1 := hc.mem (List.mem_cons.mpr (Or.inl rfl))
          have hd0:0≤d := hd.mem (List.mem_cons.mpr (Or.inl rfl))
          have hs0:0≤s := hs.mem (List.mem_cons.mpr (Or.inl rfl))
          have htail:∀i,0≤i ∧ i<Zlength pages→ (Znth i cs 0=1→Znth i pages 0≤2*Znth i ds 0+Znth i ss 0) ∧
              (Znth i cs 0=0→Znth i ds 0=0 ∧ Znth i ss 0=0) := by
            intro i hb
            have hh:=hi (i+1) (by rw[Zlength_cons];omega)
            have hread:∀(a:Int) (tail:List Int),Znth (i+1) (a::tail) 0=Znth i tail 0 := by
              intro a tail
              rw[Znth_cons 0 (i+1) a tail (by omega),Int.add_sub_cancel]
            simp only[hread] at hh
            exact hh
          rw[Zlength_cons,Zlength_cons] at hlc hld hls
          change c+sum cs=teams at hct
          change d+sum ds≤x at hdt
          change s+sum ss≤y at hst
          rcases hc0 with rfl|rfl
          · obtain ⟨rfl,rfl⟩:=hhead.2 rfl
            exact Or.inl ⟨cs,ds,ss,by omega,by omega,by omega,forall_cons_tail _ _ _ hc,forall_cons_tail _ _ _ hd,forall_cons_tail _ _ _ hs,by omega,by omega,by omega,htail⟩
          · exact Or.inr ⟨d,s,hd0,hs0,hhead.1 rfl,cs,ds,ss,by omega,by omega,by omega,forall_cons_tail _ _ _ hc,forall_cons_tail _ _ _ hd,forall_cons_tail _ _ _ hs,by omega,by omega,by omega,htail⟩
  · intro hp
    have mk:∀c d s, (c=0 ∨ c=1)→0≤d→0≤s→(c=1→p≤2*d+s)→(c=0→d=0 ∧ s=0)→
        CanPrint pages (x-d) (y-s) (teams-c)→CanPrint (p::pages) x y teams := by
      intro c d s hc0 hd0 hs0 hone hzero ht
      obtain ⟨cs,ds,ss,hlc,hld,hls,hc,hd,hs,hct,hdt,hst,hi⟩:=ht
      refine ⟨c::cs,d::ds,s::ss,?_,?_,?_,Forall.cons hc0 hc,Forall.cons hd0 hd,Forall.cons hs0 hs,?_,?_,?_,?_⟩
      · rw[Zlength_cons,Zlength_cons,hlc]
      · rw[Zlength_cons,Zlength_cons,hld]
      · rw[Zlength_cons,Zlength_cons,hls]
      · change c+sum cs=teams;omega
      · change d+sum ds≤x;omega
      · change s+sum ss≤y;omega
      · intro i hb
        rw[Zlength_cons] at hb
        by_cases hz:i=0
        · subst i;exact ⟨hone,hzero⟩
        · have hread:∀(a:Int) (tail:List Int),Znth i (a::tail) 0=Znth (i-1) tail 0 := by
            intro a tail
            exact Znth_cons 0 i a tail (by omega)
          simp only[hread]
          exact hi (i-1) (by omega)
    rcases hp with ht|⟨d,s,hd,hs,hcover,ht⟩
    · apply mk 0 0 0 (Or.inl rfl) (le_refl 0) (le_refl 0) (fun h=>False.elim (by omega)) (fun _=>⟨rfl,rfl⟩)
      simpa only[Int.sub_zero] using ht
    · exact mk 1 d s (Or.inr rfl) hd hs (fun _=>hcover) (fun h=>False.elim (by omega)) ht

theorem all_cons (p:Int) (pages:List Int) (x y:Int) : CanPrintAll (p::pages) x y ↔
    ∃d s,0≤d ∧ 0≤s ∧ p≤2*d+s ∧ CanPrintAll pages (x-d) (y-s) := by
  unfold CanPrintAll
  rw[print_cons,Zlength_cons]
  constructor
  · intro h
    rcases h with h|⟨d,s,hd,hs,hp,ht⟩
    · have :=print_bounds pages x y (Zlength pages+1) h;omega
    · exact ⟨d,s,hd,hs,hp,by simpa only[Int.add_sub_cancel] using ht⟩
  · intro ⟨d,s,hd,hs,hp,ht⟩
    exact Or.inr ⟨d,s,hd,hs,hp,by simpa only[Int.add_sub_cancel] using ht⟩

def Need (pages:List Int) : Int := sum (pages.map (fun p=>max 0 p))
def Units (pages:List Int) : Int := sum (pages.map (fun p=>(max 0 p+1)/2))

theorem need_units_bounds (pages:List Int) : 0≤Need pages ∧ 0≤Units pages ∧ Units pages≤Need pages ∧ Need pages≤2*Units pages := by
  induction pages with
  | nil => change 0≤(0:Int) ∧ 0≤(0:Int) ∧ (0:Int)≤0 ∧ (0:Int)≤2*0;omega
  | cons p pages ih =>
    change 0≤max 0 p+Need pages ∧ 0≤(max 0 p+1)/2+Units pages ∧
      (max 0 p+1)/2+Units pages≤max 0 p+Need pages ∧ max 0 p+Need pages≤2*((max 0 p+1)/2+Units pages)
    have :=le_max_left (0:Int) p
    omega

theorem all_numeric (pages:List Int) (x y:Int) (hx:0≤x) (hy:0≤y) :
    CanPrintAll pages x y ↔ Need pages≤2*x+y ∧ Units pages≤x+y := by
  induction pages generalizing x y with
  | nil =>
    unfold CanPrintAll
    rw[print_nil]
    change (0≤x ∧ 0≤y ∧ (0:Int)=0) ↔ ((0:Int)≤2*x+y ∧ (0:Int)≤x+y)
    omega
  | cons p pages ih =>
    rw[all_cons]
    change (∃d s,0≤d ∧ 0≤s ∧ p≤2*d+s ∧ CanPrintAll pages (x-d) (y-s)) ↔
      max 0 p+Need pages≤2*x+y ∧ (max 0 p+1)/2+Units pages≤x+y
    have hb:=need_units_bounds pages
    constructor
    · intro ⟨d,s,hd,hs,hcover,ht⟩
      have htbound:=print_bounds pages (x-d) (y-s) (Zlength pages) ht
      have ht':=(ih (x-d) (y-s) htbound.1 htbound.2.1).mp ht
      have hm:max 0 p≤2*d+s := max_le (by omega) hcover
      omega
    · intro h
      by_cases hp:p≤0
      · refine ⟨0,0,le_refl 0,le_refl 0,by omega,?_⟩
        rw[Int.sub_zero,Int.sub_zero]
        rw[max_eq_left hp] at h
        exact (ih x y hx hy).mpr (by omega)
      · rw[max_eq_right (by omega : 0≤p)] at h
        by_cases hqx:p/2≤x
        · by_cases hry:p-2*(p/2)≤y
          · refine ⟨p/2,p-2*(p/2),by omega,by omega,by omega,?_⟩
            exact (ih (x-p/2) (y-(p-2*(p/2))) (by omega) (by omega)).mpr (by omega)
          · have hr:p-2*(p/2)=1 := by omega
            have hy0:y=0 := by omega
            refine ⟨p/2+1,0,by omega,le_refl 0,by omega,?_⟩
            exact (ih (x-(p/2+1)) (y-0) (by omega) (by omega)).mpr (by omega)
        · refine ⟨x,p-2*x,hx,by omega,by omega,?_⟩
          exact (ih (x-x) (y-(p-2*x)) (by omega) (by omega)).mpr (by omega)

theorem all_resource_step (p:Int) (pages:List Int) (x y d s:Int) (hp:0≤p) (hx:0≤x) (hy:0≤y)
    (hd:0≤d) (hs:0≤s) (hdx:d≤x) (hsy:s≤y) (he:p=2*d+s) (hu:(p+1)/2=d+s) :
    CanPrintAll (p::pages) x y ↔ CanPrintAll pages (x-d) (y-s) := by
  rw[all_numeric (p::pages) x y hx hy,all_numeric pages (x-d) (y-s) (by omega) (by omega)]
  change (max 0 p+Need pages≤2*x+y ∧ (max 0 p+1)/2+Units pages≤x+y) ↔ _
  rw[max_eq_right hp,hu]
  omega

theorem all_scarce (p:Int) (pages:List Int) (x y:Int) (hp:1≤p) (hx:0≤x) (hy:0≤y)
    (hq:x<p/2) (hbudget:p-2*x≤y) : CanPrintAll (p::pages) x y ↔ CanPrintAll pages 0 (y-(p-2*x)) := by
  rw[all_numeric (p::pages) x y hx hy,all_numeric pages 0 (y-(p-2*x)) (le_refl 0) (by omega)]
  change (max 0 p+Need pages≤2*x+y ∧ (max 0 p+1)/2+Units pages≤x+y) ↔ _
  rw[max_eq_right (by omega : 0≤p)]
  have :=need_units_bounds pages
  omega

theorem all_odd (p:Int) (pages:List Int) (x:Int) (hp:1≤p) (hx:0≤x)
    (hodd:p-2*(p/2)=1) (hbudget:p/2+1≤x) : CanPrintAll (p::pages) x 0 ↔ CanPrintAll pages (x-p/2-1) 0 := by
  rw[all_numeric (p::pages) x 0 hx (le_refl 0),all_numeric pages (x-p/2-1) 0 (by omega) (le_refl 0)]
  change (max 0 p+Need pages≤2*x+0 ∧ (max 0 p+1)/2+Units pages≤x+0) ↔ _
  rw[max_eq_right (by omega : 0≤p)]
  have :=need_units_bounds pages
  omega

theorem prefix_initial (pages:List Int) (x y:Int) : PrefixResourceState pages x y 0 x y := by
  intro suffix
  rw[Zsublist_nil pages 0 0 (by omega),List.nil_append]

theorem prefix_step (pages:List Int) (x0 y0 i x y x' y':Int) (hi:0≤i ∧ i<Zlength pages)
    (hs:PrefixResourceState pages x0 y0 i x y)
    (hstep:∀suffix,CanPrintAll (Znth i pages 0::suffix) x y ↔ CanPrintAll suffix x' y') :
    PrefixResourceState pages x0 y0 (i+1) x' y' := by
  intro suffix
  have he:sublist 0 (i+1) pages=sublist 0 i pages++[Znth i pages 0] := Wood.slice_snoc pages 0 i (by omega)
  rw[he,List.append_assoc,List.singleton_append,hs]
  exact hstep suffix

theorem print_swap (p q:Int) (pages:List Int) (x y teams:Int) (hp:CanPrint (p::q::pages) x y teams) :
    CanPrint (q::p::pages) x y teams := by
  rcases (print_cons p (q::pages) x y teams).mp hp with hskip|⟨d,s,hd,hs,hp,hrest⟩
  · rcases (print_cons q pages x y teams).mp hskip with hskip|⟨d,s,hd,hs,hq,hrest⟩
    · exact (print_cons q (p::pages) x y teams).mpr (Or.inl ((print_cons p pages x y teams).mpr (Or.inl hskip)))
    · apply (print_cons q (p::pages) x y teams).mpr
      exact Or.inr ⟨d,s,hd,hs,hq,(print_cons p pages (x-d) (y-s) (teams-1)).mpr (Or.inl hrest)⟩
  · rcases (print_cons q pages (x-d) (y-s) (teams-1)).mp hrest with hskip|⟨e,t,he,ht,hq,hrest⟩
    · exact (print_cons q (p::pages) x y teams).mpr (Or.inl ((print_cons p pages x y teams).mpr (Or.inr ⟨d,s,hd,hs,hp,hskip⟩)))
    · apply (print_cons q (p::pages) x y teams).mpr
      refine Or.inr ⟨e,t,he,ht,hq,?_⟩
      apply (print_cons p pages (x-e) (y-t) (teams-1)).mpr
      refine Or.inr ⟨d,s,hd,hs,hp,?_⟩
      rw[show x-e-d=x-d-e by omega,show y-t-s=y-s-t by omega]
      exact hrest

theorem print_permutation (pages sorted:List Int) (hperm:pages.Perm sorted) (x y teams:Int) :
    CanPrint pages x y teams→CanPrint sorted x y teams := by
  induction hperm generalizing x y teams with
  | nil => exact id
  | @cons p pages sorted hp ih =>
    intro h
    rcases (print_cons p pages x y teams).mp h with hskip|⟨d,s,hd,hs,hp,hrest⟩
    · exact (print_cons p sorted x y teams).mpr (Or.inl (ih x y teams hskip))
    · exact (print_cons p sorted x y teams).mpr (Or.inr ⟨d,s,hd,hs,hp,ih (x-d) (y-s) (teams-1) hrest⟩)
  | swap p q pages => exact print_swap q p pages x y teams
  | trans hp hq ihp ihq => exact fun h=>ihq x y teams (ihp x y teams h)

theorem all_weaken (small big:List Int) (x y:Int) (hlen:Zlength small=Zlength big)
    (hle:∀i,0≤i ∧ i<Zlength small→Znth i small 0≤Znth i big 0) (hp:CanPrintAll big x y) : CanPrintAll small x y := by
  obtain ⟨cs,ds,ss,hlc,hld,hls,hc,hd,hs,hct,hdt,hst,hi⟩:=hp
  refine ⟨cs,ds,ss,by omega,by omega,by omega,hc,hd,hs,by omega,hdt,hst,?_⟩
  intro i hb
  have hh:=hi i (by omega)
  exact ⟨fun h=>(hle i hb).trans (hh.1 h),hh.2⟩

theorem sorted_prefix_easiest (pages:List Int) (x y teams:Int) (hm:mono_nondec pages) (ht:0≤teams)
    (hp:CanPrint pages x y teams) : CanPrintAll (sublist 0 teams pages) x y := by
  induction pages generalizing x y teams with
  | nil =>
    have hb:=print_bounds [] x y teams hp
    have he:teams=0 := by change 0≤x ∧ 0≤y ∧ 0≤teams ∧ teams≤0 at hb;omega
    rw[he,Zsublist_nil [] 0 0 (by omega)]
    exact (print_nil x y 0).mpr ⟨hb.1,hb.2.1,rfl⟩
  | cons p pages ih =>
    by_cases hz:teams=0
    · rw[hz,Zsublist_nil (p::pages) 0 0 (by omega)]
      have hb:=print_bounds (p::pages) x y teams hp
      exact (print_nil x y 0).mpr ⟨hb.1,hb.2.1,rfl⟩
    have hm':mono_nondec pages := by
      intro i j hi hij hj
      have hh:=hm (i+1) (j+1) (by omega) (by omega) (by rw[Zlength_cons];omega)
      rw[Znth_cons 0 (i+1) p pages (by omega),Znth_cons 0 (j+1) p pages (by omega),Int.add_sub_cancel,Int.add_sub_cancel] at hh
      exact hh
    rcases (print_cons p pages x y teams).mp hp with hskip|⟨d,s,hd,hs,hcover,hrest⟩
    · have hb:=print_bounds pages x y teams hskip
      have hh:=ih x y teams hm' ht hskip
      apply all_weaken (sublist 0 teams (p::pages)) (sublist 0 teams pages) x y _ _ hh
      · rw[Wood.slice_length (p::pages) teams (by rw[Zlength_cons];omega),Wood.slice_length pages teams (by omega)]
      · intro i hi
        rw[Wood.slice_length (p::pages) teams (by rw[Zlength_cons];omega)] at hi
        rw[Wood.slice_read (p::pages) 0 teams i (by omega),Wood.slice_read pages 0 teams i (by omega)]
        have hmono:=hm i (i+1) (by omega) (by omega) (by rw[Zlength_cons];omega)
        rw[Znth_cons 0 (i+1) p pages (by omega),Int.add_sub_cancel] at hmono
        exact hmono
    · have hh:=ih (x-d) (y-s) (teams-1) hm' (by omega) hrest
      have he:sublist 0 teams (p::pages)=p::sublist 0 (teams-1) pages := by
        exact ListLib.sublist_cons1 teams p pages (by omega)
      rw[he,all_cons]
      exact ⟨d,s,hd,hs,hcover,hh⟩

theorem print_extend (left right:List Int) (x y teams:Int) (hp:CanPrint left x y teams) : CanPrint (left++right) x y teams := by
  have hh:CanPrint (right++left) x y teams := by
    induction right with
    | nil => exact hp
    | cons p right ih => exact (print_cons p (right++left) x y teams).mpr (Or.inl ih)
  exact print_permutation (right++left) (left++right) (List.perm_append_comm) x y teams hh

theorem prefix_feasible (pages:List Int) (x0 y0 i x y:Int) (hx:0≤x) (hy:0≤y)
    (hs:PrefixResourceState pages x0 y0 i x y) : CanPrintAll (sublist 0 i pages) x0 y0 := by
  have hh:=hs []
  rw[List.append_nil] at hh
  exact hh.mpr ((print_nil x y 0).mpr ⟨hx,hy,rfl⟩)

theorem all_head (p:Int) (pages:List Int) (x y:Int) (hp:CanPrintAll (p::pages) x y) : CanPrintAll [p] x y := by
  obtain ⟨d,s,hd,hs,hcover,ht⟩:=(all_cons p pages x y).mp hp
  have hb:=print_bounds pages (x-d) (y-s) (Zlength pages) ht
  exact (all_cons p [] x y).mpr ⟨d,s,hd,hs,hcover,(print_nil (x-d) (y-s) 0).mpr ⟨hb.1,hb.2.1,rfl⟩⟩

theorem single_infeasible (p x y:Int) (hbig:2*x+y<p) : ¬CanPrintAll [p] x y := by
  intro hp
  obtain ⟨d,s,hd,hs,hcover,ht⟩:=(all_cons p [] x y).mp hp
  have hb:=print_bounds [] (x-d) (y-s) 0 ht
  omega

theorem prefix_embed (pages:List Int) (x y i:Int) (hi:0≤i ∧ i≤Zlength pages)
    (hp:CanPrintAll (sublist 0 i pages) x y) : CanPrint pages x y i := by
  unfold CanPrintAll at hp
  rw[Wood.slice_length pages i hi] at hp
  have hh:=print_extend (sublist 0 i pages) (sublist i (Zlength pages) pages) x y i hp
  rw[←sublist_split 0 (Zlength pages) i pages (by omega) (by omega),sublist_self pages (Zlength pages) rfl] at hh
  exact hh

theorem spec_stop (original pages:List Int) (x0 y0 i x y:Int) (hi:0≤i ∧ i<Zlength pages)
    (hx:0≤x) (hy:0≤y) (hp:original.Perm pages) (hm:mono_nondec pages)
    (hs:PrefixResourceState pages x0 y0 i x y) (hstop:¬CanPrintAll [Znth i pages 0] x y) : Spec original x0 y0 i := by
  refine ⟨print_permutation pages original hp.symm x0 y0 i (prefix_embed pages x0 y0 i (by omega) (prefix_feasible pages x0 y0 i x y hx hy hs)),?_⟩
  intro k hk
  have hlen:Zlength original=Zlength pages := Int.ofNat_inj.mpr hp.length_eq
  have hb:=print_bounds original x0 y0 k hk
  by_contra hlarge
  have hsorted:=print_permutation original pages hp x0 y0 k hk
  have hprefix:=sorted_prefix_easiest pages x0 y0 k hm hb.2.2.1 hsorted
  have he:sublist 0 k pages=sublist 0 i pages++sublist i k pages := sublist_split 0 k i pages (by omega) (by omega)
  rw[he] at hprefix
  have htail:CanPrintAll (sublist i k pages) x y := (hs _).mp hprefix
  have hshape:sublist i k pages=Znth i pages 0::sublist (i+1) k pages := by
    rw[sublist_split i k (i+1) pages (by omega) (by omega),sublist_single 0 i pages hi,List.singleton_append]
  rw[hshape] at htail
  exact hstop (all_head _ _ x y htail)

theorem spec_complete (original pages:List Int) (x0 y0 x y:Int) (hx:0≤x) (hy:0≤y)
    (hp:original.Perm pages) (hs:PrefixResourceState pages x0 y0 (Zlength pages) x y) : Spec original x0 y0 (Zlength pages) := by
  have hlen:Zlength original=Zlength pages := Int.ofNat_inj.mpr hp.length_eq
  have hh:=prefix_feasible pages x0 y0 (Zlength pages) x y hx hy hs
  rw[sublist_self pages (Zlength pages) rfl] at hh
  exact ⟨print_permutation pages original hp.symm x0 y0 (Zlength pages) hh,fun k hk=>by have hb:=print_bounds original x0 y0 k hk;omega⟩

theorem permutation_bounds (original sorted:List Int) (n lo hi:Int) (hlen:Zlength original=n)
    (hb:∀i,0≤i ∧ i<n→lo≤Znth i original 0 ∧ Znth i original 0≤hi) (hp:original.Perm sorted) :
    Zlength sorted=n ∧ ∀i,0≤i ∧ i<n→lo≤Znth i sorted 0 ∧ Znth i sorted 0≤hi := by
  have hls:Zlength sorted=n := by change (sorted.length:Int)=n;rw[←hp.length_eq];exact hlen
  refine ⟨hls,?_⟩
  have hf:Forall (fun x=>lo≤x ∧ x≤hi) original := (Forall_Znth (fun x=>lo≤x ∧ x≤hi) 0 original).mpr (by intro i hi;exact hb i (by omega))
  have hs:Forall (fun x=>lo≤x ∧ x≤hi) sorted := Forall.iff_forall_mem.mpr (fun x hx=>hf.mem (hp.mem_iff.mpr hx))
  intro i hb
  exact (Forall_Znth (fun x=>lo≤x ∧ x≤hi) 0 sorted).mp hs i (by omega)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib
