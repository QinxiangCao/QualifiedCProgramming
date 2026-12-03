import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_gcd
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_dp_state
namespace CF09P082
open AUXLib
noncomputable section

theorem slice_length (xs:List Int) {lo hi:Int} (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength xs) :
    Zlength (sublist lo hi xs)=hi-lo := ListLib.Zlength_sublist lo hi xs hl hh


theorem nth_member (xs:List Int) (q:Int) (hq:0≤q ∧ q<Zlength xs) : Znth q xs 0∈xs := by
  have hi:q.toNat<xs.length:=by
    simp only [Zlength,Int.ofNat_eq_coe] at hq
    omega
  simp only [Znth,List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi

theorem member_index {xs:List Int} {x:Int} (hx:x∈xs) : ∃i:Int,(0≤i ∧ i<Zlength xs) ∧ Znth i xs 0=x := by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,⟨by omega,?_⟩,?_⟩
  · simp only [Zlength,Int.ofNat_eq_coe]
    omega
  · simpa only [Znth,Int.toNat_natCast,List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using he

theorem slice_forall {P:Int→Prop} {xs:List Int} (h:Forall P xs) (lo hi:Int) : Forall P (sublist lo hi xs) := by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  exact Forall.iff_forall_mem.mp h x (List.mem_of_mem_take (List.mem_of_mem_drop hx))

theorem slice_member {xs:List Int} {lo hi q:Int} (hlo:0≤lo) (hq:lo≤q ∧ q<hi) (hhi:hi≤Zlength xs) :
    Znth q xs 0∈sublist lo hi xs := by
  have hl:=slice_length xs ⟨hlo,by omega⟩ hhi
  have hm:=nth_member (sublist lo hi xs) (q-lo) ⟨by omega,by omega⟩
  rw [Znth_sublist 0 lo (q-lo) hi xs (by omega) (by omega),sub_add_cancel] at hm
  exact hm

theorem adjusted_member {kept delta result:List Int} {p x:Int} (h:Adjusted kept delta result)
    (hd:Forall (fun y => p∣y) result) (hx:x∈kept) : ∃d:Int,(-1≤d ∧ d≤1) ∧ p∣x+d := by
  rcases h with ⟨hlen,hdelta,rfl⟩
  induction kept generalizing delta with
  | nil => simp only [List.not_mem_nil] at hx
  | cons y ys ih =>
    cases delta with
    | nil => simp only [Zlength_nil,Zlength_cons] at hlen; have hh:=Zlength_nonneg ys; omega
    | cons d ds =>
      cases hdelta with
      | cons hd0 hds =>
        cases hd with
        | cons hy hys =>
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨d,by rcases hd0 with rfl | rfl | rfl <;> omega,hy⟩
          · exact ih hx (by simp only [Zlength_cons] at hlen; omega) hds hys

theorem kept_positive {a:List Int} {l r:Int} (ha:Forall (fun x => 2≤x) a) :
    Forall (fun x => 2≤x) (sublist 0 l a++sublist r (Zlength a) a) := by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact Forall.iff_forall_mem.mp (slice_forall ha 0 l) x hx
  · exact Forall.iff_forall_mem.mp (slice_forall ha r (Zlength a)) x hx

theorem kept_length {a:List Int} {l r:Int} (hl:0≤l ∧ l≤r) (hr:r≤Zlength a) :
    Zlength (sublist 0 l a++sublist r (Zlength a) a)=Zlength a-(r-l) := by
  rw [Zlength_app,slice_length a (lo:=0) (hi:=l) ⟨by omega,hl.1⟩ (by omega),
    slice_length a (lo:=r) (hi:=Zlength a) ⟨by omega,hr⟩ (le_refl _)]
  omega

theorem feasible_gcd {a:List Int} {del change p c:Int} (ha:Forall (fun x => 2≤x) a)
    (hp:2≤p) (h:PFeasiblePlan a del change p c) : GCDChange a del change c := by
  obtain ⟨l,r,hproper,hl,hlr,hr,hi,delta,result,hadj,hdiv,hc⟩:=h
  have hlen:=kept_length ⟨hl,hlr⟩ hr
  have hreslen:=adjusted_length hadj
  have hne:result≠[]:=by intro he; rw [he,Zlength_nil] at hreslen; omega
  have hpos:=fold_gcd_positive hne (adjusted_positive hadj (kept_positive ha))
  have hbound:=Int.le_of_dvd hpos (divides_fold_gcd hdiv)
  exact ⟨l,r,_,delta,result,⟨⟨hl,hlr⟩,hr,hproper,rfl⟩,hadj,
    ⟨FoldGcd result,by omega,⟨hpos,hne,rfl⟩⟩,hc⟩

theorem gcd_candidate {a ps:List Int} {del change c:Int} (ha:Forall (fun x => 2≤x) a)
    (hcover:CandidateCoverage (Znth 0 a 0) (Znth (Zlength a-1) a 0) 2 ps)
    (h:GCDChange a del change c) : ∃p:Int,p∈ps ∧ PFeasiblePlan a del change p c := by
  obtain ⟨l,r,kept,delta,result,⟨⟨hl,hlr⟩,hr,hproper,rfl⟩,hadj,hg,hc⟩:=h
  obtain ⟨p,hp,hdiv⟩:=(positive_gcd_prime hg.choose_spec.2.2.1 (adjusted_positive hadj (kept_positive ha))).mp hg
  have hend:Znth 0 a 0∈sublist 0 l a++sublist r (Zlength a) a ∨
      Znth (Zlength a-1) a 0∈sublist 0 l a++sublist r (Zlength a) a := by
    by_cases hh:0<l
    · exact Or.inl (List.mem_append.mpr (Or.inl (slice_member (le_refl _) ⟨le_refl _,hh⟩ (by omega))))
    · have hrr:r<Zlength a:=by omega
      exact Or.inr (List.mem_append.mpr (Or.inr (slice_member (by omega) ⟨by omega,by omega⟩ (le_refl _))))
  have hpin:p∈ps:=by
    rcases hend with he | he
    · obtain ⟨d,hd,hpd⟩:=adjusted_member hadj hdiv he
      exact hcover.2 p d hp hd.1 (by omega) (Or.inl hpd)
    · obtain ⟨d,hd,hpd⟩:=adjusted_member hadj hdiv he
      exact hcover.2 p d hp hd.1 (by omega) (Or.inr hpd)
  exact ⟨p,hpin,l,r,hproper,hl,hlr,hr,le_refl _,delta,result,hadj,hdiv,hc⟩
end
end CF09P082
