import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section
noncomputable local instance bijectionDecidable (P:Prop) : Decidable P := Classical.propDecidable P

theorem nodup_map_on {A B:Type} (f:A → B) (xs:List A) (hn:xs.Nodup)
    (hi:∀a,a∈xs → ∀b,b∈xs → f a=f b → a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨hna,hnt⟩:=List.nodup_cons.mp hn
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩:=List.mem_map.mp hm
      have heq:=hi b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) he
      exact hna (heq ▸ hb)
    · exact ih hnt (fun a ha b hb he => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) he)

theorem count_fold {A:Type} (xs:List A) : xs.foldr (fun _ acc => (1:Int)+acc) 0=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.foldr_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]; omega

theorem finite_card_bijection {A B:Type} (P:A → Prop) (Q:B → Prop) [Finite P] [Finite Q]
    (f:A → B) (g:B → A) (hf:∀x,P x → Q (f x)) (hg:∀y,Q y → P (g y))
    (hgf:∀x,P x → g (f x)=x) (hfg:∀y,Q y → f (g y)=y) :
    SumLib.sum P (fun _ => 1)=SumLib.sum Q (fun _ => 1) := by
  have hn:(SumLib.enum (P:=P)).Nodup:=enum_nodup
  have hmap:(SumLib.enum (P:=P)).map f |>.Nodup :=
    nodup_map_on f _ hn (by
      intro a ha b hb he
      have hpa: P a := (enum_ok a).mpr ha
      have hpb: P b := (enum_ok b).mpr hb
      rw [←hgf a hpa,←hgf b hpb,he])
  have hp:((SumLib.enum (P:=P)).map f).Perm (SumLib.enum (P:=Q)) := by
    apply (List.perm_ext_iff_of_nodup hmap (enum_nodup (P:=Q))).mpr
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact (enum_ok _).mp (hf x ((enum_ok x).mpr hx))
    · intro hy
      have hqy:Q y:=(enum_ok y).mpr hy
      exact List.mem_map.mpr ⟨g y,(enum_ok _).mp (hg y hqy),hfg y hqy⟩
  unfold SumLib.sum
  rw [count_fold,count_fold]
  have he:=hp.length_eq
  rw [List.length_map] at he
  rw [he]

theorem range_filter_indicator (lo hi:Int) (P:Int → Prop) (d:∀x,Decidable (P x)) :
    SumLib.sum (fun x:Int => (lo≤x ∧ x<hi) ∧ P x) (fun _ => 1)=
      SumLib.sum (fun x:Int => lo≤x ∧ x<hi) (fun x => @ite Int (P x) (d x) 1 0) := by
  simp only [SumLib.sum,SumLib.enum,finite_Z_range',finite_Z_range]
  generalize Zrange lo hi=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h:P x <;>
      simp only [List.filter_cons,h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]
end
end CF09P063
