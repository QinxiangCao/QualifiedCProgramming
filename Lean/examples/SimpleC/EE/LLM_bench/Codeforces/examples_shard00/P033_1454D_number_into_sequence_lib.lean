import SimpleC.SL.LeanPrinterPrelude
import AUXLib.Prime
import AUXLib.MonotonicList
import SumLib.ZRange
import Mathlib.RingTheory.Coprime.Lemmas
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib
open AUXLib

def ValidFactorSequence (n:Int) (a:List Int):Prop:=
  0 < Zlength a ∧ Forall (fun x=>1 < x) a ∧ a.prod=n ∧
  ∀i,0 ≤ i ∧ i < Zlength a-1 → Znth i a 0 ∣ Znth (i+1) a 0

def Pre (n:Int):Prop:=2 ≤ n ∧ n ≤ 10000000000

def Spec (n:Int) (out:List Int):Prop:=ValidFactorSequence n out ∧ ∀a,ValidFactorSequence n a → Zlength a ≤ Zlength out

def FactorSearchState (n value p best_prime best_exp:Int):Prop:=
  (2 ≤ n ∧ n ≤ 10000000000) ∧ (1 ≤ value ∧ value ≤ n) ∧ (2 ≤ p ∧ p ≤ 100001) ∧
  p*p ≤ 1000000000000000000 ∧ (1 ≤ best_exp ∧ best_exp ≤ 64) ∧ (2 ≤ best_prime ∧ best_prime ≤ n) ∧
  value ∣ n ∧ Z.pow best_prime best_exp ∣ n ∧
  ∀q k,2 ≤ q ∧ q < p → 1 ≤ k → Z.pow q k ∣ n → k ≤ best_exp

def FactorExtractState (n value p e best_prime best_exp:Int):Prop:=
  (2 ≤ n ∧ n ≤ 10000000000) ∧ (1 ≤ value ∧ value ≤ n) ∧ (2 ≤ p ∧ p ≤ 100001) ∧
  (0 ≤ e ∧ e ≤ 64) ∧ (1 ≤ best_exp ∧ best_exp ≤ 64) ∧ (2 ≤ best_prime ∧ best_prime ≤ n) ∧
  value*Z.pow p e ∣ n ∧ Z.pow best_prime best_exp ∣ n

def BestPowerChoice (n best_prime best_exp:Int):Prop:=
  (2 ≤ n ∧ n ≤ 10000000000) ∧ (1 ≤ best_exp ∧ best_exp ≤ 64) ∧ (2 ≤ best_prime ∧ best_prime ≤ n) ∧
  ∃result,Zlength result=best_exp ∧ (∀i,0 ≤ i ∧ i < best_exp-1 → Znth i result 0=best_prime) ∧
  ValidFactorSequence n result ∧ Spec n result

def OutputPrefixState (n best_prime best_exp i rest:Int) (written:List Int):Prop:=
  BestPowerChoice n best_prime best_exp ∧ (0 ≤ i ∧ i < best_exp) ∧ (1 ≤ rest ∧ rest ≤ n) ∧
  Zlength written=i ∧ (∀j,0 ≤ j ∧ j < i → Znth j written 0=best_prime) ∧ rest*Z.pow best_prime i=n

def FinalOutputSequence (n best_prime best_exp rest:Int) (result:List Int):Prop:=
  BestPowerChoice n best_prime best_exp ∧ (1 ≤ rest ∧ rest ≤ n) ∧ Zlength result=best_exp ∧
  (∀j,0 ≤ j ∧ j < best_exp-1 → Znth j result 0=best_prime) ∧ Znth (best_exp-1) result 0=rest ∧
  rest*Z.pow best_prime (best_exp-1)=n ∧ Spec n result

def FactorProfileProduct (ps es:List Int):Int:=((SumLib.Zrange 0 (Zlength ps)).map (fun i=>Z.pow (Znth i ps 1) (Znth i es 0))).prod

def FactorProfileShape (p:Int) (ps es:List Int):Prop:=
  Zlength ps=Zlength es ∧ ps.Nodup ∧ Forall AUXLib.Prime.prime ps ∧
  (∀i,0 ≤ i ∧ i < Zlength ps → 2 ≤ Znth i ps 1 ∧ Znth i ps 1 < p) ∧
  (∀i,0 ≤ i ∧ i < Zlength es → 1 ≤ Znth i es 0 ∧ Znth i es 0 ≤ 64)

def FactorSearchProfile (n value p best_prime best_exp:Int) (ps es:List Int):Prop:=
  FactorSearchState n value p best_prime best_exp ∧ FactorProfileShape p ps es ∧
  n=value*FactorProfileProduct ps es ∧
  (∀q,2 ≤ q ∧ q < p → ¬q ∣ value) ∧
  (∀i,0 ≤ i ∧ i < Zlength es → Znth i es 0 ≤ best_exp) ∧
  (best_exp=1 ∨ ∃i,0 ≤ i ∧ i < Zlength es ∧ Znth i ps 1=best_prime ∧ Znth i es 0=best_exp) ∧
  (∀q k,p ≤ q → 1 ≤ k → Z.pow q k ∣ n → k ≤ best_exp ∨ Z.pow q k ∣ value) ∧
  (value%p≠0 → ∀k,1 ≤ k → Z.pow p k ∣ n → k ≤ best_exp) ∧
  (value%p≠0 → p+1 ≤ 100001) ∧ (p*p > value → BestPowerChoice n best_prime best_exp)

def FactorExtractOrigin (n value p e best_prime best_exp:Int) (ps es:List Int):Prop:=
  AUXLib.Prime.prime p ∧ FactorSearchProfile n (value*Z.pow p e) p best_prime best_exp ps es

def FactorExtractGuard (value p e:Int):Prop:=p*p ≤ value*Z.pow p e

def FactorExtractProfile (n value p e best_prime best_exp:Int) (ps es:List Int):Prop:=
  FactorExtractState n value p e best_prime best_exp ∧ FactorExtractOrigin n value p e best_prime best_exp ps es ∧
  FactorProfileShape p ps es ∧ n=value*Z.pow p e*FactorProfileProduct ps es ∧
  (∀i,0 ≤ i ∧ i < Zlength es → Znth i es 0 ≤ best_exp) ∧
  (best_exp=1 ∨ ∃i,0 ≤ i ∧ i < Zlength es ∧ Znth i ps 1=best_prime ∧ Znth i es 0=best_exp) ∧
  (value%p≠0 → p ≤ n) ∧ (value%p≠0 → p+1 ≤ 100001) ∧
  (value%p≠0 → e > best_exp → FactorSearchProfile n value (p+1) p e (ps++[p]) (es++[e])) ∧
  (value%p≠0 → e ≤ best_exp → FactorSearchProfile n value (p+1) best_prime best_exp (ps++[p]) (es++[e]))

theorem pow_nat (x k:Int) (hk:0 ≤ k):Z.pow x k=x^k.toNat := by
  cases k with
  | ofNat k=>rfl
  | negSucc k=>omega

theorem pow_step (x k:Int) (hk:0 ≤ k):Z.pow x (k+1)=Z.pow x k*x := by
  rw[pow_nat x (k+1) (by omega),pow_nat x k hk,show (k+1).toNat=k.toNat+1 by omega,pow_succ]

theorem pow_positive (x k:Int) (hx:0 < x) (hk:0 ≤ k):0 < Z.pow x k := by
  rw[pow_nat x k hk];exact pow_pos hx _

theorem read_cons (x:Int) (xs:List Int) (i:Int) (hi:0 ≤ i):Znth (i+1) (x::xs) 0=Znth i xs 0 := by
  rw[Znth_cons 0 (i+1) x xs (by omega),Int.add_sub_cancel]

theorem chain_tail (x:Int) (xs:List Int)
    (h:∀i,0 ≤ i ∧ i < Zlength (x::xs)-1 → Znth i (x::xs) 0 ∣ Znth (i+1) (x::xs) 0):
    ∀i,0 ≤ i ∧ i < Zlength xs-1 → Znth i xs 0 ∣ Znth (i+1) xs 0 := by
  intro i hi
  have hh:=h (i+1) (by rw[Zlength_cons];omega)
  rw[read_cons x xs i hi.1,read_cons x xs (i+1) (by omega)] at hh
  exact hh

theorem chain_head_all (x:Int) (xs:List Int)
    (h:∀i,0 ≤ i ∧ i < Zlength (x::xs)-1 → Znth i (x::xs) 0 ∣ Znth (i+1) (x::xs) 0):
    ∀y∈x::xs,x ∣ y := by
  induction xs generalizing x with
  | nil=>intro y hy;have he:y=x:=List.mem_singleton.mp hy;subst y;exact dvd_refl _
  | cons y ys ih=>
    have ht:=chain_tail x (y::ys) h
    have hxy:=h 0 (by rw[Zlength_cons,Zlength_cons];have hn:=Zlength_nonneg ys;omega)
    change x ∣ y at hxy
    intro z hz
    rcases List.mem_cons.mp hz with he|hz
    · subst z;exact dvd_refl _
    · exact dvd_trans hxy (ih y ht z hz)

theorem power_length_dvd (x:Int) (xs:List Int) (h:∀y∈xs,x ∣ y):x^xs.length ∣ xs.prod := by
  induction xs with
  | nil=>simp only[List.length_nil,pow_zero,List.prod_nil];exact dvd_refl _
  | cons y ys ih=>
    rw[List.length_cons,pow_succ,List.prod_cons]
    simpa only[mul_comm] using mul_dvd_mul (ih (fun z hz=>h z (List.mem_cons_of_mem y hz))) (h y List.mem_cons_self)

theorem sequence_length_bound (n bound:Int)
    (hg:∀q k,2 ≤ q → 1 ≤ k → Z.pow q k ∣ n → k ≤ bound)
    (xs:List Int) (hv:ValidFactorSequence n xs):Zlength xs ≤ bound := by
  cases xs with
  | nil=>have h:=hv.1;change (0:Int) < 0 at h;omega
  | cons x xs=>
    have hx:=hv.2.1.mem List.mem_cons_self
    apply hg x (Zlength (x::xs)) (by omega) (by have h:=hv.1;omega)
    rw[pow_nat x (Zlength (x::xs)) (by have h:=hv.1;omega),←hv.2.2.1]
    change x^(x::xs).length ∣ (x::xs).prod
    exact power_length_dvd x (x::xs) (chain_head_all x xs hv.2.2.2)

theorem replicate_last_valid (p c:Int) (k:Nat) (hp:2 ≤ p) (hc:1 ≤ c):
    ValidFactorSequence (p^(k+1)*c) (List.replicate k p++[p*c]) := by
  have hlen:Zlength (List.replicate k p++[p*c])=(k:Int)+1:=by
    change (((List.replicate k p++[p*c]).length:Int))=(k:Int)+1
    simp only[List.length_append,List.length_replicate,List.length_singleton,Nat.cast_add,Nat.cast_one]
  refine ⟨by omega,?_,?_,?_⟩
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · have he:=List.eq_of_mem_replicate hx;subst x;omega
    · have he:=List.mem_singleton.mp hx;subst x;nlinarith
  · rw[List.prod_append,List.prod_replicate,List.prod_singleton,pow_succ];ring
  · intro i hi
    have hi0:0 ≤ i:=hi.1
    have hi':i < (k:Int):=by omega
    have hleft:Znth i (List.replicate k p++[p*c]) 0=p:=by
      have he:Znth i (List.replicate k p++[p*c]) 0=Znth i (List.replicate k p) 0:=ListLib.app_Znth1 0 _ _ i (by change 0 ≤ i ∧ i < ((List.replicate k p).length:Int);rw[List.length_replicate];omega)
      rw[he];exact Znth_repeat_lt 0 k i p (by change 0 ≤ i ∧ i < (k:Int);omega)
    rw[hleft]
    by_cases hb:i+1 < (k:Int)
    · have he:Znth (i+1) (List.replicate k p++[p*c]) 0=Znth (i+1) (List.replicate k p) 0:=ListLib.app_Znth1 0 _ _ (i+1) (by change 0 ≤ i+1 ∧ i+1 < ((List.replicate k p).length:Int);rw[List.length_replicate];omega)
      rw[he]
      have hv:Znth (i+1) (List.replicate k p) 0=p:=by exact Znth_repeat_lt 0 k (i+1) p (by change 0 ≤ i+1 ∧ i+1 < (k:Int);omega)
      rw[hv]
    · have he:i+1=(k:Int):=by omega
      rw[he,app_Znth2 0 (List.replicate k p) [p*c] k (by change (k:Int) ≥ ((List.replicate k p).length:Int);rw[List.length_replicate])]
      have hl:Zlength (List.replicate k p)=(k:Int):=by change ((List.replicate k p).length:Int)=(k:Int);rw[List.length_replicate]
      rw[hl,Int.sub_self]
      change p ∣ p*c
      exact dvd_mul_right p c


theorem best_of_global (n p e:Int) (hn:2 ≤ n ∧ n ≤ 10000000000) (he:1 ≤ e ∧ e ≤ 64)
    (hp:2 ≤ p ∧ p ≤ n) (hd:Z.pow p e ∣ n)
    (hg:∀q k,2 ≤ q → 1 ≤ k → Z.pow q k ∣ n → k ≤ e):BestPowerChoice n p e := by
  rcases hd with ⟨c,hc⟩
  have hpow:=pow_positive p e (by omega) (by omega)
  have hcpos:1 ≤ c:=by nlinarith
  let k:Nat:=(e-1).toNat
  have hk:(k:Int)=e-1:=by dsimp only[k];exact Int.toNat_of_nonneg (by omega)
  have hkn:k+1=e.toNat:=by omega
  have hv:=replicate_last_valid p c k hp.1 hcpos
  rw[hkn,←pow_nat p e (by omega),←hc] at hv
  have hl:Zlength (List.replicate k p++[p*c])=e:=by
    change (((List.replicate k p++[p*c]).length:Int))=e
    simp only[List.length_append,List.length_replicate,List.length_singleton,Nat.cast_add,Nat.cast_one]
    omega
  refine ⟨hn,he,hp,List.replicate k p++[p*c],hl,?_,hv,hv,?_⟩
  · intro i hi
    have hr:Znth i (List.replicate k p++[p*c]) 0=Znth i (List.replicate k p) 0:=ListLib.app_Znth1 0 _ _ i (by change 0 ≤ i ∧ i < ((List.replicate k p).length:Int);rw[List.length_replicate];omega)
    rw[hr]
    exact Znth_repeat_lt 0 k i p (by change 0 ≤ i ∧ i < (k:Int);omega)
  · intro a ha
    rw[hl]
    exact sequence_length_bound n e hg a ha

theorem square_le_power (p e:Int) (hp:2 ≤ p) (he:2 ≤ e):p*p ≤ Z.pow p e := by
  rw[pow_nat p e (by omega)]
  calc
    p*p=p^2:=by ring
    _ ≤ p^e.toNat:=pow_le_pow_right₀ (by omega) (by omega)

theorem power_exponent_bound (p e n:Int) (hp:2 ≤ p) (he:0 ≤ e) (hn:1 ≤ n ∧ n ≤ 10000000000)
    (hd:Z.pow p e ∣ n):e ≤ 64 := by
  have hl:=Int.le_of_dvd hn.1 hd
  by_contra hc
  have hb:(2:Int)^64 ≤ Z.pow p e:=by
    rw[pow_nat p e he]
    calc
      (2:Int)^64 ≤ p^64:=pow_le_pow_left₀ (by omega) hp _
      _ ≤ p^e.toNat:=pow_le_pow_right₀ (by omega) (by omega)
  norm_num at hb
  omega


theorem rem_eq_mod (x p:Int) (hx:0 ≤ x):Z.rem x p=x%p:=Int.tmod_eq_emod_of_nonneg hx

theorem quotient_eq_div (x p:Int) (hx:0 ≤ x):Z.quot x p=x/p:=Int.tdiv_eq_ediv_of_nonneg hx

theorem extract_step (n value p e bp be:Int) (h:FactorExtractState n value p e bp be)
    (hd:Z.rem value p=0):FactorExtractState n (Z.quot value p) p (e+1) bp be := by
  obtain ⟨hn,hv,hp,he,hbe,hbp,hprod,hpow⟩:=h
  have hpdiv:p ∣ value:=by rw[rem_eq_mod value p (by omega)] at hd;exact Int.dvd_of_emod_eq_zero hd
  have hqpos:0 < value/p:=Int.ediv_pos_of_pos_of_dvd (by omega) (by omega) hpdiv
  have hqle:value/p ≤ value:=Int.ediv_le_self p (by omega)
  have hmul:value/p*p=value:=Int.ediv_mul_cancel hpdiv
  have heq:value/p*Z.pow p (e+1)=value*Z.pow p e:=by
    rw[pow_step p e he.1]
    calc
      _=(value/p*p)*Z.pow p e:=by ring
      _=value*Z.pow p e:=by rw[hmul]
  have hpn:Z.pow p (e+1) ∣ n:=dvd_trans (dvd_mul_left _ _) (by rw[heq];exact hprod)
  have hemax:=power_exponent_bound p (e+1) n hp.1 (by omega) (by omega) hpn
  rw[quotient_eq_div value p (by omega)]
  exact ⟨hn,by omega,hp,by omega,hbe,hbp,by rw[heq];exact hprod,hpow⟩

theorem extract_scale (value p e:Int) (hv:1 ≤ value) (hp:2 ≤ p) (he:0 ≤ e) (hd:Z.rem value p=0):
    Z.quot value p*Z.pow p (e+1)=value*Z.pow p e := by
  have hpdiv:p ∣ value:=by rw[rem_eq_mod value p (by omega)] at hd;exact Int.dvd_of_emod_eq_zero hd
  rw[quotient_eq_div value p (by omega),pow_step p e he]
  have hh:=Int.ediv_mul_cancel hpdiv
  calc
    _=(value/p*p)*Z.pow p e:=by ring
    _=value*Z.pow p e:=by rw[hh]

theorem extract_origin_step (n value p e bp be:Int) (ps es:List Int)
    (hv:1 ≤ value) (hp:2 ≤ p) (he:0 ≤ e) (hd:Z.rem value p=0)
    (ho:FactorExtractOrigin n value p e bp be ps es):
    FactorExtractOrigin n (Z.quot value p) p (e+1) bp be ps es := by
  change AUXLib.Prime.prime p ∧ FactorSearchProfile n (Z.quot value p*Z.pow p (e+1)) p bp be ps es
  rw[extract_scale value p e hv hp he hd]
  exact ho

theorem extract_guard_step (value p e:Int) (hv:1 ≤ value) (hp:2 ≤ p) (he:0 ≤ e) (hd:Z.rem value p=0)
    (hg:FactorExtractGuard value p e):FactorExtractGuard (Z.quot value p) p (e+1) := by
  unfold FactorExtractGuard at *
  rw[extract_scale value p e hv hp he hd]
  exact hg

theorem divisor_prime (n value p bp be:Int) (ps es:List Int)
    (hs:FactorSearchProfile n value p bp be ps es) (hd:Z.rem value p=0):AUXLib.Prime.prime p := by
  have hv:=hs.1.2.1
  have hp:=hs.1.2.2.1
  apply (AUXLib.Prime.prime_alt p).mp
  refine ⟨by omega,?_⟩
  intro q hq hdq
  have hpdiv:p ∣ value:=by rw[rem_eq_mod value p (by omega)] at hd;exact Int.dvd_of_emod_eq_zero hd
  exact hs.2.2.2.1 q (by omega) (dvd_trans ((Z.divide_iff_dvd q p).mp hdq) hpdiv)

theorem search_finish (n value p bp be:Int)
    (hn:2 ≤ n ∧ n ≤ 10000000000) (hv:1 ≤ value) (hp:2 ≤ p) (hbe:1 ≤ be ∧ be ≤ 64) (hbp:2 ≤ bp ∧ bp ≤ n)
    (hd:Z.pow bp be ∣ n) (hcross:value < p*p)
    (hpast:∀q k,2 ≤ q ∧ q < p → 1 ≤ k → Z.pow q k ∣ n → k ≤ be)
    (hfuture:∀q k,p ≤ q → 1 ≤ k → Z.pow q k ∣ n → k ≤ be ∨ Z.pow q k ∣ value):BestPowerChoice n bp be := by
  apply best_of_global n bp be hn hbe hbp hd
  intro q k hq hk hpow
  by_cases hlt:q < p
  · exact hpast q k ⟨hq,hlt⟩ hk hpow
  · rcases hfuture q k (by omega) hk hpow with he|he
    · exact he
    · by_cases hk1:k ≤ 1
      · omega
      · have hb:=square_le_power q k hq (by omega)
        have hvb:=Int.le_of_dvd (by omega:0 < value) he
        nlinarith


theorem pow_one (p:Int):Z.pow p 1=p:=by change p^1=p;rw[_root_.pow_one]

theorem base_dvd_power (p k:Int) (hk:1 ≤ k):p ∣ Z.pow p k := by
  rw[pow_nat p k (by omega)]
  exact dvd_pow_self p (by omega:k.toNat≠0)

theorem search_initial (n:Int) (hn:2 ≤ n ∧ n ≤ 10000000000):FactorSearchProfile n n 2 n 1 [] [] := by
  have hstate:FactorSearchState n n 2 n 1:=by
    refine ⟨hn,by omega,by omega,by norm_num,by omega,by omega,dvd_refl _,?_,?_⟩
    · rw[pow_one]
    · intro q k hq;omega
  have hshape:FactorProfileShape 2 [] []:=by
    refine ⟨rfl,by constructor,Forall.nil,?_,?_⟩ <;> intro i hi <;> change 0 ≤ i ∧ i < 0 at hi <;> omega
  refine ⟨hstate,hshape,by change n=n*1;ring,?_,?_,Or.inl rfl,?_,?_,by omega,?_⟩
  · intro q hq;omega
  · intro i hi;change 0 ≤ i ∧ i < 0 at hi;omega
  · intro q k hq hk hd;exact Or.inr hd
  · intro hm k hk hd
    exact False.elim (hm (Int.emod_eq_zero_of_dvd (dvd_trans (base_dvd_power 2 k hk) hd)))
  · intro hsmall
    apply best_of_global n n 1 hn (by omega) (by omega) (by rw[pow_one])
    intro q k hq hk hd
    by_contra hbig
    have hb:=square_le_power q k hq (by omega)
    have hl:=Int.le_of_dvd (by omega:0 < n) hd
    nlinarith

theorem extract_initial (n value p bp be:Int) (ps es:List Int)
    (hs:FactorSearchProfile n value p bp be ps es) (hd:Z.rem value p=0) (hg:p*p ≤ value):
    FactorExtractState n value p 0 bp be ∧ FactorExtractOrigin n value p 0 bp be ps es ∧ FactorExtractGuard value p 0 := by
  have hp:=divisor_prime n value p bp be ps es hs hd
  have hz:Z.pow p 0=1:=rfl
  refine ⟨?_,?_,?_⟩
  · obtain ⟨hn,hv,hp',hps,hbe,hbp,hdiv,hpow,hpast⟩:=hs.1
    exact ⟨hn,hv,hp',by omega,hbe,hbp,by rw[hz,mul_one];exact hdiv,hpow⟩
  · exact ⟨hp,by rw[hz,mul_one];exact hs⟩
  · change p*p ≤ value*Z.pow p 0
    rw[hz,mul_one];exact hg


theorem shape_weaken (p:Int) (ps es:List Int) (h:FactorProfileShape p ps es):FactorProfileShape (p+1) ps es := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
  intro i hi
  have hb:=h.2.2.2.1 i hi
  omega

theorem search_skip (n value p bp be:Int) (ps es:List Int)
    (hs:FactorSearchProfile n value p bp be ps es) (hguard:p*p ≤ value) (hrem:Z.rem value p≠0):
    FactorSearchProfile n value (p+1) bp be ps es := by
  obtain ⟨hstate,hshape,hfactor,hnodiv,hexps,hbest,hfuture,hat,hnext,hfinish⟩:=hs
  obtain ⟨hn,hv,hp,hps,hbe,hbp,hd,hbpdiv,hpast⟩:=hstate
  have hm:value%p≠0:=by rw[←rem_eq_mod value p (by omega)];exact hrem
  have hmax:p ≤ 99999:=by
    by_contra hbad
    have he:p=100000:=by nlinarith
    have he':value=10000000000:=by nlinarith
    subst p;subst value;norm_num at hm
  have hpast':∀q k,2 ≤ q ∧ q < p+1 → 1 ≤ k → Z.pow q k ∣ n → k ≤ be:=by
    intro q k hq hk hpow
    by_cases hlt:q < p
    · exact hpast q k (by omega) hk hpow
    · have he:q=p:=by omega
      subst q;exact hat hm k hk hpow
  have hfuture':∀q k,p+1 ≤ q → 1 ≤ k → Z.pow q k ∣ n → k ≤ be ∨ Z.pow q k ∣ value:=by
    intro q k hq;exact hfuture q k (by omega)
  refine ⟨⟨hn,hv,by omega,by nlinarith,hbe,hbp,hd,hbpdiv,hpast'⟩,shape_weaken p ps es hshape,hfactor,?_,hexps,hbest,hfuture',?_,by omega,?_⟩
  · intro q hq hdiv
    by_cases hlt:q < p
    · exact hnodiv q (by omega) hdiv
    · have he:q=p:=by omega
      subst q;exact hm (Int.emod_eq_zero_of_dvd hdiv)
  · intro hm' k hk hpow
    rcases hfuture' (p+1) k (by omega) hk hpow with hh|hh
    · exact hh
    · exact False.elim (hm' (Int.emod_eq_zero_of_dvd (dvd_trans (base_dvd_power (p+1) k hk) hh)))
  · intro hcross
    exact search_finish n value (p+1) bp be hn hv.1 (by omega) hbe hbp hbpdiv hcross hpast' hfuture'

theorem prime_coprime (p q:Int) (hp:AUXLib.Prime.prime p) (hne:¬p ∣ q):IsCoprime p q := by
  have hp2:=AUXLib.Prime.prime_ge_2 p hp
  have hgd:(Int.gcd p q:Int) ∣ p:=Int.gcd_dvd_left p q
  have hgq:(Int.gcd p q:Int) ∣ q:=Int.gcd_dvd_right p q
  have hc:=AUXLib.Prime.prime_divisors p hp (Int.gcd p q) ((Z.divide_iff_dvd _ _).mpr hgd)
  have hnon:0 ≤ (Int.gcd p q:Int):=Int.natCast_nonneg _
  have hneq:(Int.gcd p q:Int)≠p:=by intro he;rw[he] at hgq;exact hne hgq
  have hgi:(Int.gcd p q:Int)=1:=by omega
  refine ⟨Int.gcdA p q,Int.gcdB p q,?_⟩
  have he:=Int.gcd_eq_gcd_ab p q
  rw[hgi] at he
  nlinarith

theorem power_divide_power (p q k:Int) (hk:0 ≤ k) (hd:p ∣ q):Z.pow p k ∣ Z.pow q k := by
  rw[pow_nat p k hk,pow_nat q k hk]
  exact pow_dvd_pow_of_dvd hd _

theorem power_mono_dvd (p a b:Int) (ha:0 ≤ a) (hab:a ≤ b):Z.pow p a ∣ Z.pow p b := by
  rw[pow_nat p a ha,pow_nat p b (by omega)]
  exact pow_dvd_pow p (by omega)

theorem extracted_exponent_bound (p value k e:Int) (hp:2 ≤ p) (he:0 ≤ e) (hk:1 ≤ k)
    (hn:¬p ∣ value) (hd:Z.pow p k ∣ value*Z.pow p e):k ≤ e := by
  by_contra hbad
  have hx:Z.pow p (e+1) ∣ value*Z.pow p e:=dvd_trans (power_mono_dvd p (e+1) k (by omega) (by omega)) hd
  rw[pow_step p e he,mul_comm (Z.pow p e) p] at hx
  have hnz:Z.pow p e≠0:=ne_of_gt (pow_positive p e (by omega) he)
  exact hn ((mul_dvd_mul_iff_right hnz).mp hx)

theorem coprime_power_cancel (p q value k e:Int) (hp:AUXLib.Prime.prime p)
    (hne:¬p ∣ q) (hk:0 ≤ k) (he:0 ≤ e) (hd:Z.pow q k ∣ value*Z.pow p e):Z.pow q k ∣ value := by
  have hc:=(prime_coprime p q hp hne).symm
  rw[pow_nat q k hk,pow_nat p e he] at hd
  rw[pow_nat q k hk]
  exact (hc.pow).dvd_of_dvd_mul_right hd


theorem range_snoc (n:Int) (hn:0 ≤ n):SumLib.Zrange 0 (n+1)=SumLib.Zrange 0 n++[n] := by
  unfold SumLib.Zrange
  rw[Int.sub_zero,Int.sub_zero,show (n+1).toNat=n.toNat+1 by omega,SumLib.Zrange_aux_app]
  have he:(0:Int)+Int.ofNat n.toNat=n:=by change 0+(n.toNat:Int)=n;omega
  rw[he]
  rfl

theorem read_append_left {A:Type} (d:A) (xs ys:List A) (i:Int) (hi:0 ≤ i ∧ i < Zlength xs):Znth i (xs++ys) d=Znth i xs d :=
  ListLib.app_Znth1 d xs ys i hi

theorem length_snoc {A:Type} (xs:List A) (x:A):Zlength (xs++[x])=Zlength xs+1 := by
  rw[Zlength_app,Zlength_cons,Zlength_nil];rfl

theorem read_last {A:Type} (d x:A) (xs:List A):Znth (Zlength xs) (xs++[x]) d=x := by
  rw[app_Znth2 d xs [x] (Zlength xs) (le_refl _),Int.sub_self];rfl

theorem product_append (ps es:List Int) (p e:Int) (hl:Zlength ps=Zlength es):
    FactorProfileProduct (ps++[p]) (es++[e])=FactorProfileProduct ps es*Z.pow p e := by
  unfold FactorProfileProduct
  rw[length_snoc,range_snoc _ (Zlength_nonneg ps),List.map_append,List.prod_append]
  have hm:(SumLib.Zrange 0 (Zlength ps)).map (fun i=>Z.pow (Znth i (ps++[p]) 1) (Znth i (es++[e]) 0))=
      (SumLib.Zrange 0 (Zlength ps)).map (fun i=>Z.pow (Znth i ps 1) (Znth i es 0)):=by
    apply List.map_congr_left
    intro i hi
    have hb:=(SumLib.In_Zrange 0 (Zlength ps) i).mpr hi
    rw[read_append_left 1 ps [p] i hb,read_append_left 0 es [e] i (by omega)]
  rw[hm]
  have hpe:Znth (Zlength ps) (ps++[p]) 1=p:=read_last 1 p ps
  have hee:Znth (Zlength ps) (es++[e]) 0=e:=by rw[hl,read_last]
  simp only[List.map_singleton,List.prod_singleton,hpe,hee]

theorem shape_append (p e:Int) (ps es:List Int) (hs:FactorProfileShape p ps es)
    (hp:AUXLib.Prime.prime p) (he:1 ≤ e ∧ e ≤ 64):FactorProfileShape (p+1) (ps++[p]) (es++[e]) := by
  have hp2:=AUXLib.Prime.prime_ge_2 p hp
  have hvals:Forall (fun x=>2 ≤ x ∧ x < p) ps:=(Forall_Znth _ 1 ps).mpr hs.2.2.2.1
  refine ⟨by rw[length_snoc,length_snoc,hs.1],?_,(Forall.iff_forall_mem.mpr (by intro q hq;rcases List.mem_append.mp hq with hq|hq;exact hs.2.2.1.mem hq;have heq:q=p:=List.mem_singleton.mp hq;exact heq.symm ▸ hp)),?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hs.2.1,by simp only[List.nodup_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_self],?_⟩
    intro x hx y hy
    have hy':y=p:=List.mem_singleton.mp hy
    subst y
    exact ne_of_lt (hvals.mem hx).2
  · intro i hi
    rw[length_snoc] at hi
    by_cases hb:i < Zlength ps
    · rw[read_append_left 1 ps [p] i (by omega)]
      have hh:=hs.2.2.2.1 i (by omega);omega
    · have hix:i=Zlength ps:=by omega
      rw[hix,read_last];omega
  · intro i hi
    rw[length_snoc] at hi
    by_cases hb:i < Zlength es
    · rw[read_append_left 0 es [e] i (by omega)]
      exact hs.2.2.2.2 i (by omega)
    · have hix:i=Zlength es:=by omega
      rw[hix,read_last];exact he


theorem extract_successor (n value p e bp be np ne:Int) (ps es:List Int)
    (hm:value%p≠0) (he1:1 ≤ e) (hg:FactorExtractGuard value p e)
    (hstate:FactorExtractState n value p e bp be) (ho:FactorExtractOrigin n value p e bp be ps es)
    (hbe:be ≤ ne) (hee:e ≤ ne) (hne:1 ≤ ne ∧ ne ≤ 64) (hnp:2 ≤ np ∧ np ≤ n)
    (hnd:Z.pow np ne ∣ n)
    (hatt:ne=1 ∨ ∃i,0 ≤ i ∧ i < Zlength (es++[e]) ∧ Znth i (ps++[p]) 1=np ∧ Znth i (es++[e]) 0=ne):
    FactorSearchProfile n value (p+1) np ne (ps++[p]) (es++[e]) := by
  obtain ⟨hn,hv,hp,he,hbe0,hbp,hprod,hpow⟩:=hstate
  obtain ⟨hprime,hs⟩:=ho
  obtain ⟨hsearch,hshape,hfactor,hnodiv,hexps,hbest,hfuture,hat,hnext,hfinish⟩:=hs
  obtain ⟨_,hvalue,_,_,_,_,_,_,hpast⟩:=hsearch
  have hnon:¬p ∣ value:=fun hd=>hm (Int.emod_eq_zero_of_dvd hd)
  have hmax:p ≤ 99999:=by
    have hpmax:p ≤ 100000:=by change p*p ≤ value*Z.pow p e at hg;nlinarith
    by_contra hbad
    have heq:p=100000:=by omega
    subst p
    have hh:=(AUXLib.Prime.prime_alt 100000).mpr hprime
    exact hh.2 2 (by omega) ⟨50000,by norm_num⟩
  have hvaldiv:value ∣ n:=dvd_trans (dvd_mul_right value (Z.pow p e)) hprod
  have hatp:∀k,1 ≤ k → Z.pow p k ∣ n → k ≤ ne:=by
    intro k hk hd
    rcases hfuture p k (le_refl _) hk hd with hb|hb
    · omega
    · have hh:=extracted_exponent_bound p value k e hp.1 he.1 hk hnon hb;omega
  have hpast':∀q k,2 ≤ q ∧ q < p+1 → 1 ≤ k → Z.pow q k ∣ n → k ≤ ne:=by
    intro q k hq hk hd
    by_cases hlt:q < p
    · have hh:=hpast q k (by omega) hk hd;omega
    · have heq:q=p:=by omega
      subst q;exact hatp k hk hd
  have hfuture':∀q k,p+1 ≤ q → 1 ≤ k → Z.pow q k ∣ n → k ≤ ne ∨ Z.pow q k ∣ value:=by
    intro q k hq hk hd
    rcases hfuture q k (by omega) hk hd with hb|hb
    · left;omega
    · by_cases hdiv:p ∣ q
      · left
        have hpp:Z.pow p k ∣ value*Z.pow p e:=dvd_trans (power_divide_power p q k (by omega) hdiv) hb
        have hh:=extracted_exponent_bound p value k e hp.1 he.1 hk hnon hpp;omega
      · right;exact coprime_power_cancel p q value k e hprime hdiv (by omega) he.1 hb
  refine ⟨⟨hn,hv,by omega,by nlinarith,hne,hnp,hvaldiv,hnd,hpast'⟩,
    shape_append p e ps es hshape hprime (by omega),?_,?_,?_,hatt,hfuture',?_,by omega,?_⟩
  · rw[product_append ps es p e hshape.1,hfactor];ring
  · intro q hq hd
    by_cases hlt:q < p
    · apply hnodiv q (by omega)
      exact dvd_trans hd (dvd_mul_right value (Z.pow p e))
    · have heq:q=p:=by omega
      subst q;exact hnon hd
  · intro i hi
    rw[length_snoc] at hi
    by_cases hb:i < Zlength es
    · rw[read_append_left 0 es [e] i (by omega)]
      have hh:=hexps i (by omega);omega
    · have heq:i=Zlength es:=by omega
      rw[heq,read_last];exact hee
  · intro hm' k hk hd
    rcases hfuture' (p+1) k (le_refl _) hk hd with hh|hh
    · exact hh
    · exact False.elim (hm' (Int.emod_eq_zero_of_dvd (dvd_trans (base_dvd_power (p+1) k hk) hh)))
  · intro hcross
    exact search_finish n value (p+1) np ne hn hv.1 (by omega) hne hnp hnd hcross hpast' hfuture'


theorem uniform_list (xs:List Int) (p i:Int) (hi:0 ≤ i) (hl:Zlength xs=i)
    (hs:∀j,0 ≤ j ∧ j < i → Znth j xs 0=p):xs=List.replicate i.toNat p := by
  apply (ListLib.list_eq_ext xs (List.replicate i.toNat p) 0).mpr
  refine ⟨?_,?_⟩
  · change Zlength xs=Int.ofNat (List.replicate i.toNat p).length
    rw[List.length_replicate,hl]
    exact (Int.toNat_of_nonneg hi).symm
  · intro j hj
    change 0 ≤ j ∧ j < Zlength xs at hj
    change Znth j xs 0=Znth j (List.replicate i.toNat p) 0
    rw[hs j (by omega)]
    symm;exact Znth_repeat_lt 0 i.toNat j p (by change 0 ≤ j ∧ j < (i.toNat:Int);omega)

theorem uniform_product (xs:List Int) (p:Int) (hl:1 ≤ Zlength xs)
    (hs:∀j,0 ≤ j ∧ j < Zlength xs-1 → Znth j xs 0=p):
    xs.prod=Znth (Zlength xs-1) xs 0*Z.pow p (Zlength xs-1) := by
  have hpre:sublist 0 (Zlength xs-1) xs=List.replicate (Zlength xs-1).toNat p:=by
    apply uniform_list _ p (Zlength xs-1) (by omega)
    · have hh:Zlength (sublist 0 (Zlength xs-1) xs)=(Zlength xs-1)-0:=ListLib.Zlength_sublist 0 (Zlength xs-1) xs (by omega) (by change Zlength xs-1 ≤ Zlength xs;omega)
      omega
    · intro j hj
      rw[Znth_sublist 0 0 j (Zlength xs-1) xs (by omega) (by omega),Int.add_zero]
      exact hs j hj
  have hsplit:=sublist_split 0 (Zlength xs) (Zlength xs-1) xs (by omega) (by omega)
  rw[sublist_self xs (Zlength xs) rfl,hpre] at hsplit
  have hlast:sublist (Zlength xs-1) (Zlength xs) xs=[Znth (Zlength xs-1) xs 0]:=by
    simpa only[Int.sub_add_cancel] using sublist_single 0 (Zlength xs-1) xs (by omega)
  rw[hlast] at hsplit
  calc
    xs.prod=(List.replicate (Zlength xs-1).toNat p++[Znth (Zlength xs-1) xs 0]).prod:=congrArg List.prod hsplit
    _=Znth (Zlength xs-1) xs 0*Z.pow p (Zlength xs-1):=by
      rw[List.prod_append,List.prod_replicate,List.prod_singleton,pow_nat p (Zlength xs-1) (by omega)];ring

theorem choice_power_divides (n p e:Int) (he:2 ≤ e) (hb:BestPowerChoice n p e):Z.pow p e ∣ n := by
  obtain ⟨hn,he0,hp,xs,hl,hpref,hvalid,hspec⟩:=hb
  have hzero:=hpref 0 (by omega)
  cases xs with
  | nil=>have hh:=hvalid.1;change (0:Int) < 0 at hh;omega
  | cons x xs=>
    change x=p at hzero
    subst x
    have hd:=power_length_dvd p (p::xs) (chain_head_all p xs hvalid.2.2.2)
    rw[hvalid.2.2.1] at hd
    have heq:e.toNat=(p::xs).length:=congrArg Int.toNat hl.symm
    rw[pow_nat p e (by omega),heq]
    exact hd

theorem output_initial (n p e:Int) (hb:BestPowerChoice n p e):OutputPrefixState n p e 0 n [] := by
  refine ⟨hb,by have h:=hb.2.1;omega,by have h:=hb.1;omega,rfl,?_,?_⟩
  · intro j hj;omega
  · change n*1=n;ring

theorem output_step (n p e i rest:Int) (written:List Int) (hi:i+1 < e) (ho:OutputPrefixState n p e i rest written):
    OutputPrefixState n p e (i+1) (Z.quot rest p) (written++[p]) := by
  obtain ⟨hb,hib,hr,hl,hpref,hprod⟩:=ho
  have hp:=hb.2.2.1
  have hn:=hb.1
  have hd:=choice_power_divides n p e (by omega) hb
  have hdi:Z.pow p (i+1) ∣ rest*Z.pow p i:=by
    rw[hprod]
    exact dvd_trans (power_mono_dvd p (i+1) e (by omega) (by omega)) hd
  rw[pow_step p i hib.1,mul_comm (Z.pow p i) p] at hdi
  have hnz:Z.pow p i≠0:=ne_of_gt (pow_positive p i (by omega) hib.1)
  have hdr:p ∣ rest:=(mul_dvd_mul_iff_right hnz).mp hdi
  have hrem:Z.rem rest p=0:=by rw[rem_eq_mod rest p (by omega)];exact Int.emod_eq_zero_of_dvd hdr
  have hq:1 ≤ Z.quot rest p ∧ Z.quot rest p ≤ n:=by
    rw[quotient_eq_div rest p (by omega)]
    have hpos:=Int.ediv_pos_of_pos_of_dvd (by omega:0 < rest) (by omega:0 ≤ p) hdr
    have hle:=Int.ediv_le_self p (by omega:0 ≤ rest)
    omega
  refine ⟨hb,by omega,hq,by rw[length_snoc,hl],?_,?_⟩
  · intro j hj
    by_cases hji:j < i
    · rw[read_append_left 0 written [p] j (by omega)]
      exact hpref j (by omega)
    · have heq:j=Zlength written:=by omega
      rw[heq,read_last]
  · rw[extract_scale rest p i hr.1 hp.1 hib.1 hrem,hprod]

theorem output_final (n p e rest:Int) (written:List Int)
    (ho:OutputPrefixState n p e (e-1) rest written):FinalOutputSequence n p e rest (written++[rest]) := by
  obtain ⟨hb,hi,hr,hl,hpref,hprod⟩:=ho
  obtain ⟨xs,hxslen,hxspref,hxsvalid,hxsspec⟩:=hb.2.2.2
  have hxprod:=uniform_product xs p (by omega) (by intro j hj;exact hxspref j (by omega))
  rw[hxslen,hxsvalid.2.2.1] at hxprod
  have hnz:Z.pow p (e-1)≠0:=ne_of_gt (pow_positive p (e-1) (by have hh:=hb.2.2.1;omega) (by omega))
  have hlast:rest=Znth (e-1) xs 0:=mul_right_cancel₀ hnz (hprod.trans hxprod)
  have heq:written++[rest]=xs:=by
    apply (ListLib.list_eq_ext (written++[rest]) xs 0).mpr
    refine ⟨?_,?_⟩
    · change Zlength (written++[rest])=Zlength xs
      rw[length_snoc,hl,hxslen];omega
    · intro j hj
      change 0 ≤ j ∧ j < Zlength (written++[rest]) at hj
      rw[length_snoc] at hj
      change Znth j (written++[rest]) 0=Znth j xs 0
      by_cases hjl:j < Zlength written
      · rw[read_append_left 0 written [rest] j (by omega),hpref j (by omega),hxspref j (by omega)]
      · have hj':j=Zlength written:=by omega
        rw[hj',read_last,hl];exact hlast
  refine ⟨hb,hr,by rw[length_snoc,hl];omega,?_,?_,hprod,heq.symm ▸ hxsspec⟩
  · intro j hj
    rw[read_append_left 0 written [rest] j (by omega)]
    exact hpref j hj
  · rw[←hl,read_last]


theorem extract_profile (n value p e bp be:Int) (ps es:List Int)
    (hm:value%p≠0) (he1:1 ≤ e) (hg:FactorExtractGuard value p e)
    (hstate:FactorExtractState n value p e bp be) (ho:FactorExtractOrigin n value p e bp be ps es):
    FactorExtractProfile n value p e bp be ps es := by
  obtain ⟨hn,hv,hp,he,hbe,hbp,hprod,hpow⟩:=hstate
  have hstate:FactorExtractState n value p e bp be:=⟨hn,hv,hp,he,hbe,hbp,hprod,hpow⟩
  obtain ⟨hsearch,hshape,hfactor,hnodiv,hexps,hbest,hfuture,hat,hnext,hfinish⟩:=ho.2
  have hpp:Z.pow p e ∣ n:=dvd_trans (dvd_mul_left _ _) hprod
  have hple:p ≤ n:=Int.le_of_dvd (by omega:0 < n) (dvd_trans (base_dvd_power p e he1) hpp)
  have hpnext:p+1 ≤ 100001:=by
    have hscale:=hsearch.2.1
    change p*p ≤ value*Z.pow p e at hg
    nlinarith
  refine ⟨hstate,ho,hshape,hfactor,hexps,hbest,fun _=>hple,fun _=>hpnext,?_,?_⟩
  · intro hm' hge
    apply extract_successor n value p e bp be p e ps es hm' he1 hg hstate ho (by omega) (le_refl _) (by omega) (by omega) hpp
    right
    refine ⟨Zlength es,Zlength_nonneg es,?_,?_,?_⟩
    · rw[length_snoc];omega
    · rw[←hshape.1,read_last]
    · exact read_last 0 e es
  · intro hm' hle
    apply extract_successor n value p e bp be bp be ps es hm' he1 hg hstate ho (le_refl _) hle hbe hbp hpow
    rcases hbest with hbest|hbest
    · exact Or.inl hbest
    · obtain ⟨j,hj0,hj1,hjp,hje⟩:=hbest
      right;refine ⟨j,hj0,?_,?_,?_⟩
      · rw[length_snoc];omega
      · rw[read_append_left 1 ps [p] j (by have hh:=hshape.1;omega)];exact hjp
      · rw[read_append_left 0 es [e] j (by omega)];exact hje

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P033_1454D_number_into_sequence_lib
