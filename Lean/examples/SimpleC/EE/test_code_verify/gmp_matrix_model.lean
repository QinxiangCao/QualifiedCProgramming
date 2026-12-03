import SimpleC.EE.test_code_verify.gmp_model
import AUXLib.ListLib
import ListLib.General.Length
namespace SimpleC.EE.test_code_verify.gmp_matrix_model
open AUXLib SimpleC.EE.test_code_verify.gmp_model
set_option maxHeartbeats 500000
abbrev matrix:=Int→Int→Int
abbrev vector:=Int→Int
def matrix_shape (rows cols:Int):Prop:=0≤rows ∧ 0≤cols
def matrix_eq_on (rows cols:Int) (a b:matrix):Prop:=∀i j,0≤i ∧ i<rows→0≤j ∧ j<cols→a i j=b i j
def matrix_zero:matrix:=fun _ _=>0
def row_major_index (cols i j:Int):Int:=i*cols+j
def rep_matrix (xs:List Int) (rows cols:Int) (a:matrix):Prop:=matrix_shape rows cols ∧
  Zlength xs=rows*cols ∧ ∀i j,0≤i ∧ i<rows→0≤j ∧ j<cols→Znth (row_major_index cols i j) xs 0=a i j
def dot_prod_nat (a b:matrix) (row col:Int):Nat→Int
  | 0=>0
  | k+1=>dot_prod_nat a b row col k+a row k*b k col
def dot_prod (a b:matrix) (row col len:Int):Int:=dot_prod_nat a b row col len.toNat
def vector_as_col (x:vector):matrix:=fun i _=>x i
def mat_mod (p rows cols:Int) (a:matrix):Prop:=0<p ∧ ∀i j,0≤i ∧ i<rows→0≤j ∧ j<cols→0≤a i j ∧ a i j<p
def vector_mod (p n:Int) (x:vector):Prop:=0<p ∧ ∀i,0≤i ∧ i<n→0≤x i ∧ x i<p
def rep_vector (xs:List Int) (n:Int) (x:vector):Prop:=0≤n ∧ Zlength xs=n ∧ ∀i,0≤i ∧ i<n→Znth i xs 0=x i
def vector_from_aug_rhs (a:matrix) (n:Int):vector:=fun i=>a i n
def aug_linear_lhs (a:matrix) (x:vector) (i n:Int):Int:=dot_prod a (vector_as_col x) i 0 n
def aug_solution_mod (p n:Int) (a:matrix) (x:vector):Prop:=0<p ∧ ∀i,0≤i ∧ i<n→aug_linear_lhs a x i n%p=a i n%p
def same_solution_set_mod (p n:Int) (a b:matrix):Prop:=∀x,aug_solution_mod p n a x↔aug_solution_mod p n b x
def rref_prefix_mod (p n k:Int) (a:matrix):Prop:=0<p ∧ (0≤k ∧ k≤n) ∧ ∀r c,0≤r ∧ r<n→0≤c ∧ c<k→a r c=if r=c then 1 else 0
def gauss_inv (p n k:Int) (a b:matrix):Prop:=mat_mod p n (n+1) b ∧ same_solution_set_mod p n a b ∧ rref_prefix_mod p n k b
def gauss_success (p n:Int) (a:matrix) (x:vector):Prop:=vector_mod p n x ∧ aug_solution_mod p n a x
def matrix_row_swap (a:matrix) (r1 r2:Int):matrix:=fun i j=>if i=r1 then a r2 j else if i=r2 then a r1 j else a i j
def matrix_row_scale_mod (p:Int) (a:matrix) (row inv:Int):matrix:=fun i j=>if i=row then (inv*a i j)%p else a i j
def matrix_row_elim_mod (p:Int) (a:matrix) (pivot target factor:Int):matrix:=fun i j=>if i=target then (a i j-factor*a pivot j)%p else a i j

theorem rep_length (xs:List Int) (rows cols:Int) (a:matrix) (h:rep_matrix xs rows cols a):Zlength xs=rows*cols:=h.2.1
theorem rep_functional (xs:List Int) (rows cols:Int) (a b:matrix) (ha:rep_matrix xs rows cols a) (hb:rep_matrix xs rows cols b):matrix_eq_on rows cols a b:=by
  intro i j hi hj
  exact (ha.2.2 i j hi hj).symm.trans (hb.2.2 i j hi hj)
theorem flat_coordinates (rows cols k:Int) (hr:0≤rows) (hc:0≤cols) (hk:0≤k ∧ k<rows*cols):
    (0≤k/cols ∧ k/cols<rows) ∧ (0≤k%cols ∧ k%cols<cols) ∧ row_major_index cols (k/cols) (k%cols)=k:=by
  have hc':0<cols:=by
    by_contra hn
    have he:cols=0:=by omega
    rw[he,Int.mul_zero] at hk
    omega
  have hdiv:0≤k/cols:=Int.ediv_nonneg hk.1 (by omega)
  have hmod0:=Int.emod_nonneg k (show cols≠0 from by omega)
  have hmod1:=Int.emod_lt_of_pos k hc'
  have he:=Int.emod_add_ediv k cols
  have hu:k/cols<rows:=by
    by_contra hn
    have hh:=mul_le_mul_of_nonneg_right (show rows≤k/cols from by omega) hc
    nlinarith
  exact ⟨⟨hdiv,hu⟩,⟨hmod0,hmod1⟩,by unfold row_major_index;nlinarith⟩
theorem flat_mismatch (xs ys:List Int) (rows cols:Int) (a b:matrix) (k:Int)
    (ha:rep_matrix xs rows cols a) (hb:rep_matrix ys rows cols b) (hk:0≤k ∧ k<rows*cols)
    (hn:Znth k xs 0≠Znth k ys 0):¬matrix_eq_on rows cols a b:=by
  intro he
  obtain ⟨hi,hj,hij⟩:=flat_coordinates rows cols k ha.1.1 ha.1.2 hk
  have hx:=ha.2.2 (k/cols) (k%cols) hi hj
  have hy:=hb.2.2 (k/cols) (k%cols) hi hj
  rw[hij] at hx hy
  exact hn (hx.trans ((he _ _ hi hj).trans hy.symm))
theorem rep_unique (xs ys:List Int) (rows cols:Int) (a:matrix)
    (ha:rep_matrix xs rows cols a) (hb:rep_matrix ys rows cols a):xs=ys:=by
  apply (ListLib.list_eq_ext xs ys 0).mpr
  refine ⟨ha.2.1.trans hb.2.1.symm,?_⟩
  intro k hk
  change 0≤k ∧ k<Zlength xs at hk
  have hkb:0≤k ∧ k<rows*cols:=by rw[←ha.2.1];exact hk
  obtain ⟨hi,hj,hij⟩:=flat_coordinates rows cols k ha.1.1 ha.1.2 hkb
  have hx:=ha.2.2 (k/cols) (k%cols) hi hj
  have hy:=hb.2.2 (k/cols) (k%cols) hi hj
  rw[hij] at hx hy
  exact hx.trans hy.symm
theorem rep_congr (xs:List Int) (rows cols:Int) (a b:matrix) (ha:rep_matrix xs rows cols a)
    (he:matrix_eq_on rows cols a b):rep_matrix xs rows cols b:=
  ⟨ha.1,ha.2.1,fun i j hi hj=>(ha.2.2 i j hi hj).trans (he i j hi hj)⟩
theorem dot_step (a b:matrix) (row col k:Int) (hk:0≤k):
    dot_prod a b row col (k+1)=dot_prod a b row col k+a row k*b k col:=by
  unfold dot_prod
  rw[show (k+1).toNat=k.toNat+1 from by omega,dot_prod_nat,Int.toNat_of_nonneg hk]
theorem scale_cancel (p s t x:Int) (hi:mod_inverse_spec p s t) (hx:0≤x ∧ x<p):
    (t*((s*x)%p))%p=x:=by
  rw[Int.mul_emod,Int.emod_emod,←Int.mul_emod]
  have he:t*(s*x)=(s*t)*x:=by ring
  rw[he,Int.mul_emod,hi.2.2.2,←Int.mul_emod,Int.one_mul]
  exact Int.emod_eq_of_lt hx.1 hx.2
theorem elim_cancel (p y a f b:Int) (hp:0<p) (hy:0≤y ∧ y<p) (hs:(f+b)%p=0):
    (((y-f*a)%p)-b*a)%p=y:=by
  rw[Int.sub_emod,Int.emod_emod,←Int.sub_emod]
  have he:y-f*a-b*a=y-(f+b)*a:=by ring
  rw[he,Int.sub_emod,Int.mul_emod,hs,Int.zero_mul,Int.zero_emod,Int.sub_zero,Int.emod_emod]
  exact Int.emod_eq_of_lt hy.1 hy.2

theorem roundtrip_identity (p n:Int) (a:matrix) (r1 r2 s t f b:Int)
    (h1:0≤r1 ∧ r1<n) (h2:0≤r2 ∧ r2<n) (hn:r1≠r2)
    (hm:mat_mod p n (n+1) a) (hi:mod_inverse_spec p s t) (hs:(f+b)%p=0):
    matrix_eq_on n (n+1)
      (matrix_row_swap (matrix_row_scale_mod p
        (matrix_row_elim_mod p (matrix_row_elim_mod p
          (matrix_row_scale_mod p (matrix_row_swap a r1 r2) r1 s) r1 r2 f) r1 r2 b) r1 t) r1 r2) a:=by
  intro i j hrow hcol
  by_cases he:i=r1
  · subst i
    simp only[matrix_row_swap,matrix_row_scale_mod,matrix_row_elim_mod,if_pos rfl,if_neg hn,if_neg hn.symm]
    exact elim_cancel p (a r1 j) ((s*a r2 j)%p) f b hm.1 (hm.2 r1 j h1 hcol) hs
  · by_cases he':i=r2
    · subst i
      simp only[matrix_row_swap,matrix_row_scale_mod,matrix_row_elim_mod,if_pos rfl,if_neg hn,if_neg hn.symm]
      exact scale_cancel p s t (a r2 j) hi (hm.2 r2 j h2 hcol)
    · simp only[matrix_row_swap,matrix_row_scale_mod,matrix_row_elim_mod,if_neg he,if_neg he']
theorem substitution_dot_step (xs xv:List Int) (n:Int) (a:matrix) (x:vector) (i j:Int)
    (ha:rep_matrix xs n (n+1) a) (hx:rep_vector xv n x) (hi:0≤i ∧ i<n) (hj:0≤j ∧ j<n):
    dot_prod a (vector_as_col x) i 0 (j+1)=dot_prod a (vector_as_col x) i 0 j+
      Znth (i*(n+1)+j) xs 0*Znth j xv 0:=by
  rw[dot_step _ _ _ _ _ hj.1,hx.2.2 j hj]
  have he:=ha.2.2 i j hi (by omega)
  change Znth (i*(n+1)+j) xs 0=a i j at he
  rw[he]
  rfl
theorem substitution_residue (p n i:Int) (xs:List Int) (a:matrix) (x:vector)
    (hi:0≤i ∧ i<n) (ha:rep_matrix xs n (n+1) a) (hm:mat_mod p n (n+1) a) (hs:gauss_success p n a x):
    dot_prod a (vector_as_col x) i 0 n%p=Znth (i*(n+1)+n) xs 0:=by
  have he:=ha.2.2 i n hi (by omega)
  change Znth (i*(n+1)+n) xs 0=a i n at he
  rw[he]
  have hh:=hs.2.2 i hi
  change dot_prod a (vector_as_col x) i 0 n%p=a i n%p at hh
  rw[hh]
  exact Int.emod_eq_of_lt (hm.2 i n hi (by omega)).1 (hm.2 i n hi (by omega)).2
theorem substitution_dot_nonneg (p n:Int) (a:matrix) (x:vector) (i:Int)
    (hi:0≤i ∧ i<n) (hm:mat_mod p n (n+1) a) (hx:vector_mod p n x):0≤dot_prod a (vector_as_col x) i 0 n:=by
  have key:∀k:Nat,(k:Int)≤n→0≤dot_prod_nat a (vector_as_col x) i 0 k:=by
    intro k
    induction k with
    | zero=>intro _;exact le_refl 0
    | succ k ih=>
      intro hk
      have hh:=ih (by omega)
      have ha:=hm.2 i k hi (by omega)
      have hxx:=hx.2 k (by omega)
      change 0≤dot_prod_nat a (vector_as_col x) i 0 k+a i k*x k
      nlinarith
  exact key n.toNat (by omega)
end SimpleC.EE.test_code_verify.gmp_matrix_model
