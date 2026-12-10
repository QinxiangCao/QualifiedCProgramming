theory Algorithm_MapLib
  imports "MonadLib.StateRelMonad"
begin

definition t_empty :: "'v \<Rightarrow> 'k \<Rightarrow> 'v" where
  "t_empty v = (\<lambda>_. v)"

locale Mapping =
  fixes eq_dec :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
begin

definition t_set :: "('k \<Rightarrow> 'v) \<Rightarrow> 'k \<Rightarrow> 'v \<Rightarrow> 'k \<Rightarrow> 'v" where
  "t_set m k v = (\<lambda>k'. if eq_dec k k' then v else m k')"

abbreviation map_set where "map_set k v m \<equiv> t_set m k v"

notation map_set ("_ '!->' _;/ _" [101,101,100] 100)
end

bundle map_scope
begin
notation t_empty ("'_' '!->' _" [0] 100)
end

lemma isabelle_predicate_equivalence:
  "Sets.lift_equiv (=) = ((=) :: ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool)"
  by (rule ext, rule ext) (simp add: Sets.lift_equiv_def fun_eq_iff)

lemma isabelle_Hoare_run:
  "StateRelHoare.Hoare P c Q \<Longrightarrow> P s \<Longrightarrow> c s a t \<Longrightarrow> Q a t"
  unfolding StateRelHoare.Hoare_def by blast

end
