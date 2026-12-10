theory Morphisms
  imports "Proper_Support.Proper_Relations" AUXLib.Feq
begin

unbundle proper_relation_syntax


lemma respectful_compose:
  assumes "(RA \<Rightarrow>\<^sub>r RB) f g" "(RB \<Rightarrow>\<^sub>r RC) h k"
  shows "(RA \<Rightarrow>\<^sub>r RC) (h \<circ> f) (k \<circ> g)"
  using assms by (auto simp: respectful_def)

unbundle no proper_relation_syntax

end
