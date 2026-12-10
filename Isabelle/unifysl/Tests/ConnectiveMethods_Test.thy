theory ConnectiveMethods_Test
  imports Unifysl.TheoryOfPropositionalConnectives
    Unifysl.TheoryOfIteratedConnectives
    Unifysl.IterSepcon
begin

lemma test_AddConnective_iffp:
  assumes AX: "MinimumAxiomatization impp provable"
    and AA: "AndAxiomatization impp andp provable"
  shows "IffAxiomatization impp (AndImp2Iff impp andp) provable"
  using AX AA AndImp2Iff_Normal by AddConnective_iffp

lemma test_AddConnective_truep:
  assumes AX: "MinimumAxiomatization impp provable"
    and FA: "FalseAxiomatization impp falsep provable"
  shows "TrueAxiomatization (FalseImp2True impp falsep) provable"
  using AX FA FalseImp2True_Normal by AddConnective_truep

lemma test_AddConnective_negp:
  assumes AX: "MinimumAxiomatization impp provable"
    and FA: "FalseAxiomatization impp falsep provable"
  shows "IntuitionisticNegAxiomatization impp (FalseImp2Neg impp falsep) provable"
  using AX FA FalseImp2Neg_Normal by AddConnective_negp

lemma test_AddConnective_truep_impp_self:
  assumes AX: "MinimumAxiomatization impp provable"
  shows "TrueAxiomatization (MinimumLanguage.ImpSelf2True impp x) provable"
  using AX MinimumLanguage.ImpSelf2True_Normal by AddConnective_truep_impp_self

lemma test_AddConnective_iter_andp_left:
  assumes D: "IterAndDefinition_left iter_andp andp truep"
    and AX: "MinimumAxiomatization impp provable"
    and IA: "IffAxiomatization impp iffp provable"
  shows "IterAndAxiomatization_left andp iffp truep iter_andp provable"
  using D AX IA by AddConnective_iter_andp

lemma test_AddConnective_iter_sepcon_left:
  assumes AX: "MinimumAxiomatization impp provable"
    and IA: "IffAxiomatization impp iffp provable"
    and D: "IterSepconDefinition_left sepcon emp iter_sepcon"
  shows "IterSepconAxiomatization_left impp sepcon emp iter_sepcon provable"
  using AX IA D by AddConnective_iter_sepcon

end
