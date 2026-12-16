import P.AbcPolynomialMethod.ExplicitFieldCounting.TowerConst
import P.AbcPolynomialMethod.FieldCountingCorollaries.CountsFiveExponentials
import P.AbcPolynomialMethod.EtaleChartSizes.ComapDomainSumElim

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem computableFiveExponentialsConstant : Computable₂ fiveExponentialsConstant :=
  ((primrecTower 5).comp (Primrec.nat_mul.comp
    (ArithmeticCondition_3.primrecInProof.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 7)
      (ArithmeticCondition_3.primrecInProof.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)) (Primrec.const
          4))))
    (ArithmeticCondition_3.primrecInProof.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 6)))).to_comp

theorem countingFieldsBoundsAllCountsWith_3 (submoduleLeSum : NumberFieldAbc.FinalStage.NumberFieldRelativeInequalityAt) :
    CountingFieldsBounds.AllCountsWith towerConst :=
  countingFieldsBoundsAllCountsWith EffectiveFormSteps.monoAevalIff submoduleLeSum

theorem countsFiveExponentials_2 (submoduleLeSum : NumberFieldAbc.FinalStage.NumberFieldRelativeInequalityAt) : CountsFiveExponentials :=
  countsFiveExponentials (locInProof_2 EffectiveFormSteps.monoAevalIff) filterInProof_2 submoduleLeSum

end ExplicitBounds.CountingFieldsBounds.TowerConstants
