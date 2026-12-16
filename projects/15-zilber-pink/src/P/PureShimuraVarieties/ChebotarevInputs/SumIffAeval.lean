import P.PureShimuraVarieties.AdicGaloisImages.TendstoLeSub
import P.PureShimuraVarieties.ChebotarevInputs.CoeffIdentity
import P.SiegelModularVarieties.PureShimuraAssembly.TopLie

open PureShimuraProof in
theorem PureShimuraProof.tendstoLeSub (o : AllData) : PureShimura.ArithmeticActionToGrpCondition_2 :=
  PureShimura.AdicGaloisImages.tendstoLeSub (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (mvPolynomialHcMin o) (hcMinCoefficientNorm o) PureShimuraFromComplexityBound.powLeDist_2 (subgroupZModSubmodule o) (yUCondition o) (subgroupZMod_32 o) (subgroupZModYPairCondition o)
    (subgroupZModSubmodule_2 o) (subgroupSubalgebraSubring o) fun S => subgroupZModSubIff o S (topSubgroupTop o S) (subgroupSubalgebraSpanBound o S) (subgroupZModFindLie o S)
theorem PureShimuraProof.sumIffAeval : DedekindZetaIsArithFrobAtTheory_2.KeepCondition → PureShimura.ArithmeticActionToGrpCondition_2 := fun h => PureShimuraProof.tendstoLeSub ⟨h.valuationSubringValuation, h.ch⟩
