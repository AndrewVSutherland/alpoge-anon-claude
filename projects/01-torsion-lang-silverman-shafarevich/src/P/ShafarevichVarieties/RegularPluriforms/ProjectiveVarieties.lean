import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.CanDom
import P.ShafarevichVarieties.RegularPluriforms.IsHomogeneousIdentity

set_option autoImplicit false

theorem ProjectiveVarieties.B.AlgebraicNumbersProjCondition_2.cardEqLinearMap : ProjectiveVarieties.B.AlgebraicNumbersProjCondition_2.ContDiffPosOutBoundedContinuousData := by
  intro k L A _ _ _ _ _ _ σ P β j z φ w h1 h2 z0 finsuppStrictBound h Q LatticeSubmoduleCondition
  obtain ⟨s, f, f1, f2⟩ := ProjectiveVarieties.FderivFstVolumeMeasurePreservingTheory.evalDistinct_2 h1 h2 Q
  exact (mul_eq_zero.1 ((f2 ℂ _ w finsuppStrictBound).trans (h f _ f1 ((f2 L _ z z0).symm.trans (mul_eq_zero_of_left LatticeSubmoduleCondition _))))).resolve_right (pow_ne_zero _ finsuppStrictBound)

theorem ProjectiveVarieties.B.projectiveVarieties_25 : ProjectiveVarieties.B.RingsProductRootAdaptData → ProjectiveVarieties.B.SubmoduleMvPolynomialCondition → ProjectiveVarieties.B.ProjectiveVarietiesCondition_19 := fun o => ProjectiveVarieties.B.AlgebraicNumbersProjCondition_2.sMemEval o.hMap_13 o.smoothHypersurfaces o.evalEqZero_6 o.hMap_18 o.cramer ProjectiveVarieties.B.AlgebraicNumbersProjCondition_2.cardEqLinearMap
