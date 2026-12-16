import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.ReductionOfIdeals.Large

set_option autoImplicit false
theorem ProjectiveVarieties.D.projectiveVarieties_24 : ProjectiveVarieties.D.SmoothHypersurfacesBGtSummandData → ProjectiveVarieties.D.ValuationSubringIdealCondition_3 := fun _ N m _ _ O I => ProjectiveVarieties.D.submoduleMatrix_10.residueDistinct O (SmoothHypersurfaces.finsuppAntidiagUniv N m) (fun _ h α a =>
  Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum α).symm.trans (by_contra fun q => MvPolynomial.mem_support_iff.1 a (h.coeff_eq_zero q)), Finset.subset_univ _⟩) I
