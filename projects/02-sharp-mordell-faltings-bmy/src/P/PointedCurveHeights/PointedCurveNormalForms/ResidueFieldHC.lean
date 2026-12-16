import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.OrderEncardMem
import P.PointedCurveHeights.PointedCurveNormalForms.IsAdmissibleEqAlgebraMap

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

open Arithmetic.MilnorWood.GenusImpl

theorem residueFieldHC : RegularModelCondition := by
  intro hS O K _ _ _ _ _ _ g C hg hC hy hf
  obtain ⟨hordImpl, hMatrixBound⟩ := AddValLeIffDvdAddValTheory.orderEncardMem hS C hg hC hy hf
  obtain ⟨Cb, sizesInProof_6, nthInProof, hEqInProof_62⟩ :=
    (hS.extensionsInProof (ResidueField O) g (OrderTopAddLeMulSingleEqZeroTheory.mvPolynomialValuation C.ring)).1 hordImpl hMatrixBound
  obtain ⟨C', hC', -, hring, hlift⟩ := CardSdiffFilterNotTheory.isAdmissibleEqAlgebraMap hS C hg hC hy Cb sizesInProof_6 nthInProof hEqInProof_62
  choose y hIsIntegralIdentity hyk using hlift
  have hcoefImpl : ∀ j w, C'.c j w ∈ (algebraMap O K).range := fun j w =>
    ⟨(y j).coeff (w - j), by rw [MvPolynomialPolynomialConstBallData.c, ← hIsIntegralIdentity]; rfl⟩
  obtain ⟨D, hD, hTableAlgebraMap, -, -⟩ :=
    (hS.genusInProof K g C' hC').2.2.2.2.2.2 O (algebraMap O K) (IsFractionRing.injective O K) hcoefImpl
  refine ⟨D, hD, by rw [hTableAlgebraMap]; exact hring, ?_⟩
  have hDf : ∀ j, D.f j = y j := by
    intro j
    ext n
    apply IsFractionRing.injective O K
    have := congrArg (fun E : MvPolynomialPolynomialConstBallData K g => (E.f j).coeff n) hTableAlgebraMap
    simp only [MvPolynomialPolynomialConstBallData.map] at this
    rw [← hIsIntegralIdentity j] at this
    simpa using this
  intro j w hw
  have := nthInProof j w hw
  simp only [MvPolynomialPolynomialConstBallData.c, MvPolynomialPolynomialConstBallData.map] at this ⊢
  rw [hDf j, hyk j]
  exact this

end Arithmetic.MilnorWood.GenusImpl.NormalForms
