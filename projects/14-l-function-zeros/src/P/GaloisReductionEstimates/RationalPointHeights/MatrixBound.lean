module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.GaloisReductionEstimates.RationalPointHeights.ResEqMatrix2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData.HuUTheory_2
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}
  (S : LamDenseIsDenseLamData h c p)

theorem matrixBound_56 {u u' u'' α β β' : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u')
    (hu'' : QuantitativeImpl.QuantitativeCondition h u'') (uInProof_3 : L2Filtration.IsOpposite u u') (uInProof_4 : L2Filtration.IsOpposite u u'') (hα : L2Filtration.PairingsCancelOnSteps u u' α)
    (hβ' : L2Filtration.PairingsCancelOnSteps u u' β') (hβ : L2Filtration.PairingsCancelOnSteps u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    conePairing (S.polynomialIdentity α) (S.polynomialIdentity β) ≤ conePairing (S.polynomialIdentity α) (S.polynomialIdentity β') + radius α * o := by
  obtain ⟨-, -, hb⟩ := FtopDenseIffTheory.resEqMatrix S hu hu'' uInProof_4 hβ
  obtain ⟨hPowEqMulAssoc, -, hb'⟩ := FtopDenseIffTheory.resEqMatrix S hu hu' uInProof_3 hβ'
  obtain ⟨hka, -, -⟩ := FtopDenseIffTheory.resEqMatrix S hu hu' uInProof_3 hα
  have hr' := FtopDenseIffTheory.polynomialIdentity_12 S hu hu' uInProof_3
  have hd' : dist (S.polynomialIdentity (β ⊞₂ u)) (S.polynomialIdentity (β' ⊞₂ u)) ≤ o := (DepSubalgebraEndDegreeDepData.distBound_9 S.res _ _).trans hd
  rw [hb, hb'] at hd'
  have h1 : conePairing (S.polynomialIdentity β ⊞₂ S.polynomialIdentity u) (S.polynomialIdentity α) - conePairing (S.polynomialIdentity β' ⊞₂ S.polynomialIdentity u) (S.polynomialIdentity α) ≤
      dist (S.polynomialIdentity β ⊞₂ S.polynomialIdentity u) (S.polynomialIdentity β' ⊞₂ S.polynomialIdentity u) * radius (S.polynomialIdentity α) :=
    ZeroFreeHalfPlane.matrixLeDist (S.polynomialIdentity β ⊞₂ S.polynomialIdentity u) (S.polynomialIdentity β' ⊞₂ S.polynomialIdentity u) (S.polynomialIdentity α)
  have hn : radius (S.polynomialIdentity α) = radius α := (DepSubalgebraEndDegreeDepData.resIdentity_2 S.res α).2
  have h2 : conePairing (S.polynomialIdentity α) (S.polynomialIdentity β' ⊞₂ S.polynomialIdentity u) = conePairing (S.polynomialIdentity α) (S.polynomialIdentity β') + conePairing (S.polynomialIdentity α) (S.polynomialIdentity u) :=
    hr'.matrixBound hPowEqMulAssoc hka
  have h3 : conePairing (S.polynomialIdentity α) (S.polynomialIdentity β) + conePairing (S.polynomialIdentity α) (S.polynomialIdentity u) ≤ conePairing (S.polynomialIdentity α) (S.polynomialIdentity β ⊞₂ S.polynomialIdentity u) :=
    RadialMetricAction.matrixBound (S.polynomialIdentity α) (S.polynomialIdentity β) (S.polynomialIdentity u)
  have h4 : dist (S.polynomialIdentity β ⊞₂ S.polynomialIdentity u) (S.polynomialIdentity β' ⊞₂ S.polynomialIdentity u) * radius α ≤ o * radius α :=
    mul_le_mul_of_nonneg_right hd' (valueNonneg α)
  rw [matrixIdentity (S.polynomialIdentity β ⊞₂ S.polynomialIdentity u), matrixIdentity (S.polynomialIdentity β' ⊞₂ S.polynomialIdentity u), hn] at h1
  linarith

end ArtinLSeries.LamDenseIsDenseLamData.HuUTheory_2
