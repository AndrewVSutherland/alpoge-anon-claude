module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem coefficientNormLeTrans (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.AtTopMeasureCondition sc Q a)
    (ζ ζ' : NeZeroFamZModCellData w sc q a) : CondSuccCondition ζ.toFamImpl ζ'.toFamImpl (2 / sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hrtImpl : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.sq_sqrt (le_trans zero_le_one coefficientNormInProof)
    have hs0 := Real.sqrt_nonneg sc.T
    nlinarith
  have hLogLePow_19 : Real.log Q ≤ sc.T / 2 := hLogLePow_11.trans hrtImpl
  intro X hX
  obtain ⟨B, hBuImpl, hBX⟩ := ResidueGeometry.isRatLeSqrt (ZMod Q) hX.1
  have hIndepIffIdentity_6 : IsUniformLocal (pairVariables B X) := indepIff.2 ⟨hBuImpl, hX, hBX⟩
  have h1 := ζ.cell Q hQ hLogLePow_19 _J B X hIndepIffIdentity_6
  have h2 := ζ'.cell Q hQ hLogLePow_19 _J B X hIndepIffIdentity_6
  have hm : (ζ.Y X).firstMoment = 0 := ζ.mean X hX
  have hm' : (ζ'.Y X).firstMoment = 0 := ζ'.mean X hX
  have hmm : (ζ.Y X ⊞₂ ζ'.Y X).firstMoment = 0 := by rw [L2Filtration.addIdentity, hm, hm', add_zero]
  have hc := ArtinLSeries.MatrixDimDimData.distIdentity_73 w.A.toGaussianGeometry hX.1 hBuImpl.1 hBX.symm (matrixCondition_2 (A := w.A) hm)
    (matrixCondition_2 (A := w.A) hm') (matrixCondition_2 (A := w.A) hmm) (ζ.fix X hX) (ζ'.fix X hX) 1
  simp only [one_smul] at hc
  show dist (ζ.Y X) (ζ'.Y X) ≤ 2 / sc.T
  rw [← hc]
  calc dist (ζ.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B) (ζ'.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B)
      ≤ dist (ζ.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B) (_J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) +
        dist (_J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B) (ζ'.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B) :=
        dist_triangle _ _ _
    _ ≤ 1 / sc.T + 1 / sc.T := add_le_add (by rw [dist_comm]; exact h1) h2
    _ = 2 / sc.T := by ring

end ArtinLSeries.ResidueFamilyEstimates
