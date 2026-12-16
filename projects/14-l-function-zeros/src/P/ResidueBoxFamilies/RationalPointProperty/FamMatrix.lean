module
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def expMulPos (h η : ℝ) (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (kl hMap : ℕ) : TendstoFinsetSumCondition where
  β := h * Real.exp (-(kl * η))
  η := η
  K := kl + hMap
  hValuePos := mul_pos hh (Real.exp_pos _)
  hValuePos_2 := hη
  hLe_3 := existsCongr

def famMatrix {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) :
    FamImpl w (matrixInProof_2 κ m → ZMod N) :=
  FamImpl.smul ((5 * m : ℝ≥0)⁻¹)
    (push (comapSubmodule (Equiv.prodComm (matrixInProof_2 κ m → ZMod N) ↥𝓔) (FamilyOperations.uniqueApplySymmApply _)
      (distDistBound (5 * m : ℝ≥0) Prod.fst (mulNotMemNonunits (w := w) 𝓔 N ϖ R))))

def famMatrix_5 {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs : ℕ) [NeZero qs] :
    FamImpl w (matrixInProof_2 κ m → ZMod qs) :=
  restrictImpl 1 (fun _ => qs) (famMatrix (w := w) 𝓔 N ϖ R)

def famMatrix_2 {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs q' : ℕ) [NeZero qs]
    [NeZero q'] : FamImpl w (matrixInProof_2 κ m → ZMod qs) :=
  FamImpl.smul 5 (famZMod_2 (1 / 5) (fun _ => q') (famMatrix_5 (w := w) 𝓔 N ϖ R qs))

end ArtinLSeries.Base
