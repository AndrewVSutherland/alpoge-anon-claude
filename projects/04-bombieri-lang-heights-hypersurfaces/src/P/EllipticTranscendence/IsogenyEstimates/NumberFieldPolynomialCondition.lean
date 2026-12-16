import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.PeriodPairIsElliptic
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth6
import P.EllipticTranscendence.MultiplicityEstimates.HmonoIdealKeyLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod

noncomputable section

def NumberFieldPolynomialCondition_27 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.traceEqZero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (periodPair l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ canonicalHeights_2 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * canonicalHeights_2 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * endInProof_3 ℓ) ^ 6 ∧ Λ.N ≤ ℓ ^ 90

def NumberFieldPolynomialCondition_34 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.traceEqZero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (periodPair l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ canonicalHeights_2 l1 Λ.N →
    46000 ≤ logInProof_39 (Module.finrank ℚ K1) (affineHeightImpl l1) Λ.N →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * endInProof_3 (logInProof_39 (Module.finrank ℚ K1) (affineHeightImpl l1) Λ.N)) ^ 6 ∧
        Λ.N ≤ logInProof_39 (Module.finrank ℚ K1) (affineHeightImpl l1) Λ.N ^ 90

namespace DegreesMapOfInjectiveDegreeOfDefTheory

theorem mvPolynomialDistinct_25 (F : MvPolynomial (Fin 4) ℤ) (D : ℕ) (hF : F ≠ 0)
    (hD : ∀ i, F.degreeOf i < D) :
    MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 ∧
      ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < D := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨?_, fun i => ?_⟩
  · intro h0Impl
    apply hF
    apply MvPolynomial.map_injective _ hinj
    rw [h0Impl, map_zero]
  · classical
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinj,
      ← MvPolynomial.degreeOf_def]
    exact hD i

end DegreesMapOfInjectiveDegreeOfDefTheory

theorem degreeOfDef : NumberFieldPolynomialCondition_27 := by
  intro l Λ ℓ K1 _ _ ι l1 r hι hg hh hLogEqLeTrans hLe_53 hβ
  obtain ⟨F, hF0, finiteDimensionalInProof_43, iteratedDerivInProof_2⟩ := maxSynthPendingDepthInProof_3 l Λ ℓ K1 ι l1 r hι hg hh hLogEqLeTrans hLe_53
  obtain ⟨hG0Impl, differentiableAtInProof_33⟩ := DegreesMapOfInjectiveDegreeOfDefTheory.mvPolynomialDistinct_25 F (endInProof_3 ℓ) hF0 finiteDimensionalInProof_43
  have h1 : Λ.N ≤ (144 * endInProof_3 ℓ) ^ 6 :=
    hmonoIdealKeyLattice l Λ (endInProof_3 ℓ) (periodPair_4 ℓ) (powStrictBound_7 ℓ (by omega)) _ hG0Impl differentiableAtInProof_33 iteratedDerivInProof_2 hβ
  exact ⟨h1, h1.trans (sizeLePow ℓ (by omega))⟩

theorem finrankCastNonneg_2 : NumberFieldPolynomialCondition_34 := by
  intro l Λ K1 _ _ ι l1 r hι hg hh hLe_53 hβ
  refine degreeOfDef l Λ _ K1 ι l1 r hι hg hh ?_ hLe_53 hβ
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := Nat.cast_nonneg _
  have hc : 36000 * (Module.finrank ℚ K1 : ℝ) * canonicalHeights_2 l1 Λ.N ≤
      (logInProof_39 (Module.finrank ℚ K1) (affineHeightImpl l1) Λ.N : ℝ) := Nat.le_ceil _
  rcases le_total 0 (canonicalHeights_2 l1 Λ.N) with hp | hn
  · nlinarith [mul_nonneg hd hp]
  · have : (Module.finrank ℚ K1 : ℝ) * canonicalHeights_2 l1 Λ.N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hn
    have hz : (0 : ℝ) ≤ (logInProof_39 (Module.finrank ℚ K1) (affineHeightImpl l1) Λ.N : ℝ) := Nat.cast_nonneg _
    nlinarith

end

end IsogenyEstimates.TranscendenceMethod
