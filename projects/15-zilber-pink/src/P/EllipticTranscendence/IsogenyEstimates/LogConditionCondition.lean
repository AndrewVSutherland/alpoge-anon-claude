import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldWeierstrassCurveCondition
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.PeriodPairIsElliptic
import P.EllipticTranscendence.PeriodLattices.PeriodPairLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.AbsLogHeightAbsMulHeightTheory

noncomputable section

def NumberFieldWeierstrassCurveCondition_99 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), SubmonoidEndWeierstrassCurve W l → AddOrderOfAlgebraicClosureCondition W N → 1 ≤ N →
      ∃ (ι : AlgebraicClosure K →+* ℂ) (Λ : PeriodPairMatrixPrimData (ι l)), Λ.N = N ∧
        ∃ (K1 : Type) (_ : Field K1) (_ : NumberField K1) (complexInProof_18 : K1 →+* ℂ) (l1 : K1)
          (r : Fin 3 → K1), complexInProof_18 l1 = ι l ∧
          Λ.traceEqZero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (complexInProof_18 (r i))) ∧
          Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K

def CharZeroAffineHeightCondition_2 : Prop :=
  ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (φ : F →+* E) (x : F),
    affineHeightImpl (φ x) = affineHeightImpl x

def NumberFieldPolynomialCondition_16 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.traceEqZero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
      Height.logHeight (periodPair l1 r) / (Module.finrank ℚ K1 : ℝ) ≤
        3 * affineHeightImpl l1 + 13 * Real.log (Λ.N : ℝ) + 143 / 10

def HceilCondition : Prop := NumberFieldPolynomialCondition_2 → ValuationConditionDifferentiableOn → U.NumberFieldWeierstrassCurveCondition_18 → NumberFieldWeierstrassCurveCondition_99 → CharZeroAffineHeightCondition_2 → NumberFieldPolynomialCondition_16 → NumberFieldWeierstrassCurveCondition_107

def LogConditionCondition_12 : Prop := MatrixTranslateIsSymmPhaseCases → NumberFieldWeierstrassCurveCondition_107 → NumberFieldWeierstrassCurveCondition_17 → LogCondition_24 → IsEllipticCondition

def LogConditionCondition_13 : Prop :=
  NumberFieldPolynomialCondition_2 → ValuationConditionDifferentiableOn → U.NumberFieldWeierstrassCurveCondition_18 → NumberFieldWeierstrassCurveCondition_99 → CharZeroAffineHeightCondition_2 → NumberFieldPolynomialCondition_16 → MatrixTranslateIsSymmPhaseCases → NumberFieldWeierstrassCurveCondition_17 → LogCondition_24 → IsEllipticCondition

open IntermediateField in
theorem affineHeightNonneg_3 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ affineHeightImpl x := by
  unfold affineHeightImpl NumberField.absLogHeight₁ NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.log_nonneg (Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity))
  · simp

theorem logStrictBound_3 : (1 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem eqZeroOrPosZeroLe_4 : HceilCondition := by
  intro hceilInProof_2 conjInProof_22 naturalInProof_47 hOneEqBy hAffineHeightIdentity_2 hHt K _ _ W _ N l hValueNeZero_21 hcmImpl hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, hMulEqMulNonneg_10, K1, _, _, complexInProof_18, l1, r, hl1Impl, hg, hd1Impl⟩ := hOneEqBy K W N l hValueNeZero_21 hst hN
  have hHiLeMul : affineHeightImpl l1 = affineHeightImpl l := by
    rw [← hAffineHeightIdentity_2 K1 ℂ complexInProof_18 l1, hl1Impl, hAffineHeightIdentity_2 _ ℂ ι l]
  have hnn : 0 ≤ affineHeightImpl l := affineHeightNonneg_3 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have hFinrankIdentity_9 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd1Impl
  have realInProof_33 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLogBound_38 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg realInProof_33
  have hLogIdentity_127 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have h6Impl := logStrictBound_3
  have hH : 26 ≤ 3 * affineHeightImpl l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [hLogIdentity_127]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * affineHeightImpl l + 26 * Real.log (6 * (N : ℝ))) ≤
      (logInProof_39 (Module.finrank ℚ K) (affineHeightImpl l) N : ℝ) := Nat.le_ceil _
  have listHeightLog : canonicalHeights_2 l1 Λ.N = 3 * affineHeightImpl l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [canonicalHeights_2, hHiLeMul, hMulEqMulNonneg_10]
  generalize hℓ : logInProof_39 (Module.finrank ℚ K) (affineHeightImpl l) N = ℓ at hceil ⊢
  have hHceil : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have hLe_16 : 46000 ≤ ℓ := by exact_mod_cast hHceil
  have hPowEqLeTrans_2 : 1000 * (Module.finrank ℚ K1 : ℝ) * canonicalHeights_2 l1 Λ.N ≤ ℓ := by
    rw [listHeightLog]; nlinarith
  have hFinrankIdentity : Height.logHeight (periodPair l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ canonicalHeights_2 l1 Λ.N := by
    have := hHt (ι l) Λ K1 complexInProof_18 l1 r hl1Impl hg
    rw [listHeightLog]; rw [hMulEqMulNonneg_10, hHiLeMul] at this
    rw [hLogIdentity_127]; linarith
  obtain ⟨F, hF0, coreInProof_96, iteratedDerivInProof_2⟩ := hceilInProof_2 (ι l) Λ ℓ K1 complexInProof_18 l1 r hl1Impl hg hFinrankIdentity hPowEqLeTrans_2 hLe_16
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have hValueEqZero_36 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have hMvPolynomialEqBy_2 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < endInProof_3 ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (coreInProof_96 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have hLogBound_36 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra hNeInProof
    exact hcmImpl (naturalInProof_47 K W l hValueNeZero_21 ι Λ.L1 Λ.sInfExp β hβ fun n hn => hNeInProof ⟨n, hn⟩)
  have hZImpl := conjInProof_22 (ι l) Λ (endInProof_3 ℓ) (periodPair_4 ℓ) (powStrictBound_7 ℓ (by omega)) _ hValueEqZero_36 hMvPolynomialEqBy_2 iteratedDerivInProof_2 hLogBound_36
  rw [hMulEqMulNonneg_10] at hZImpl
  exact hZImpl.trans (sizeLePow ℓ (by omega))

theorem hceilInProof : LogConditionCondition_12 := fun hS hI hL hB => hS hI hL hB

theorem hbasisApply_2 : LogConditionCondition_13 := fun hA hZImpl hU hL hH hR hS hAlgebraMapIdentity_8 hbasisApply =>
  hceilInProof hS (eqZeroOrPosZeroLe_4 hA hZImpl hU hL hH hR) hAlgebraMapIdentity_8 hbasisApply

end

end IsogenyEstimates.TranscendenceMethod.AbsLogHeightAbsMulHeightTheory
