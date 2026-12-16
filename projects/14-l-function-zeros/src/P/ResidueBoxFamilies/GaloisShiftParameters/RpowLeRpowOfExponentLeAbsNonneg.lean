module

public import P.ResidueBoxFamilies.GaloisShiftParameters.GalLeLogb
public import P.ResidueBoxFamilies.GaloisShiftParameters.GalLePow

@[expose] public section

open scoped NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.FlatCondition

open ArtinLSeries ArtinLSeries.GaloisConjugateShifts ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rootInProof (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (hLe_68 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W : ℝ, ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ sqrtInProof_29 : ℝ, x ^ 2 ≤ sqrtInProof_29 →
    sqrtInProof_29 ≤ 2 * x ^ 2 + comapIffValuation_2 w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      0 ≤ h * W * sqrtInProof_29 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ∧
      h * W * sqrtInProof_29 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ≤ h ^ 2 * x ^ (100 * c₀) ∧
      rangeInclusionLog (Fintype.card (L ≃ₐ[ℚ] L)) n (bMembership N n M)
          (h * W * sqrtInProof_29 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
            (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
          (x ^ c₀) h ν (intermediateFieldAdjoin_9 w₀ ϖ) eL + galInProof_2 A x * (x ^ c₀) ^ 46 ≤ h ^ 2 * x ^ (100 * c₀) ∧
      (2 : ℝ) ^ galInProof_2 A x / (64 * n) *
          (rangeInclusionLog (Fintype.card (L ≃ₐ[ℚ] L)) n (bMembership N n M)
            (h * W * sqrtInProof_29 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (intermediateFieldAdjoin_9 w₀ ϖ) eL + galInProof_2 A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀) := by
  classical
  set d : ℕ := Fintype.card (L ≃ₐ[ℚ] L) with hSubEqD
  have hd1Impl : (1 : ℝ) ≤ d := by
    have : 0 < d := Fintype.card_pos
    exact_mod_cast this
  set Cc := intermediateFieldAdjoin_9 w₀ ϖ with hCc
  set comapValuation := comapIffValuation_2 w₀ ϖ with comapValuation_4
  have hCircleMapNeCircleMapNeCenter : 0 ≤ comapValuation := by
    have : 0 ≤ Real.log (max (intermediateFieldAdjoin_6 w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    simp only [comapValuation_4, comapIffValuation_2]
    linarith
  set E1Impl : ℝ := 3 + comapValuation + |C| + δ with hE1
  set E2 : ℝ := 3000 * d * E1Impl + |Cc| * (4000 * d + 50) + 2 * |Cc| + 3 + (4 * A + 25) with hE2Impl
  set B : ℝ := |C| / (25 * c₁ ^ 2) with hB
  have hUnfoldIdentity_9 : 0 ≤ E1Impl := by positivity
  have hSqrt : E1Impl ≤ E2 := by
    have : E1Impl ≤ 3000 * d * E1Impl := le_mul_of_one_le_left hUnfoldIdentity_9 (by linarith)
    have := abs_nonneg Cc
    have : 0 ≤ |Cc| * (4000 * d + 50) := by positivity
    linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (max 32 E2) ((B + 1) ^ 5), ?_⟩
  intro x hx n hn1 hnx N M hN hM hK W hW1Impl hW2Impl h hh1Impl hSumMemRange_2 sqrtInProof_29 hSubalgebraIdentity_13 hLogIdentity_36 ν realInProof_32 hν eL hELNonneg hELLeOne
  have hx32 : 32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hLeTransIdentity_177 : E2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxB : (B + 1) ^ 5 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hK1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  have hPadicValIntIdentity : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hPowEqBy_765 : (n : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    have e : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [← e]
    exact hnx
  have hSqrtIdentity_3 : (n : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  have hKP : ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| :=
    le_trans hK (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self aQ))
  have hP1 : 1 ≤ x ^ |aQ| := Real.one_le_rpow hx1 (abs_nonneg _)
  have hPowIdentity_692 : x ^ |aQ| * x ^ 7 ≤ x ^ c₀ :=
    powBoundInProof_557 hx1 (by linarith [abs_nonneg aQ])
  have hxS : x ≤ x ^ c₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ] : (1 : ℝ) ≤ c₀)
    rwa [Real.rpow_one] at this
  have hS1 : 1 ≤ x ^ c₀ := by linarith
  have listHeightLog : 0 ≤ h := by linarith
  rw [powIdentity_217 hx0.le]
  set S : ℝ := x ^ c₀ with hSdef
  set P : ℝ := x ^ |aQ| with hPdef
  set K : ℝ := ((N * n * M : ℕ) : ℝ) with hLogIdentity_4
  have hPowEqPowLePowRight_9 : S ^ 50 ≤ h := hSumMemRange_2
  set δ' : ℝ := δ / (1000 * d) with hLe_2
  have hValueNonneg_5 : 0 ≤ δ' := by positivity
  have hMinLeRightIdentity_4 : δ' ≤ δ := div_le_self hδ.le (by linarith)
  have key : |C| * (n : ℝ) ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have h1 := powBoundInProof_793 hx1 hB0 (by linarith) hPowEqBy_765 hxB
    have hc : 0 < 25 * c₁ ^ 2 := by positivity
    have e : |C| = 25 * c₁ ^ 2 * B := by
      simp only [hB]
      field_simp
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc.le
  have hPolynomialGtAlgebraMap : 0 ≤ W := by
    have : 0 ≤ K * (c₁ ^ 2 * n / (4 * β₀)) := by positivity
    linarith
  have hLqNonneg : 0 ≤ sqrtInProof_29 := le_trans (by positivity) hSubalgebraIdentity_13
  have hValueNonneg_127 := logNonneg_45 (by linarith) listHeightLog hPadicValIntIdentity hx1 hβ₀ hLe_68 hW1Impl hSubalgebraIdentity_13 hValueNonneg_5 key
  have hRpowLeRpowOfExponentLe_6 := logLeComapValuation (C := C) (by linarith) hKP listHeightLog hPadicValIntIdentity hSqrtIdentity_3 hPolynomialGtAlgebraMap hW2Impl hLqNonneg hLogIdentity_36 hCircleMapNeCircleMapNeCenter hValueNonneg_5 hMinLeRightIdentity_4
  obtain ⟨ha0, ha1Impl, hPBound_8⟩ := bMembershipPos hK1
  have hY := galLePow_3 (Cc := Cc) (A := A) (eL := eL) hd1Impl hPadicValIntIdentity hSqrtIdentity_3 hx1 hxS hPowIdentity_692 hP1 ha0 ha1Impl
    (le_trans hPBound_8 hKP) hValueNonneg_127 hRpowLeRpowOfExponentLe_6 hUnfoldIdentity_9 hh1Impl realInProof_32 hν hELNonneg hELLeOne hA hLeTransIdentity_177
  have hfin : h * S ^ 50 ≤ h ^ 2 * S ^ 100 := by
    have l1 : h * S ^ 50 ≤ h * S ^ 150 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) listHeightLog
    have e : h * S ^ 150 = (h * S ^ 100) * S ^ 50 := by ring
    have l2Impl : (h * S ^ 100) * S ^ 50 ≤ (h * S ^ 100) * h := mul_le_mul_of_nonneg_left hPowEqPowLePowRight_9 (by positivity)
    have e2 : (h * S ^ 100) * h = h ^ 2 * S ^ 100 := by ring
    linarith
  have hPowEqBy_295 : h * S ^ 48 ≤ h * S ^ 50 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) listHeightLog
  refine ⟨hValueNonneg_127, ?_, by linarith, ?_⟩
  · have l1 : h * (P * x ^ 4) * E1Impl ≤ h * S * S := by
      have hPowIdentity_258 : P * x ^ 4 ≤ S :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by norm_num)) (by linarith)) hPowIdentity_692
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPowIdentity_258 listHeightLog) (le_trans hSqrt (le_trans hLeTransIdentity_177 hxS)) hUnfoldIdentity_9
        (by positivity)
    have l2Impl : h * S * S ≤ h * S ^ 50 := by
      have e : h * S * S = h * S ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) listHeightLog
    linarith
  · set Y := rangeInclusionLog d n (bMembership N n M) (h * W * sqrtInProof_29 + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x))
      S h ν Cc eL + galInProof_2 A x * S ^ 46 with hAlgebraMapEqAeval
    have pairIdentity : 0 ≤ (2 : ℝ) ^ galInProof_2 A x / (64 * n) := by positivity
    have f1 : (2 : ℝ) ^ galInProof_2 A x / (64 * n) ≤ S ^ 2 :=
      galLePow_2 hA hx1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ]))
        (by linarith) hPadicValIntIdentity
    rcases le_total Y 0 with hY0Impl | hY0Impl
    · have l1 : (2 : ℝ) ^ galInProof_2 A x / (64 * n) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos pairIdentity hY0Impl
      have l2Impl : 0 ≤ h ^ 2 * S ^ 100 := by positivity
      linarith
    · have l1 : (2 : ℝ) ^ galInProof_2 A x / (64 * n) * Y ≤ S ^ 2 * (h * S ^ 48) :=
        mul_le_mul f1 hY hY0Impl (by positivity)
      have e : S ^ 2 * (h * S ^ 48) = h * S ^ 50 := by ring
      linarith

end ArtinLSeries.GaloisConjugateShifts.FlatCondition
