import P.NumberFieldHouses.IntegralPointsAllDegrees.AllDegreesFormRange
import P.NumberFieldHouses.EffectiveCurveHeights.LogBound2

namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard

private theorem powBoundInProof_1461 (a N : ℕ) :
    1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N)) ≤ (a + N + 2) ^ 16 := by
  obtain ⟨M, hM⟩ : ∃ M, M = a + N + 2 := ⟨_, rfl⟩
  rw [← hM]
  have h2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hNM : N ≤ M := by omega
  have hN1 : N + 1 ≤ M := by omega
  have hN2 : N + 2 ≤ M := by omega
  have haM : a ≤ M := by omega
  have haN : a * N + 1 ≤ M * M := by nlinarith
  have hQ : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ M * M * (M * M) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
  have hP : N * (N + 2) ≤ M * M := Nat.mul_le_mul hNM hN2
  have hPowEqMulLeMul_10 : a * N ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul haM (Nat.pow_le_pow_left hNM 2)
  have h8Impl : 2 ^ 8 ≤ M ^ 8 := Nat.pow_le_pow_left h2 8
  have maxLeMaxRightMap : M ^ 3 ≤ M ^ 8 := Nat.pow_le_pow_right hM1 (by norm_num)
  calc 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N))
      ≤ 1 + 2 * (M * M ^ 2) + 2 * (M * M * (M * M * (M * M) ^ 2 + M)) := by
        have h1 := Nat.mul_le_mul hP (Nat.add_le_add hQ hNM)
        have h2 := Nat.mul_le_mul_left 2 h1
        have h3 := Nat.mul_le_mul_left 2 hPowEqMulLeMul_10
        linarith
    _ = 1 + 4 * M ^ 3 + 2 * M ^ 8 := by ring
    _ ≤ 7 * M ^ 8 := by
        have h1 : 1 ≤ M ^ 8 := Nat.one_le_pow _ _ hM1
        linarith
    _ ≤ M ^ 8 * M ^ 8 := Nat.mul_le_mul_right _ (by linarith)
    _ = M ^ 16 := by ring

private theorem eLePow_4 {a N D Q K Λ h x m e1 e2 E : ℝ} (hΛ : 0 ≤ Λ) (hAddNonneg_7 : 0 ≤ h + Λ) (hD0 : 0 ≤ D)
    (hDle : D ≤ a * N ^ 2) (inlInr : 0 ≤ N) (hQ1Impl : 1 ≤ Q) (hK : 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ K)
    (hx : x ≤ h + Λ) (hm : m ≤ Λ) (he1 : e1 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * 0)
    (he2Impl : e2 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * (h + Λ)) (hE : E ≤ x + m + e1 + e2) :
    E ≤ K * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) := by
  have hLogEqLogNonneg_3 : Real.log (D + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D + 1 by linarith)
    linarith
  have isHomogeneousTotalDegree_4 : D * (h + Λ) ≤ a * N ^ 2 * (h + Λ) := mul_le_mul_of_nonneg_right hDle hAddNonneg_7
  have hNN : 0 ≤ N * (N + 2) := by positivity
  have polynomialCondition_12 : N * (N + 2) ≤ N * (N + 2) * (Q + N) := le_mul_of_one_le_right hNN (by linarith)
  have haN : 0 ≤ a * N ^ 2 := hD0.trans hDle
  have hMulEqLtOfLtOfLe : (1 + 2 * (N * (N + 2))) * Λ ≤ K * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ
  have hBe : N * (N + 2) * (Q + (Λ + N)) = N * (N + 2) * (Q + N) + N * (N + 2) * Λ := by ring
  have hprodImpl : 0 ≤ a * N ^ 2 * (h + Λ) := mul_nonneg haN hAddNonneg_7
  rw [hBe] at he1 he2Impl
  linarith

theorem factorialInProof_125 : NumberFieldMvPolynomialCondition_68 factorialInProof_76 := by
  intro a N F _ _ G Λ h m₀ z hG hP
  have hΛ : 0 ≤ Λ := hG.nonneg
  have hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hG.size
  set D := N * (a * (N - 1)) with hD
  set R := mvPolynomialInProof_112 G (derivative G) with hR
  have hRh : R.IsHomogeneous D := mvPolynomialDerivative hG.form
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ N * (N + 2) * (Q + (Λ + N)) :=
    logLePow_83 hΛ hG.form hs
  have hFinrankBoundEqMvPolynomial : finrankBound (subringInProof_40 G) (derivative (subringInProof_40 G)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (normIdentityMvPolynomial _ _ _ G _ hG.form.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with hr2Impl
  have hR1Distinct : r1 ≠ 0 := by
    intro h0
    apply hG.lead
    rw [hFinrankBoundEqMvPolynomial]
    have := mvPolynomialIdentity_272 (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h0, map_zero, map_one] at this
    exact this.symm
  have hR2Distinct : r2 ≠ 0 := by
    intro h0
    apply hP.off
    rw [hFinrankBoundEqMvPolynomial]
    have := mvPolynomialIdentity_272 (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← hr2Impl, h0, map_zero] at this
    exact this.symm
  refine ⟨z 0 * m₀ * r1 * r2, mul_ne_zero (mul_ne_zero (mul_ne_zero hP.ne.2 hP.ne.1) hR1Distinct) hR2Distinct, ?_, ?_⟩
  ·
    have hz0Impl : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 0
      rw [show wt a 0 = 1 from rfl, one_mul] at this
      exact this
    have hz2 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 2
      rw [show wt a 2 = 1 from rfl, one_mul] at this
      exact this
    have hm : Real.log (max 1 (house ((m₀ : 𝓞 F) : F))) ≤ Λ := hP.castNonnegDivNonneg
    have hAddNonneg_7 : 0 ≤ h + Λ := (Real.log_nonneg (le_max_left _ _)).trans hz0Impl
    have h01Impl : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 0 := by
      intro i
      fin_cases i
      · show Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0
        rw [houseEqZero_2, max_eq_left zero_le_one, Real.log_one]
      · show Real.log (max 1 (house ((1 : 𝓞 F) : F))) ≤ 0
        rw [max_eq_left houseLeOne_2, Real.log_one]
    have hxz : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ h + Λ := by
      intro i
      fin_cases i
      · exact hz0Impl
      · exact hz2
    have f1 : Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤ _ := logBound_425 hRh hB ![0, 1] h01Impl
    have f2 : Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤ _ :=
      logBound_425 hRh hB ![z 0, z 2] hxz
    have k1Impl := logBound_383 (z 0 * m₀ * r1) r2
    have k2Impl := logBound_383 (z 0 * m₀) r1
    have k3 := logBound_383 (z 0) m₀
    have hDle : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hK : (1 : ℝ) + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ (factorialInProof_76 a N : ℝ) := by
      have := powBoundInProof_1461 a N
      rw [hQ, show factorialInProof_76 a N = (a + N + 2) ^ 16 from rfl]
      exact_mod_cast this
    have hQ1Impl : (1 : ℝ) ≤ Q := by
      rw [hQ]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    show Real.log (max 1 (house ((z 0 * m₀ * r1 * r2 : 𝓞 F) : F))) ≤ _
    exact eLePow_4 hΛ hAddNonneg_7 (Nat.cast_nonneg D) hDle (Nat.cast_nonneg N) hQ1Impl hK hz0Impl hm f1 f2
      (by linarith)
  · intro p _ σ hu
    have : Nontrivial (WittVectorSubfieldCarrier p) := (isReducedIdeal : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p).domain_nontrivial
    rw [map_mul, map_mul, map_mul] at hu
    have u4 := isUnit_of_mul_isUnit_right hu
    have wittVector := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have primrecGtUnpair := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have u1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have hNeInProof : ∀ u : 𝓞 F, IsUnit (σ u) → isReducedIdeal (σ u) ≠ 0 := fun u hu' => (hu'.map isReducedIdeal).ne_zero
    have hred : finrankBound (subringSubfield σ G) (derivative (subringSubfield σ G)) = MvPolynomial.map (isReducedIdeal.comp σ) R := by
      have he : subringSubfield σ G = G.map (MvPolynomial.map (isReducedIdeal.comp σ)) := by
        rw [subringSubfield, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (normIdentityMvPolynomial _ _ _ G _ hG.form.monic).symm
    refine ⟨mvPolynomialInProof_544 hG.form σ, ?_, ?_, hNeInProof _ u1, hNeInProof _ primrecGtUnpair⟩
    · rw [hred]
      have := mvPolynomialIdentity_272 (isReducedIdeal.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact hNeInProof r1 wittVector
    · rw [hred]
      intro h0
      exact hNeInProof r2 u4 ((mvPolynomialIdentity_272 (isReducedIdeal.comp σ) R (z 0) (z 2)).trans h0)

end Arithmetic.AllDegreesForm
