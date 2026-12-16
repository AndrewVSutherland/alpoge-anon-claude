module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.Split
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.MvPolynomial
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.SupportedResultant

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

theorem constantCoeffEqZero_3 (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, LocSubmoduleCondition_2 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolynomialCondition w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolynomialCondition w D H ∧
        ∀ τ, ConstVarSaturationData rk τ → TopComapBoundConstData T τ → SupportFinsuppCondition w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, ?_⟩
    intro σ α k _ _ w rk T _ P N s hP hl _ hs _
    refine ⟨1, one_ne_zero, by rw [← C_1]; exact PolynomialCondition.C 0 1, fun τ _ _ hgeImpl => ?_⟩
    simp only [Nat.not_lt_zero, Set.ofPred_false, supported_empty] at hl
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hl
    rw [AlgHom.commutes, algebraMap_eq] at hgeImpl
    have := hgeImpl 0 (by simpa using hP)
    simp at this
    omega
  | succ l ih =>
    obtain ⟨D₁, hPowBound_73⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D₁, ?_⟩
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H₀, U, P₁, r, memSpanPair, hOfPredFalse, rfl, hU, hsq⟩ := split w hP hN hs hM
    have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP
    have hN₁ : PolynomialCondition w N P₁ := hN.actionInProof hP (dvd_mul_left P₁ U)
    have hl₁ := qMemSupported hl hP (dvd_mul_left P₁ U)
    obtain ⟨Q, hPQ, polynomialCondition_12, hQl, hQ⟩ := evalEqZero_13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      fun F a hF ha => by have := hsq F a hF ha; omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      hM.trans (by rw [mul_assoc, mul_left_comm]; exact Nat.mul_le_mul_left M (by omega))
    obtain ⟨R, N', s', hR, lastInProof_6, commuteInProof_56, hs', hN', hLamBound_7⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polynomialCondition_12 (by omega) hM'
    obtain ⟨H₁, hH₁, hHsHN_2, hHsHN⟩ := hPowBound_73 hT R N' s' hR lastInProof_6 commuteInProof_56 hs' hN'
    refine ⟨H₀ * H₁, mul_ne_zero memSpanPair hH₁, hOfPredFalse.mul hHsHN_2, fun τ hτ hc hgeImpl => ?_⟩
    rw [map_mul, map_mul]
    by_cases h0 : constantCoeff (τ H₀) = 0
    · rw [h0, zero_mul]
    have hd := map_dvd constantCoeff (map_dvd τ hU)
    rw [map_pow, map_pow] at hd
    have hMapMulIdentity_8 := SupportFinsuppCondition.aInProof (by rwa [map_mul] at hgeImpl) fun h => h0 <|
      eq_zero_of_pow_eq_zero (by rwa [h, zero_dvd_iff] at hd)
    rw [hHsHN τ hτ hc (hLamBound_7 τ hτ (hMapMulIdentity_8.mono (Nat.sub_le _ _)) (hQ τ hc s hMapMulIdentity_8)), mul_zero]
end WittVectorDegrees
