module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxProfiles.ShiftedFamilyCores.RationalPointArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem rationalPointFam {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (c ρ₀ : ℝ≥0) (hc : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α)) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) (differentiableOnEqExp : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    FamilyOperations.RationalPointInProof (FamImpl.smul c (evalIdentity_2 Q' v ρ₀ (famZMod ρ₀ J))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := by
  have hScIdentity_6 := hscImpl
  obtain ⟨hPowEqBy, -, -⟩ := hScIdentity_6
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with hGdef
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hXIdentity_2
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have hk0Impl : 0 ≤ k := Real.rpow_nonneg hT0Impl.le _
  have ncardInProof_5 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hTBound_2 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hMulEqMulLeMul : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) hPowEqBy (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear hPowEqBy
  have hk1Impl : 1 ≤ k := le_trans (by norm_num) hMulEqMulLeMul
  have hIndepGt : sc.T ≤ G := sc.maxBound
  have hPowEqPowLePowRight_128 : k ^ 20 ≤ sc.T := by rw [ncardInProof_5]; exact pow_le_pow_right₀ hk1Impl (by norm_num)
  have hKBound_7 : k ^ 20 ≤ G := hPowEqPowLePowRight_128.trans hIndepGt
  have hPowEqPowLePowRight_209 : k ^ 10 ≤ G := (pow_le_pow_right₀ hk1Impl (by norm_num)).trans hKBound_7
  have hKMembership_2 : k ≤ G := (le_self_pow₀ hk1Impl (by norm_num)).trans hKBound_7
  have hG1Impl : 1 ≤ G := hk1Impl.trans hKMembership_2
  have hG0Impl : 0 < G := by linarith
  have hPowEqMulPow : (10 : ℝ) ^ 100 ≤ G := by
    have := pow_le_pow_left₀ (by norm_num) hMulEqMulLeMul 20
    rw [← pow_mul] at this
    exact this.trans hKBound_7
  have hG2Impl : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hc0 : (0 : ℝ) ≤ c := c.2
  have kInProof : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hTotalDegreeLePow : (c : ℝ) ≤ k := by linarith
  have hrk : (r : ℝ) + ρ₀ ≤ k := by linarith
  have hY := ArtinLSeries.ExistsInfinitePrimesHinnerTheory.rationalPointArtinLSeries hscImpl ρ₀ hrk J hnm
  rw [hTBound_2] at hY
  obtain ⟨ω, hω⟩ := ArtinLSeries.ExistsInfinitePrimesHinnerTheory.lBound_5 ((G ^ 18) ^ 140)
  have hCardLeR : ElimBoundHRData (G ^ 18) (G ^ 2) (1 / G ^ 2) :=
    { hPowLeS := by linarith [le_self_pow₀ hG1Impl (by norm_num : (18 : ℕ) ≠ 0)]
      hPowBound_6 := by  linarith
      hSBound := pow_le_pow_right₀ hG1Impl (by norm_num)
      hPowLeS_2 := by  rw [← pow_mul]; exact pow_le_pow_right₀ hG1Impl (by norm_num)
      hLe_9 := le_rfl
      hOneBound := (div_le_one (by positivity)).2 (one_le_pow₀ hG1Impl)
      elimBound := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ k ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), k := Finset.sum_le_sum fun α _ => differentiableOnEqExp α
      _ = N * k := by simp [Finset.sum_const, Finset.card_univ, hXIdentity_2]
      _ ≤ k * k := mul_le_mul_of_nonneg_right hnm hk0Impl
      _ = k ^ 2 := by ring
  have hLogLeS_2 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos hG0Impl]
  have hL : Real.log (k / (1 / G ^ 2)) ≤ 3 * G := by
    have h1 : k / (1 / G ^ 2) ≤ G ^ 3 := by
      rw [div_div_eq_mul_div, div_one, show G ^ 3 = G ^ 2 * G by ring, mul_comm]
      exact mul_le_mul_of_nonneg_left hKMembership_2 (by positivity)
    calc Real.log (k / (1 / G ^ 2)) ≤ Real.log (G ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * G := by linarith
  have hLogEqBy_261 : Real.log (G ^ 18) ≤ 18 * G := by
    rw [Real.log_pow]; push_cast; linarith
  have hLogEqLogNonneg_135 : 0 ≤ Real.log (G ^ 18) := Real.log_nonneg (one_le_pow₀ hG1Impl)
  have hA : 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 160 * k ^ 2 * G := by
    have h1 : (r : ℝ) + ρ₀ + 1 ≤ 2 * k := by linarith
    have h2 : 1 + Real.log (k / (1 / G ^ 2)) ≤ 4 * G := by linarith
    calc 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 20 * (2 * k) * k * (4 * G) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hk0Impl) h2
          · linarith [Real.log_nonneg (show (1 : ℝ) ≤ k / (1 / G ^ 2) by
              rw [div_div_eq_mul_div, div_one]; exact one_le_mul_of_one_le_of_one_le hk1Impl (one_le_pow₀ hG1Impl))]
          · positivity
      _ = 160 * k ^ 2 * G := by ring
  have hk2Impl : k ^ 2 * G ≤ k ^ 10 * G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1Impl (by norm_num)) hG0Impl.le
  have hkkImpl : k ≤ k ^ 10 * G := by
    have := mul_le_mul (le_self_pow₀ hk1Impl (by norm_num : (10 : ℕ) ≠ 0)) hG1Impl zero_le_one (by positivity)
    linarith
  have hR1 : k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2 ≤
      200 * k ^ 10 * G := by
    nlinarith
  have hPowEqLeTrans_8 : 200 * k ^ 10 * G ≤ G ^ 2 := by
    have h1 : 200 * k ^ 10 ≤ k ^ 11 := by
      rw [show k ^ 11 = k * k ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hk0Impl 10)
    have h2 : k ^ 11 ≤ G := (pow_le_pow_right₀ hk1Impl (by norm_num)).trans hKBound_7
    calc 200 * k ^ 10 * G ≤ G * G := mul_le_mul_of_nonneg_right (h1.trans h2) hG0Impl.le
      _ = G ^ 2 := by ring
  have hMulEqBy_248 : 3 * k ≤ G := by
    have : 3 * k ≤ k * k := mul_le_mul_of_nonneg_right (by linarith) hk0Impl
    have h2 : k * k ≤ G := by rw [← pow_two]; exact (pow_le_pow_right₀ hk1Impl (by norm_num)).trans hKBound_7
    linarith
  have hAddIdentity_228 : (r : ℝ) + 2 ≤ G := by linarith
  have hD2Impl : ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ 18 * G ^ 14 := by
    calc ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G * (G ^ 2) ^ 6 * (18 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hAddIdentity_228 (by positivity)) hLogEqBy_261 hLogEqLogNonneg_135 (by positivity)
      _ = 18 * G ^ 14 := by ring
  have hD0 : k ^ 10 * G ^ 2 ≤ G ^ 14 := by
    calc k ^ 10 * G ^ 2 ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_209 (by positivity)
      _ = G ^ 3 := by ring
      _ ≤ G ^ 14 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have subgroupInProof_13 : (19 : ℝ) * 10 ^ 9 ≤ G ^ 4 := by
    have := le_self_pow₀ hG1Impl (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hD : k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 18 / 10 ^ 9 := by
    have h1 : 19 * G ^ 14 * 10 ^ 9 ≤ G ^ 18 := by
      calc 19 * G ^ 14 * 10 ^ 9 = (19 * 10 ^ 9) * G ^ 14 := by ring
        _ ≤ G ^ 4 * G ^ 14 := mul_le_mul_of_nonneg_right subgroupInProof_13 (by positivity)
        _ = G ^ 18 := by ring
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hE := logLeSqrt (q' := Q') hCardLeR v ρ₀ (hrk.trans (hKMembership_2.trans hG2Impl)) (σ := k) hk1Impl (hKMembership_2.trans hG2Impl) hH
    (hR1.trans hPowEqLeTrans_8) hD hY
  have rangeConst : (c : ℝ) ≤ G ^ 2 := hTotalDegreeLePow.trans (hKMembership_2.trans hG2Impl)
  have hM := rationalPointSmul hCardLeR c rangeConst (hR1.trans hPowEqLeTrans_8) hD hE
  refine rationalPoint hM ?_ ?_ ?_
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2) ≤
        k * (200 * k ^ 10 * G) :=
      (mul_le_mul_of_nonneg_left hR1 hc0).trans (mul_le_mul_of_nonneg_right hTotalDegreeLePow (by positivity))
    have h2 : k * (200 * k ^ 10 * G) ≤ G ^ 2 := by
      have h3 : k * (200 * k ^ 10) ≤ G := by
        have : 200 * k ^ 11 ≤ k ^ 12 := by
          rw [show k ^ 12 = k * k ^ 11 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h12 : k ^ 12 ≤ G := (pow_le_pow_right₀ hk1Impl (by norm_num)).trans hKBound_7
        calc k * (200 * k ^ 10) = 200 * k ^ 11 := by ring
          _ ≤ k ^ 12 := this
          _ ≤ G := h12
      calc k * (200 * k ^ 10 * G) = k * (200 * k ^ 10) * G := by ring
        _ ≤ G * G := mul_le_mul_of_nonneg_right h3 hG0Impl.le
        _ = G ^ 2 := by ring
    have h4 : 1 / G ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hG1Impl)
    have h5 : 2 * G ^ 2 ≤ G ^ 4 := by
      have : 2 ≤ G ^ 2 := by linarith
      calc 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 4 := by ring
    linarith
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18)) ≤
        G * (19 * G ^ 14) :=
      (mul_le_mul_of_nonneg_left (by linarith) hc0).trans
        (mul_le_mul_of_nonneg_right (hTotalDegreeLePow.trans hKMembership_2) (by positivity))
    have h2 : (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 12 * (18 * G) := by
      rw [← pow_mul]; exact mul_le_mul_of_nonneg_left hLogEqBy_261 (by positivity)
    have h3 : 37 * G ^ 15 ≤ G ^ 20 := by
      have h5 : (37 : ℝ) ≤ G ^ 5 := by linarith [le_self_pow₀ hG1Impl (by norm_num : (5 : ℕ) ≠ 0)]
      calc 37 * G ^ 15 ≤ G ^ 5 * G ^ 15 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = G ^ 20 := by ring
    have h4 : G ^ 13 ≤ G ^ 15 := pow_le_pow_right₀ hG1Impl (by norm_num)
    have e1 : G * (19 * G ^ 14) = 19 * G ^ 15 := by ring
    have e2 : G ^ 12 * (18 * G) = 18 * G ^ 13 := by ring
    linarith
  ·
    set u : ℝ := 1 / sc.T ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have hIdealIdentityNotMem : 1 / G ^ 2 ≤ u := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hT0Impl.le hIndepGt 2)
    have h2u : 2 / sc.T ^ 2 = 2 * u := by rw [hu]; ring
    have hw : 2 * ((r : ℝ) + ρ₀) + r + 3 ≤ 6 * k := by linarith
    have hw0 : 0 ≤ 2 * ((r : ℝ) + ρ₀) + r + 3 := by linarith
    have ho : 2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2) ≤ 8 * k * u := by
      have := mul_le_mul hw hIdealIdentityNotMem (by positivity) (by linarith)
      have hAddLePmin : 2 * u ≤ 2 * k * u := mul_le_mul_of_nonneg_right (by linarith) hu0
      rw [h2u]; linarith
    have h1 : (c : ℝ) * (2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2)) ≤ k * (8 * k * u) :=
      (mul_le_mul_of_nonneg_left ho hc0).trans (mul_le_mul_of_nonneg_right hTotalDegreeLePow (by positivity))
    have h9Impl : 9 * k ^ 2 ≤ sc.T := by
      have : 9 * k ^ 2 ≤ k ^ 3 := by
        rw [show k ^ 3 = k * k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact this.trans (by rw [ncardInProof_5]; exact pow_le_pow_right₀ hk1Impl (by norm_num))
    have h10Impl : 9 * k ^ 2 * u ≤ 1 / sc.T := by
      calc 9 * k ^ 2 * u ≤ sc.T * u := mul_le_mul_of_nonneg_right h9Impl hu0
        _ = 1 / sc.T := by rw [hu]; field_simp
    have e1 : k * (8 * k * u) = 8 * k ^ 2 * u := by ring
    have h11Impl : u ≤ k ^ 2 * u := le_mul_of_one_le_left hu0 (one_le_pow₀ hk1Impl)
    linarith

end ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2

