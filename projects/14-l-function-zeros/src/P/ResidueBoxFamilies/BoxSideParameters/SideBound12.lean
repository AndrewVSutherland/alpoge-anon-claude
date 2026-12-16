module
public import P.ResidueBoxFamilies.BoxSideParameters.Small

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

namespace HN'leEqEqTheory

theorem powBoundInProof_1123 {t e : ℝ} {k : ℕ} (ht : 1 ≤ t) (he : e ≤ k) : t ^ e ≤ t ^ k :=
  (Real.rpow_le_rpow_of_exponent_le ht he).trans_eq (Real.rpow_natCast t k)

theorem mulBoundInProof_137 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)
  linarith

theorem expBound_4 {x A₁ η : ℝ} {k₀ : ℤ} (hx : 1 ≤ x) (hη : 0 < η) (hOneBound_22 : η ≤ 1)
    (hk : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋) : Real.exp (-(k₀ * η)) ≤ 3 * x ^ A₁ := by
  have hxpos : 0 < x := by linarith
  have hfl := Int.sub_one_lt_floor (Real.log (x ^ (-A₁)) / η)
  rw [← hk] at hfl
  have hq : Real.log (x ^ (-A₁)) / η * η = Real.log (x ^ (-A₁)) := div_mul_cancel₀ _ hη.ne'
  have differentiableOnEqExp : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hxpos _
  have h1 : (Real.log (x ^ (-A₁)) / η - 1) * η < (k₀ : ℝ) * η := mul_lt_mul_of_pos_right hfl hη
  rw [sub_mul, hq, differentiableOnEqExp, one_mul] at h1
  have h2 : -((k₀ : ℝ) * η) ≤ A₁ * Real.log x + η := by linarith
  have h3 : Real.exp η ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_le_exp.2 hOneBound_22
    linarith
  calc Real.exp (-((k₀ : ℝ) * η)) ≤ Real.exp (A₁ * Real.log x + η) := Real.exp_le_exp.2 h2
    _ = x ^ A₁ * Real.exp η := by rw [Real.exp_add, Real.rpow_def_of_pos hxpos, mul_comm A₁]
    _ ≤ x ^ A₁ * 3 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hxpos.le _)
    _ = 3 * x ^ A₁ := mul_comm _ _

end HN'leEqEqTheory

theorem sideBound_12 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ sideBound_14 : ℕ, ∀ padicIntDistinct : ℕ, sideBound_14 ≤ padicIntDistinct → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogAckBoundSideData padicIntDistinct B x a n T h Y E ρ o ε U δ →
      (carrierInProof_14 ^ 25 ≤ (N₀ * κ : ℕ)) ∧
      (side * Real.log 2 ≤ carrierInProof_14) ∧
      (C ≤ hOneNeZero) ∧
      ((x ^ (-A₁))⁻¹ ≤ hOneNeZero) ∧
      (side * Real.log 2 ≤ hOneNeZero) ∧
      (carrierInProof_14 ^ C * (N₀ * κ : ℕ) ≤ hOneNeZero) ∧
      (Real.exp (-(k₀ * η)) ≤ hOrder_17) ∧
      (hOrder_17 ^ (25 * C) ≤ N') ∧
      (eq' * Real.log 2 ≤ hOrder_17) ∧
      (hOneNeZero ^ C ≤ hOrder_17) ∧
      (Real.exp (-(k₀ * η)) ≤ nEq_2) ∧
      (eq₂ * Real.log 2 ≤ nEq_2) ∧
      (hOrder_17 ^ C * N' ≤ nEq_2) ∧
      ((10 * (hOrder_17 ^ C * N') + nEq_2 ^ C) ^ 2 ≤ N'') := by
  intro C cp ϑ A₁ a c
  refine ⟨0, fun padicIntDistinct _ B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := sideBound C cp ϑ A₁ a
  refine ⟨max x₀ 100, ?_⟩
  intro x hx η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw T h Y E ρ o ε U δ _
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hLeTransIdentity_6 : (100 : ℝ) ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hSide_9, h12, h23, ltTransPolynomialIdentityLt, -, hMulEqLeCeil, -, hOneStrictBound_3, -, -, -, -, -, hCardBound_12, -, -, -, -, hValueNonneg_34, -⟩ :=
    hx₀ x hx0 η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw
  have hxpos : 0 < x := by linarith
  have cardInProof_131 : 100 ≤ carrierInProof_14 := hLeTransIdentity_6.trans hSide_9
  have hArtinLSeriesIdentity_6 : 100 ≤ hOneNeZero := cardInProof_131.trans h12
  have hAevalDistinctIdentity_3 : 100 ≤ hOrder_17 := hArtinLSeriesIdentity_6.trans h23
  have hHxpos_6 : 0 < carrierInProof_14 := by linarith
  have hHxpos_4 : 0 < hOrder_17 := by linarith
  have hA₁ : 20 ≤ A₁ := h0.hLe_31
  have hC : 1 ≤ C := h0.hOneLeC
  have hK : C + 2 * A₁ + 30 ≤ (kkImpl C A₁ : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 := Nat.le_ceil A₁
    simp only [kkImpl]
    push_cast
    linarith
  have e2 : hOneNeZero = carrierInProof_14 ^ kkImpl C A₁ := by rw [hw.hArtinLSeriesIdentity_2, hw.hArtinLSeriesIdentity, artinLSeries_22]
  have e3Impl : hOrder_17 = hOneNeZero ^ kkImpl C A₁ := by rw [hw.hAevalDistinctIdentity, hw.hArtinLSeriesIdentity_2, aevalDistinct_6]
  have e4 : nEq_2 = hOrder_17 ^ (30 * kkImpl C A₁) := by rw [hw.hAevalDistinctIdentity_2, hw.hAevalDistinctIdentity, aevalDistinct_8]
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogEqLogNonneg_9 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hSideEqBy_9 : (side : ℝ) * Real.log 2 ≤ carrierInProof_14 := by
    have := mul_le_mul_of_nonneg_left hLogIdentity_3 (Nat.cast_nonneg side : (0 : ℝ) ≤ side)
    linarith
  have heq : eq' ≤ side := by rw [hw.eq_eq]; exact Nat.sub_le _ _
  have hLogEqMulNonneg_10 : eq₂ ≤ side := by rw [hw.hEqIdentity]; exact (Nat.sub_le _ _).trans heq
  have hscImpl : ∀ k : ℕ, k ≤ side → (k : ℝ) * Real.log 2 ≤ carrierInProof_14 := fun k hk =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hLogEqLogNonneg_9).trans hSideEqBy_9
  have hy : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hxpos.le, inv_inv]
  have hxA : 100 ≤ x ^ A₁ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by linarith : (1 : ℝ) ≤ A₁)
    rw [Real.rpow_one] at this
    linarith
  have hPowEqLeCeil_8 : (x ^ A₁) ^ 2 ≤ κ := by
    rw [hw.hPowIdentity, zilberPinkHeightsIdentity, hy]
    exact Nat.le_ceil _
  have hLogFactorial : (κ : ℝ) ≤ 2 * (x ^ A₁) ^ 2 := by
    rw [hw.hPowIdentity, zilberPinkHeightsIdentity, hy]
    exact HN'leEqEqTheory.mulBoundInProof_137 (by nlinarith)
  have hPowEqBy_502 : carrierInProof_14 ^ 25 ≤ N₀ := by
    rw [hw.hProdIdentity, algebraMapNeZero, ← hw.hArtinLSeriesIdentity]
    exact Nat.le_ceil _
  have hPowEqOneLePow_87 : 1 ≤ carrierInProof_14 ^ 25 := one_le_pow₀ (by linarith)
  have hLeOfDvdIdentity_2 : (N₀ : ℝ) ≤ 2 * carrierInProof_14 ^ 25 := by
    rw [hw.hProdIdentity, algebraMapNeZero, ← hw.hArtinLSeriesIdentity]
    exact HN'leEqEqTheory.mulBoundInProof_137 hPowEqOneLePow_87
  have hLeMaxRightIdentity : (1 : ℝ) ≤ κ := by exact_mod_cast hOneStrictBound_3
  have hMulEqCastMul_2 : ((N₀ * κ : ℕ) : ℝ) = N₀ * κ := Nat.cast_mul _ _
  have hMulEqBy_258 : (κ : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [hMulEqCastMul_2]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hPowEqBy_657 : carrierInProof_14 ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [hMulEqCastMul_2]
    exact hPowEqBy_502.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hLeMaxRightIdentity)
  have hsq : x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
  have h4 : (x ^ (-A₁))⁻¹ ≤ hOneNeZero := by
    rw [hy]
    linarith
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h0.hPowBound_8
  have hOneBound_22 : η ≤ 1 :=
    h0.hLe_3.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hexpImpl : Real.exp (-(k₀ * η)) ≤ hOrder_17 := by
    have := HN'leEqEqTheory.expBound_4 (by linarith) hη hOneBound_22 hw.k₀_eq
    have h3 : 3 * x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
    linarith
  have hu : x ^ A₁ ≤ carrierInProof_14 ^ A₁ := Real.rpow_le_rpow hxpos.le hSide_9 (by linarith)
  have tendstoAtTop_26 : 0 ≤ x ^ A₁ := Real.rpow_nonneg hxpos.le _
  have hvImpl : 0 ≤ carrierInProof_14 ^ C := Real.rpow_nonneg hHxpos_6.le _
  have hw' : 0 ≤ carrierInProof_14 ^ A₁ := Real.rpow_nonneg hHxpos_6.le _
  have hCoeffIdentityIdentity_3 : (κ : ℝ) ≤ 2 * (carrierInProof_14 ^ A₁ * carrierInProof_14 ^ A₁) := by
    have := pow_le_pow_left₀ tendstoAtTop_26 hu 2
    rw [sq (carrierInProof_14 ^ A₁)] at this
    linarith
  have h6Impl : carrierInProof_14 ^ C * ((N₀ * κ : ℕ) : ℝ) ≤ hOneNeZero := by
    have hpowImpl : carrierInProof_14 ^ (C + A₁ + A₁ + 27) = carrierInProof_14 ^ C * carrierInProof_14 ^ A₁ * carrierInProof_14 ^ A₁ * carrierInProof_14 ^ (27 : ℕ) := by
      rw [Real.rpow_add hHxpos_6, Real.rpow_add hHxpos_6, Real.rpow_add hHxpos_6,
        show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4Impl : (4 : ℝ) ≤ carrierInProof_14 ^ 2 := by nlinarith
    have hprodImpl : (N₀ : ℝ) * κ ≤ (2 * carrierInProof_14 ^ 25) * (2 * (carrierInProof_14 ^ A₁ * carrierInProof_14 ^ A₁)) :=
      mul_le_mul hLeOfDvdIdentity_2 hCoeffIdentityIdentity_3 (Nat.cast_nonneg _) (by linarith)
    rw [hMulEqCastMul_2, e2]
    calc carrierInProof_14 ^ C * ((N₀ : ℝ) * κ) ≤ carrierInProof_14 ^ C * ((2 * carrierInProof_14 ^ 25) * (2 * (carrierInProof_14 ^ A₁ * carrierInProof_14 ^ A₁))) :=
          mul_le_mul_of_nonneg_left hprodImpl hvImpl
      _ = 4 * (carrierInProof_14 ^ 25 * (carrierInProof_14 ^ C * carrierInProof_14 ^ A₁ * carrierInProof_14 ^ A₁)) := by ring
      _ ≤ carrierInProof_14 ^ 2 * (carrierInProof_14 ^ 25 * (carrierInProof_14 ^ C * carrierInProof_14 ^ A₁ * carrierInProof_14 ^ A₁)) :=
          mul_le_mul_of_nonneg_right h4Impl
            (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hvImpl hw') hw'))
      _ = carrierInProof_14 ^ (C + A₁ + A₁ + 27) := by rw [hpowImpl]; ring
      _ ≤ carrierInProof_14 ^ kkImpl C A₁ := HN'leEqEqTheory.powBoundInProof_1123 (by linarith) (by linarith)
  have hPowEqBy_749 : hOrder_17 ^ (25 * C) ≤ N' := by
    rw [hw.hEqInProof_25, matrixEqN, ← hw.hAevalDistinctIdentity]
    exact Nat.le_ceil _
  have memComplSingletonIff_5 : 1 ≤ hOrder_17 ^ (25 * C) := Real.one_le_rpow (by linarith) (by linarith)
  have hN'le : (N' : ℝ) ≤ 2 * hOrder_17 ^ (25 * C) := by
    rw [hw.hEqInProof_25, matrixEqN, ← hw.hAevalDistinctIdentity]
    exact HN'leEqEqTheory.mulBoundInProof_137 memComplSingletonIff_5
  have h13 : hOrder_17 ^ C * N' ≤ nEq_2 := by
    have hOneIdentity_14 : 0 ≤ hOrder_17 ^ C := Real.rpow_nonneg hHxpos_4.le _
    have hpowImpl : hOrder_17 ^ (1 + C + 25 * C) = hOrder_17 * (hOrder_17 ^ C * hOrder_17 ^ (25 * C)) := by
      rw [Real.rpow_add hHxpos_4, Real.rpow_add hHxpos_4, Real.rpow_one]
      ring
    rw [e4]
    calc hOrder_17 ^ C * (N' : ℝ) ≤ hOrder_17 ^ C * (2 * hOrder_17 ^ (25 * C)) := mul_le_mul_of_nonneg_left hN'le hOneIdentity_14
      _ = 2 * (hOrder_17 ^ C * hOrder_17 ^ (25 * C)) := by ring
      _ ≤ hOrder_17 * (hOrder_17 ^ C * hOrder_17 ^ (25 * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hOneIdentity_14 (by linarith))
      _ = hOrder_17 ^ (1 + C + 25 * C) := hpowImpl.symm
      _ ≤ hOrder_17 ^ (30 * kkImpl C A₁) := HN'leEqEqTheory.powBoundInProof_1123 (by linarith) (by push_cast; linarith)
  have depCondition_6 : (10 * (hOrder_17 ^ C * N') + nEq_2 ^ C) ^ 2 ≤ N'' := by
    rw [hw.hNIdentity, n2Impl, ← hw.hEqInProof_25, ← hw.hAevalDistinctIdentity, ← hw.hAevalDistinctIdentity_2]
    exact Nat.le_ceil _
  have h10Impl : hOneNeZero ^ C ≤ hOrder_17 := by
    rw [e3Impl]
    exact HN'leEqEqTheory.powBoundInProof_1123 (by linarith only [hArtinLSeriesIdentity_6]) (by linarith only [hK, hA₁])
  exact ⟨hPowEqBy_657, hSideEqBy_9, hValueNonneg_34.trans (hSide_9.trans h12), h4, hSideEqBy_9.trans h12, h6Impl, hexpImpl, hPowEqBy_749,
    (hscImpl eq' heq).trans (h12.trans h23), h10Impl, hexpImpl.trans ltTransPolynomialIdentityLt,
    (hscImpl eq₂ hLogEqMulNonneg_10).trans (h12.trans (h23.trans ltTransPolynomialIdentityLt)), h13, depCondition_6⟩

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
