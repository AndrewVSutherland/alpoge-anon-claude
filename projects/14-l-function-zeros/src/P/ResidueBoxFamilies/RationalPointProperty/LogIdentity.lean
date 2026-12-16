module

public import P.ResidueBoxFamilies.RationalPointProperty.FamMatrix
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem expLePow_39 {c : ℕ} {Θ y : ℝ} (hΘ : 100 ≤ Θ) (hy : y ≤ c * Real.log Θ + 2) :
    Real.exp y ≤ Θ ^ (c + 1) := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have he2Impl : Real.exp 2 ≤ Θ := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  calc Real.exp y ≤ Real.exp (c * Real.log Θ + 2) := Real.exp_le_exp.mpr hy
    _ = Θ ^ c * Real.exp 2 := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hFrameIdentity_4]
    _ ≤ Θ ^ c * Θ := by gcongr
    _ = Θ ^ (c + 1) := (pow_succ Θ c).symm

theorem powBoundInProof_983 {Θ : ℝ} (hΘ : 2 ≤ Θ) (n : ℕ) : (n : ℝ) ≤ Θ ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) n
  rw [add_sub_cancel] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem logIdentity_48 : ∀ c₀ c : ℕ, ∃ c' : ℕ, ∀ (ce : ℕ) (B x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η Θ : ℝ) (hh : 0 < h) (hη : 0 < η)
    (existsCongr : η ≤ 1 / 50) (i₀ hMap : ℕ), RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c' B x sc h → c₀ ≤ ce → ResidueFamilyEstimates.TendstoNhdsCondition sc → 100 ≤ Θ →
    Θ ^ c' ≤ sc.T → η⁻¹ ≤ Θ → (i₀ : ℝ) * η ≤ c * Real.log Θ + 1 → hMap = ⌈Real.log 2 / η⌉₊ →
    ParWidthFactorialBoundTestData c₀ sc (Base.expMulPos h η hh hη existsCongr i₀ hMap) ∧ SubringOrderExponentTestData c sc (Base.expMulPos h η hh hη existsCongr i₀ hMap) sc.T ∧
      ((Base.expMulPos h η hh hη existsCongr i₀ hMap).β * sc.T) ^ c ≤ sc.G := by
  intro c₀ c
  refine ⟨c₀ + c + 6, ?_⟩
  intro ce B x sc h η Θ hh hη existsCongr i₀ hMap hS hce _ hΘ hPowBound_3 hLe_80 hi₀ hLogIdentity_7
  obtain ⟨g, hg⟩ : ∃ g, g = Base.expMulPos h η hh hη existsCongr i₀ hMap := ⟨_, rfl⟩
  rw [← hg]
  have hβ : g.β = h * Real.exp (-((i₀ : ℝ) * η)) := by rw [hg]; rfl
  have hToNatIdentity : g.K = i₀ + hMap := by rw [hg]; rfl
  have hEqInProof_45 : g.η = η := by rw [hg]; rfl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hPowIdentity_43 : ∀ n, n ≤ c₀ + c + 6 → Θ ^ n ≤ sc.T := fun n hn =>
    (pow_le_pow_right₀ hOneStrictBound_2 hn).trans hPowBound_3
  have differentiableOnEqExp : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
  have hLogEqBy_5 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos hFrameIdentity_4).trans (by linarith)
  have hPowBound_98 : 0 < η⁻¹ := inv_pos.mpr hη
  have hl2Impl : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hLogEqLogNonneg_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hE : Real.exp (i₀ * η) ≤ sc.T :=
    (expLePow_39 hΘ (by linarith)).trans (hPowIdentity_43 (c + 1) (by omega))
  have hLogEqBy_265 : (hMap : ℝ) < Real.log 2 / η + 1 := by
    rw [hLogIdentity_7]; exact Nat.ceil_lt_add_one (div_nonneg hLogEqLogNonneg_6 hη.le)
  have hLogEqBy_69 : (hMap : ℝ) * η ≤ 1 := by
    have h1 : (hMap : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right hLogEqBy_265 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h1
    linarith
  have hAddEqBy_195 : (hMap : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * η⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hPowBound_98.le
        _ ≤ Θ := by linarith
    linarith
  have hi : (i₀ : ℝ) ≤ (c * Θ + 1) * Θ := by
    have h1 : (i₀ : ℝ) = (i₀ * η) * η⁻¹ := by field_simp
    have h2 : (c : ℝ) * Real.log Θ + 1 ≤ c * Θ + 1 := by
      have := Nat.cast_nonneg (α := ℝ) c
      nlinarith
    rw [h1]
    exact mul_le_mul (hi₀.trans h2) hLe_80 hPowBound_98.le (by positivity)
  have hK : (g.K : ℝ) ≤ sc.T := by
    rw [hToNatIdentity]
    push_cast
    have hc := powBoundInProof_983 (by linarith : (2 : ℝ) ≤ Θ) (c + 3)
    push_cast at hc
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h3 : (i₀ : ℝ) + hMap ≤ (c + 3) * Θ ^ 2 := by nlinarith
    calc (i₀ : ℝ) + hMap ≤ (c + 3) * Θ ^ 2 := h3
      _ ≤ Θ ^ (c + 3) * Θ ^ 2 := by gcongr
      _ = Θ ^ (c + 5) := by rw [← pow_add]
      _ ≤ sc.T := hPowIdentity_43 (c + 5) (by omega)
  have expInProof_150 : Real.exp (g.K * g.η) ≤ sc.T := by
    rw [hToNatIdentity, hEqInProof_45]
    push_cast
    refine (expLePow_39 hΘ ?_).trans (hPowIdentity_43 (c + 1) (by omega))
    nlinarith
  have hhT : 1 ≤ h * sc.T := by
    have : 1 ≤ h := (one_le_pow₀ coefficientNormInProof).trans hS.hPowLeH
    nlinarith
  have formHeightInProof_10 : g.β ≤ h := by
    rw [hβ]
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Nat.cast_nonneg (α := ℝ) i₀; nlinarith
    nlinarith
  have logInProof_149 : ∀ d, d ≤ c₀ + c + 6 → (g.β * sc.T) ^ d ≤ (h * sc.T) ^ (c₀ + c + 6) := by
    intro d hd
    calc (g.β * sc.T) ^ d ≤ (h * sc.T) ^ d :=
          pow_le_pow_left₀ (mul_nonneg g.hValuePos.le hT0Impl.le) (by nlinarith) d
      _ ≤ (h * sc.T) ^ (c₀ + c + 6) := pow_le_pow_right₀ hhT hd
  have hCardEqBy_6 : ∀ d, d + 1 ≤ c₀ + c + 6 → SubringOrderExponentTestData d sc g sc.T := by
    intro d hd
    unfold SubringOrderExponentTestData
    refine ⟨hK, expInProof_150, ?_, (logInProof_149 d (by omega)).trans hS.mulBoundInProof_2, (logInProof_149 d (by omega)).trans hS.hPowBound,
      hS.realInProof_7, ?_, hS.powBoundInProof_17⟩
    · rw [hβ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      calc sc.T ^ d * Real.exp (i₀ * η) ≤ sc.T ^ d * sc.T := by gcongr
        _ = sc.T ^ (d + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ (c₀ + c + 6) := pow_le_pow_right₀ coefficientNormInProof hd
        _ ≤ h := hS.hPowLeH
    · have hinv : (sc.T ^ (c₀ + c + 6))⁻¹ ≤ (sc.T ^ d)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
      intro P hP
      obtain ⟨h1, h2⟩ := hS.thin P hP
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  refine ⟨?_, hCardEqBy_6 c (by omega), (logInProof_149 c (by omega)).trans hS.hPowBound_5⟩
  unfold ParWidthFactorialBoundTestData
  refine ⟨⟨?_, ?_⟩, hCardEqBy_6 c₀ (by omega)⟩
  · rw [hS.fderivEqElim]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hce)
  · rw [hβ, mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (i₀ * η) ≤ h⁻¹ * sc.T := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.hMulBound_3

end ArtinLSeries.RampProfiles
