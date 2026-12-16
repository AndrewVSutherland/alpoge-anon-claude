module
public import P.ResidueBoxFamilies.BoxSideParameters.SideN2
public import P.ResidueBoxFamilies.BoxSideParameters.Small

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

set_option maxHeartbeats 800000 in
theorem sideBound_10 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ sideBound_14 : ℕ, ∀ padicIntDistinct : ℕ, sideBound_14 ≤ padicIntDistinct → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogAckBoundSideData padicIntDistinct B x a n T h Y E ρ o ε U δ →
      (((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N'' : ℝ) ≤ T) ∧
      (((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4) ∧
      (h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T) ∧
      (C * N' * (100 + hOrder_17 ^ C) ≤ T ^ (1 / 100 : ℝ)) ∧
      (N'' * (10 * (C * N' * (100 + hOrder_17 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)) ∧
      (10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))) := by
  intro C cp ϑ A₁ a _
  obtain ⟨x₀, hx₀⟩ := sideBound C cp ϑ A₁ a
  refine ⟨⌈(20000 : ℝ) * depInProof_5 C A₁ a⌉₊, fun padicIntDistinct algebraMapInProof_149 B => ⟨max x₀ 100, fun x hx η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N''
    eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw T h Y E ρ o ε U δ hW => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, integerInProof_15, hPowEqLeSelfPow_13, -, hLeTransIdentity_28, -, hN', hNLeM, hM, hCardBound_12, hn1, -, -, hMLeR_2, hValueNonneg_34, hNInProof_12⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw
  obtain ⟨P, hP⟩ : ∃ P, x ^ depInProof_5 C A₁ a = P := ⟨_, rfl⟩
  rw [hP] at h5 hNLeM
  have hLeTransIdentity_6 : (100 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := h0.hOneLeX
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxP : x ≤ P := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hMulIdentity_170 : (100 : ℝ) ≤ P := hLeTransIdentity_6.trans hxP
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have coneInProof_46 : ∀ k : ℕ, 1 ≤ k → (100 : ℝ) ≤ P ^ k := fun k hk =>
    hMulIdentity_170.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) hk)
  have coefficientNormInProof : (1 : ℝ) ≤ T := (one_le_pow₀ hx1).trans hW.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hW.hPowLeH
  have listHeightLog : (0 : ℝ) ≤ h := by linarith
  have hPdimT : P ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have hk : 10 * depInProof_5 C A₁ a ≤ (padicIntDistinct : ℝ) * (1 / 2000) := by
      have hc1 : (20000 : ℝ) * depInProof_5 C A₁ a ≤ padicIntDistinct :=
        (Nat.le_ceil _).trans (by exact_mod_cast algebraMapInProof_149)
      linarith
    have hpowImpl := powBoundInProof_200 hW.tEqLeSelfPowLe hx1 (by norm_num : (0 : ℝ) < 1 / 2000) hk
    rw [← hP, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    convert hpowImpl using 2
    push_cast
    ring
  have hTBound_2 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hT2Impl : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hT : T ^ (1 / 2000 : ℝ) ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 2000 : ℝ) ≤ 1)
  have logHeightInProof_11 : P ≤ P ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) (by norm_num : 1 ≤ 10)
  have hPowEqHPdimT : P ^ 10 ≤ T := hPdimT.trans hT
  have hLogNonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logInProof_152 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hPadicValIntIdentity : (n : ℝ) ≤ x := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.natAbsLeSubgroup
  have hm : (m : ℝ) ≤ x := hmn.trans hPadicValIntIdentity
  have hm1 : (m : ℝ) + 1 ≤ x := by linarith
  have hSideEqMulNonneg : 0 ≤ (side : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hLogNonneg.le
  have hslImpl : (side : ℝ) * Real.log 2 ≤ x := (mul_le_of_le_one_right (Nat.cast_nonneg _) logInProof_152).trans hCardBound_12
  have hC0Impl : (0 : ℝ) ≤ C := by linarith [h0.hOneLeC]
  have scaleInProof_5 : C ≤ P := hValueNonneg_34.trans hxP
  have hHNIdentity_2 : (N' : ℝ) ≤ P := hN'.trans h5
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 h0.hValuePos_18.le).trans h0.hNBound
  have hE : E ≤ x ^ 3 := hW.ackBound_10.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hPadicValIntIdentity 3)
  have hSpanGtArtinLSeries : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have hPowEqPowLePowRight_22 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hxx : x * x = x ^ 2 := by ring
  have hPowEqPowLePowLeft_46 : ∀ k : ℕ, x ^ k ≤ P ^ k := fun k => pow_le_pow_left₀ hx0 hxP k
  have h8Impl : 8 * P ^ 5 ≤ P ^ 10 := by
    have h5' := coneInProof_46 5 (by norm_num)
    calc 8 * P ^ 5 ≤ P ^ 5 * P ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = P ^ 10 := by ring
  have hA : (N₀ : ℝ) * κ * L * (r + 1) ≤ P := by
    have hAn : N₀ * κ * L * (r + 1) ≤ L * (r + 1) * N₀ * κ * N' * (r + 1) := by
      have e : L * (r + 1) * N₀ * κ * N' * (r + 1) = N₀ * κ * L * (r + 1) * (N' * (r + 1)) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hc := ((Nat.cast_le (α := ℝ)).mpr hAn).trans hM
    push_cast at hc
    exact hc.trans h5
  have hA0Impl : (0 : ℝ) ≤ (N₀ : ℝ) * κ * L * (r + 1) := by positivity
  have hA' : (N₀ : ℝ) * κ * L ≤ P :=
    (le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans hA
  have hCNImpl : C * (N' : ℝ) ≤ P * P := mul_le_mul scaleInProof_5 hHNIdentity_2 (Nat.cast_nonneg _) hP0
  have hPowEqPowNonneg_7 : 0 ≤ hOrder_17 := by linarith
  have hMaxEqRpowNonneg : 0 ≤ hOrder_17 ^ C := Real.rpow_nonneg hPowEqPowNonneg_7 C
  have hmarkedImpl : 100 + hOrder_17 ^ C ≤ P + P := add_le_add hMulIdentity_170 (hPowEqLeSelfPow_13.trans h5)
  have h6Impl : C * N' * (100 + hOrder_17 ^ C) ≤ 2 * P ^ 3 := by
    calc C * N' * (100 + hOrder_17 ^ C) ≤ P * P * (P + P) :=
          mul_le_mul hCNImpl hmarkedImpl (by linarith) (mul_nonneg hP0 hP0)
      _ = 2 * P ^ 3 := by ring
  have hPowIdentity_445 : 0 ≤ C * (N' : ℝ) * (100 + hOrder_17 ^ C) :=
    mul_nonneg (mul_nonneg hC0Impl (Nat.cast_nonneg _)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (integerInProof_15.trans (h3.trans (h4.trans h5))).trans (logHeightInProof_11.trans hPdimT)
  · exact hHNIdentity_2.trans (logHeightInProof_11.trans hPdimT)
  · exact hNLeM.trans (logHeightInProof_11.trans hPowEqHPdimT)
  · have hS : (m : ℝ) * (side * Real.log 2) + E ≤ 2 * x ^ 3 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm hslImpl hSideEqMulNonneg hx0
      linarith
    have hPowEqMulNonneg_18 : (0 : ℝ) ≤ 2 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0 3)
    have hinImpl : (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E) ≤ T / 4 := by
      calc (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)
          ≤ (N₀ : ℝ) * κ * L * (m + 1) * (2 * x ^ 3) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ P * x * (2 * x ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA' hm1 (by positivity) hP0) hPowEqMulNonneg_18
        _ ≤ P * P * (2 * P ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxP hP0)
            (mul_le_mul_of_nonneg_left (hPowEqPowLePowLeft_46 3) (by norm_num)) hPowEqMulNonneg_18 (mul_nonneg hP0 hP0)
        _ = 2 * P ^ 5 := by ring
        _ ≤ T / 4 := by linarith
    calc _ = h * ((N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)) := by push_cast; ring
      _ ≤ h * (T / 4) := mul_le_mul_of_nonneg_left hinImpl listHeightLog
      _ = h * T / 4 := by ring
  · have isNilpotentInProof_21 : ε * n ≤ 1 := by
      have hε := hW.cardDepLe
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two] at hε
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
      calc ε * n ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hW.hValueNonneg_6
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε hn2.le
        _ = 1 := inv_mul_cancel₀ hn2.ne'
    have hq0Impl : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hW.hValueNonneg_6 (Nat.cast_nonneg _)) (sq_nonneg _)
    have hq : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := by
      have hs2Impl : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hSideEqMulNonneg hslImpl 2
      calc ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ 1 * x ^ 2 :=
            mul_le_mul isNilpotentInProof_21 hs2Impl (sq_nonneg _) (by norm_num)
        _ = x ^ 2 := one_mul _
    have hPowEqPowLePowLeft_44 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hPadicValIntIdentity 2
    have hSideEqBy_4 : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      linarith [hW.hENonneg, sq_nonneg (n : ℝ)]
    have hWs : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by
      have : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
      linarith
    have hX : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
      have hc : C * (((m : ℝ) + 1) / (r + 1)) ≤ x := by
        calc C * (((m : ℝ) + 1) / (r + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left hMLeR_2 hC0Impl
          _ = 4 * C / cp := by ring
          _ ≤ x := hNInProof_12
      unfold X₁
      refine (mul_le_mul_of_nonneg_right hc hSideEqBy_4).trans ?_
      calc x * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) ≤ x * (4 * x ^ 3) :=
            mul_le_mul_of_nonneg_left hWs hx0
        _ = 4 * x ^ 4 := by ring
    have hB : (m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε ≤ 5 * x ^ 4 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm hslImpl hSideEqMulNonneg hx0
      linarith
    have hSideEqBy_3 : (N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε) ≤ T := by
      have s1 := mul_le_mul_of_nonneg_left hB hA0Impl
      have s2 : (N₀ : ℝ) * κ * L * (r + 1) * (5 * x ^ 4) ≤ P * (5 * P ^ 4) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left (hPowEqPowLePowLeft_46 4) (by norm_num)) (by positivity) hP0
      have s3Impl : P * (5 * P ^ 4) ≤ T := by
        have e : P * (5 * P ^ 4) = 5 * P ^ 5 := by ring
        rw [e]
        linarith [coneInProof_46 5 (by norm_num)]
      exact s1.trans (s2.trans s3Impl)
    calc _ = h * ((N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε)) := by
          ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hSideEqBy_3 listHeightLog
  · have hValueNeZero_24 : 2 * P ^ 3 ≤ P ^ 10 := by
      calc 2 * P ^ 3 ≤ P ^ 7 * P ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith [coneInProof_46 7 (by norm_num)]) (pow_nonneg hP0 3)
        _ = P ^ 10 := by ring
    exact h6Impl.trans (hValueNeZero_24.trans (hPdimT.trans hTBound_2))
  · have hdimLe : (300 : ℝ) ≤ P ^ 3 := by
      have h3Impl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hMulIdentity_170 3
      norm_num at h3Impl
      linarith
    have hinImpl : 10 * (C * N' * (100 + hOrder_17 ^ C)) + 300 ≤ 21 * P ^ 3 := by linarith
    have h7 : (N'' : ℝ) * (10 * (C * N' * (100 + hOrder_17 ^ C)) + 300) ≤ P ^ 10 := by
      calc (N'' : ℝ) * (10 * (C * N' * (100 + hOrder_17 ^ C)) + 300) ≤ P * (21 * P ^ 3) :=
            mul_le_mul hNLeM hinImpl (by linarith) hP0
        _ = 21 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [coneInProof_46 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
    exact h7.trans (hPdimT.trans hTBound_2)
  · have hnum : 10 * (N'' : ℝ) * C * N' * C ≤ T ^ (1 / 2 : ℝ) := by
      have e1 : (N'' : ℝ) * (C * N') ≤ P * (P * P) :=
        mul_le_mul hNLeM hCNImpl (mul_nonneg hC0Impl (Nat.cast_nonneg _)) hP0
      have e2 : (N'' : ℝ) * (C * N') * C ≤ P * (P * P) * P :=
        mul_le_mul e1 scaleInProof_5 hC0Impl (mul_nonneg hP0 (mul_nonneg hP0 hP0))
      calc 10 * (N'' : ℝ) * C * N' * C = 10 * ((N'' : ℝ) * (C * N') * C) := by ring
        _ ≤ 10 * (P * (P * P) * P) := by linarith
        _ = 10 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [coneInProof_46 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
        _ ≤ T ^ (1 / 2 : ℝ) := hPdimT.trans hT2Impl
    have hTe : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) / T := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, Real.rpow_sub hT0Impl, Real.rpow_one]
    rw [hTe]
    calc 10 * (N'' : ℝ) * (C * N' * (C / T)) = (10 * (N'' : ℝ) * C * N' * C) / T := by ring
      _ ≤ T ^ (1 / 2 : ℝ) / T := div_le_div_of_nonneg_right hnum hT0Impl.le

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
