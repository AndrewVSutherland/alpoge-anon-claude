module
public import P.ResidueBoxFamilies.BoxSideParameters.Small

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

private theorem powLePowLeftRpowMul {c padicIntDistinct : ℕ} {Θ T h Y η x p : ℝ} {n M : ℕ}
    (hx : 100 ≤ x) (h1 : x ≤ Θ) (hP : Θ ≤ x ^ p) (algebraMapInProof_149 : p * c ≤ padicIntDistinct) (hT : x ^ padicIntDistinct ≤ T)
    (hM : (M : ℝ) ≤ Θ) (hη : η⁻¹ ≤ Θ) (hValueNonneg_21 : 0 < η) (hLe_72 : η ≤ x ^ (-(4 : ℝ)))
    (logInProof_151 : n * Real.log Y ≤ Θ) (hhT : Real.log (h * T) ≤ Θ) (hn : 2 ≤ n) :
    PowLeNamesEtaSideData c Θ T h Y η n M := by
  have hx0 : 0 ≤ x := by linarith
  refine ⟨by linarith, ?_, hM, hη, logInProof_151, hhT, hValueNonneg_21, ?_, hn⟩
  · calc Θ ^ c ≤ (x ^ p) ^ c := pow_le_pow_left₀ (by linarith) hP c
      _ = x ^ (p * c) := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
      _ ≤ x ^ (padicIntDistinct : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) algebraMapInProof_149
      _ = x ^ padicIntDistinct := Real.rpow_natCast x padicIntDistinct
      _ ≤ T := hT
  · have h4 : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
      rw [Real.rpow_neg hx0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hPowLeX_3 : (100 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    rw [h4] at hLe_72
    calc η ≤ (x ^ 4)⁻¹ := hLe_72
      _ ≤ ((100 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) hPowLeX_3
      _ ≤ 1 / 10000 := by norm_num

set_option maxHeartbeats 400000 in
theorem sideBound_2 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ sideBound_14 : ℕ, ∀ padicIntDistinct : ℕ, sideBound_14 ≤ padicIntDistinct → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogAckBoundSideData padicIntDistinct B x a n T h Y E ρ o ε U δ →
      (PowLeNamesEtaSideData c carrierInProof_14 T h Y η n (L * (m + 1))) ∧
      (PowLeNamesEtaSideData c hOneNeZero T h Y η n (L * (r + 1) * N₀ * κ)) ∧
      (PowLeNamesEtaSideData c hOrder_17 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))) ∧
      (PowLeNamesEtaSideData c nEq_2 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈depInProof_5 C A₁ a * c⌉₊ + 1, fun padicIntDistinct algebraMapInProof_149 B => ?_⟩
  by_cases hValuePos_4 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.hValuePos_18 hValuePos_4⟩
  obtain ⟨x₁, hx₁⟩ := sideBound C cp ϑ A₁ a
  obtain ⟨x₂, hx₂⟩ := logBound_97 (|B| + 2) ϑ hValuePos_4
  refine ⟨max (max x₁ x₂) 100, ?_⟩
  intro x hx η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw T h Y E ρ o ε U δ hW
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hLeTransIdentity_6 : 100 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hx1Impl : 1 ≤ x := by linarith
  obtain ⟨f1, hAddEqValuation_2, hAddEqValuation_4, hNInProof_26, hNInProof_25, -, -, -, -, -, -, -, hNInProof_14, -, hNInProof_18, fr, -, -, -, -⟩ :=
    hx₁ x hx1 η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw
  obtain ⟨addLePow_2, hXIdentity_3, hNInProof_13⟩ := hx₂ x hx2
  have hDepEqBy_5 : depInProof_5 C A₁ a * c ≤ padicIntDistinct := by
    have h1 : depInProof_5 C A₁ a * c ≤ (⌈depInProof_5 C A₁ a * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈depInProof_5 C A₁ a * c⌉₊ : ℝ) ≤ padicIntDistinct := by exact_mod_cast le_trans (Nat.le_succ _) algebraMapInProof_149
    linarith
  have hLeTransIdentity_99 : (1 : ℝ) ≤ padicIntDistinct := by exact_mod_cast le_trans (Nat.le_add_left 1 _) algebraMapInProof_149
  have hl2Impl : 2 ≤ Real.log x := by linarith [abs_nonneg B]
  have hAlgebraMapNeZero : 0 ≤ Real.log x := by linarith
  have hp1 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow hx1Impl (by norm_num)
  have realInProof_36 : Real.log x ≤ Real.log x ^ 3 := by
    nlinarith [mul_nonneg hAlgebraMapNeZero (by nlinarith : (0 : ℝ) ≤ Real.log x ^ 2 - 1)]
  have hbasisInl : |B| * Real.log x ≤ (|B| + 2) * Real.log x ^ 3 := by
    calc |B| * Real.log x ≤ |B| * Real.log x ^ 3 := mul_le_mul_of_nonneg_left realInProof_36 (abs_nonneg B)
      _ ≤ (|B| + 2) * Real.log x ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Real.log x) 3]
  have hLogEqBy_336 : x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x := by
    calc x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x ^ (0.95 : ℝ) * ((|B| + 2) * Real.log x ^ 3) :=
          mul_le_mul_of_nonneg_left hbasisInl (by linarith)
      _ = (|B| + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by ring
      _ ≤ x := hNInProof_13
  have hordle : |B| * Real.log x ≤ x :=
    le_trans (le_mul_of_one_le_left (mul_nonneg (abs_nonneg B) hAlgebraMapNeZero) hp1) hLogEqBy_336
  have htargetInProof : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hAlgebraMapNeZero
  have logInProof_151 : (n : ℝ) * Real.log Y ≤ x := by
    have hLogEqLogNonneg_33 : 0 ≤ Real.log Y := Real.log_nonneg hW.hMulLeY
    have hLLeY : Real.log Y ≤ |B| * Real.log x := le_trans hW.hLogBound_5 htargetInProof
    exact le_trans (mul_le_mul h0.addBound_6 hLLeY hLogEqLogNonneg_33 (Real.rpow_nonneg hx0 _)) hLogEqBy_336
  have hhT : Real.log (h * T) ≤ x := by
    rcases le_or_gt (Real.log (h * T)) 0 with hneg | hpos
    · linarith
    · have h1 : Real.log (h * T) ≤ padicIntDistinct * Real.log (h * T) := le_mul_of_one_le_left hpos.le hLeTransIdentity_99
      linarith [hW.hLogBound_21]
  have hEncodeBoundDistinct : 0 < x ^ (-a) := Real.rpow_pos_of_pos (by linarith) _
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le hEncodeBoundDistinct h0.hPowBound_8
  have hPowBound_98 : η⁻¹ ≤ x ^ a := by
    have := inv_anti₀ hEncodeBoundDistinct h0.hPowBound_8
    rwa [Real.rpow_neg hx0, inv_inv] at this
  have hn2 : 2 ≤ n := by
    have h6Impl : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
    have h7 : 2 ≤ (|B| + 2) * Real.log x ^ 6 := by nlinarith [abs_nonneg B]
    have : (2 : ℝ) ≤ n := by linarith [h0.hNBound]
    exact_mod_cast this
  have hr : (r : ℝ) + 1 ≤ x := by
    have : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
    linarith
  have hm : (m : ℝ) + 1 ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.natAbsLeSubgroup
    linarith
  have ha1Impl : a + 1 ≤ hasDerivAtGtAeval a := by unfold hasDerivAtGtAeval; linarith [le_max_left a 4]
  have hLtSuccIffIdentity : 6 ≤ hasDerivAtGtAeval a := by unfold hasDerivAtGtAeval; linarith [le_max_right a 4]
  have hOneStrictBound_2 : carrierInProof_14 = x ^ hasDerivAtGtAeval a := by rw [hw.hArtinLSeriesIdentity]; rfl
  have hTBound_3 : hOneNeZero = carrierInProof_14 ^ kkImpl C A₁ := by rw [hw.hArtinLSeriesIdentity_2, hw.hArtinLSeriesIdentity]; rfl
  have hPowEqLeTrans : hOrder_17 = hOneNeZero ^ kkImpl C A₁ := by rw [hw.hAevalDistinctIdentity, hw.hArtinLSeriesIdentity_2]; rfl
  have hK : 2 * ⌈A₁⌉₊ + 28 ≤ kkImpl C A₁ := by unfold kkImpl; omega
  have hK2 : 2 ≤ kkImpl C A₁ := by unfold kkImpl; omega
  have hNInProof_6 : 100 ≤ carrierInProof_14 := by linarith
  have hPowEqInvAnti : 0 ≤ carrierInProof_14 := by linarith
  have hPowEqBy_455 : x ^ a ≤ carrierInProof_14 := by
    rw [hOneStrictBound_2]; exact Real.rpow_le_rpow_of_exponent_le hx1Impl (by linarith)
  have hPowEqBy_438 : x ^ a * x ≤ carrierInProof_14 := by
    rw [hOneStrictBound_2, ← Real.rpow_add_one (by linarith : x ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le hx1Impl ha1Impl
  have inlInr : (N₀ : ℝ) ≤ carrierInProof_14 ^ 26 := by
    have hN : N₀ = ⌈carrierInProof_14 ^ 25⌉₊ := by rw [hw.hProdIdentity, hw.hArtinLSeriesIdentity]; rfl
    have hlt := Nat.ceil_lt_add_one (pow_nonneg hPowEqInvAnti 25)
    have hp : 1 ≤ carrierInProof_14 ^ 25 := one_le_pow₀ (by linarith)
    have hmarkedImpl := mul_le_mul_of_nonneg_left hNInProof_6 (by linarith : (0 : ℝ) ≤ carrierInProof_14 ^ 25)
    have memComplSingletonIff_7 : carrierInProof_14 ^ 26 = carrierInProof_14 ^ 25 * carrierInProof_14 := pow_succ carrierInProof_14 25
    rw [hN]
    linarith
  have hκ : (κ : ℝ) ≤ carrierInProof_14 ^ (2 * ⌈A₁⌉₊ + 1) := by
    have hk : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊ := by rw [hw.hPowIdentity]; rfl
    have hinv : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hx0, inv_inv]
    have hA0Impl : (0 : ℝ) ≤ ⌈A₁⌉₊ := Nat.cast_nonneg _
    have hasCompactSupportInProof_5 : A₁ ≤ ⌈A₁⌉₊ := Nat.le_ceil A₁
    have hy1 : 1 ≤ x ^ A₁ := Real.one_le_rpow hx1Impl (by linarith [h0.hLe_31])
    have hy : x ^ A₁ ≤ carrierInProof_14 ^ ⌈A₁⌉₊ := by
      calc x ^ A₁ ≤ x ^ (hasDerivAtGtAeval a * ⌈A₁⌉₊) :=
            Real.rpow_le_rpow_of_exponent_le hx1Impl
              (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ hasDerivAtGtAeval a - 1) hA0Impl,
                (by ring : hasDerivAtGtAeval a * ⌈A₁⌉₊ = (hasDerivAtGtAeval a - 1) * ⌈A₁⌉₊ + ⌈A₁⌉₊)])
        _ = (x ^ hasDerivAtGtAeval a) ^ ⌈A₁⌉₊ := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
        _ = carrierInProof_14 ^ ⌈A₁⌉₊ := by rw [hOneStrictBound_2]
    have hy2 : (x ^ A₁) ^ 2 ≤ (carrierInProof_14 ^ ⌈A₁⌉₊) ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
    have hlt := Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.2 (Real.rpow_nonneg hx0 (-A₁))) 2)
    rw [← hk, hinv] at hlt
    have hP0 : 0 ≤ (carrierInProof_14 ^ ⌈A₁⌉₊) ^ 2 := by positivity
    have hmarkedImpl := mul_le_mul_of_nonneg_left hNInProof_6 hP0
    have hPowEqOneLePow_57 : 1 ≤ (x ^ A₁) ^ 2 := one_le_pow₀ hy1
    have e : carrierInProof_14 ^ (2 * ⌈A₁⌉₊ + 1) = (carrierInProof_14 ^ ⌈A₁⌉₊) ^ 2 * carrierInProof_14 := by
      rw [pow_succ, mul_comm 2 ⌈A₁⌉₊, pow_mul]
    linarith
  have hLr : (L : ℝ) * (r + 1) ≤ carrierInProof_14 :=
    le_trans (mul_le_mul h0.hLe_5 hr (by positivity) (Real.rpow_nonneg hx0 _)) hPowEqBy_438
  have hM2 : (L : ℝ) * (r + 1) * N₀ * κ ≤ hOneNeZero := by
    calc (L : ℝ) * (r + 1) * N₀ * κ ≤ carrierInProof_14 * carrierInProof_14 ^ 26 * carrierInProof_14 ^ (2 * ⌈A₁⌉₊ + 1) :=
          mul_le_mul (mul_le_mul hLr inlInr (by positivity) hPowEqInvAnti) hκ (by positivity)
            (mul_nonneg hPowEqInvAnti (pow_nonneg hPowEqInvAnti _))
      _ = carrierInProof_14 ^ (2 * ⌈A₁⌉₊ + 28) := by ring
      _ ≤ carrierInProof_14 ^ kkImpl C A₁ := pow_le_pow_right₀ (by linarith) hK
      _ = hOneNeZero := hTBound_3.symm
  have hValueNonneg_67 : 1 ≤ hOneNeZero := by linarith
  have hM3 : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ hOrder_17 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ hOneNeZero * hOneNeZero :=
          mul_le_mul hM2 (hr.trans (f1.trans hAddEqValuation_2)) (by positivity) (by linarith)
      _ = hOneNeZero ^ 2 := by ring
      _ ≤ hOneNeZero ^ kkImpl C A₁ := pow_le_pow_right₀ hValueNonneg_67 hK2
      _ = hOrder_17 := hPowEqLeTrans.symm
  have hP : nEq_2 ≤ x ^ depInProof_5 C A₁ a := hNInProof_25
  have hLe_80 : η⁻¹ ≤ carrierInProof_14 := hPowBound_98.trans hPowEqBy_455
  have hx2Impl : x ≤ hOneNeZero := f1.trans hAddEqValuation_2
  have hx3 : x ≤ hOrder_17 := hx2Impl.trans hAddEqValuation_4
  have hPowLeX_3 : x ≤ nEq_2 := hx3.trans hNInProof_26
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine powLePowLeftRpowMul hLeTransIdentity_6 f1 (hAddEqValuation_2.trans (hAddEqValuation_4.trans (hNInProof_26.trans hP))) hDepEqBy_5 hW.tEqLeSelfPowLe ?_ hLe_80 hValueNonneg_21
      h0.hLe_3 (logInProof_151.trans f1) (hhT.trans f1) hn2
    push_cast
    exact le_trans (mul_le_mul h0.hLe_5 hm (by positivity) (Real.rpow_nonneg hx0 _)) hPowEqBy_438
  · exact powLePowLeftRpowMul hLeTransIdentity_6 hx2Impl (hAddEqValuation_4.trans (hNInProof_26.trans hP)) hDepEqBy_5 hW.tEqLeSelfPowLe (by exact_mod_cast hM2)
      (hLe_80.trans hAddEqValuation_2) hValueNonneg_21 h0.hLe_3 (logInProof_151.trans hx2Impl) (hhT.trans hx2Impl) hn2
  · exact powLePowLeftRpowMul hLeTransIdentity_6 hx3 (hNInProof_26.trans hP) hDepEqBy_5 hW.tEqLeSelfPowLe (by exact_mod_cast hM3)
      (hLe_80.trans (hAddEqValuation_2.trans hAddEqValuation_4)) hValueNonneg_21 h0.hLe_3 (logInProof_151.trans hx3) (hhT.trans hx3) hn2
  · exact powLePowLeftRpowMul hLeTransIdentity_6 hPowLeX_3 hP hDepEqBy_5 hW.tEqLeSelfPowLe hNInProof_14
      (hLe_80.trans (hAddEqValuation_2.trans (hAddEqValuation_4.trans hNInProof_26))) hValueNonneg_21 h0.hLe_3 (logInProof_151.trans hPowLeX_3) (hhT.trans hPowLeX_3) hn2

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
