module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.GaloisShiftParameters.LogBound
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

set_option maxHeartbeats 800000 in
theorem logLogCondition : ∀ (c₂ : ℝ) (cG cS : ℕ), ArtinLSeriesCondition_14 1 c₂ cG →
    ∀ (ϑ A a₄ CutOutInWeightContainsSpecial : ℝ) (K countableAlgebraicNumbers : ℕ), 0 < ϑ → 6 ≤ K → A + 1 ≤ K → 3 * K ≤ a₄ →
    1000 * (⌈a₄⌉₊ + cG + cS + 3 * K + 20) ≤ countableAlgebraicNumbers →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), sc.n = n → x ^ countableAlgebraicNumbers ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → LogCondition_9 w sc h η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ G' : ℕ) (subalgebraInProof_29 : ℝ), r ≤ n → 1 ≤ N → 1 ≤ M' → AddMonoidAlgebraCondition η g → (∀ t k, g t k ≤ r) →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ →
      ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 → K * max c₂ 0 / Real.log 2 * Real.log x ≤ G' →
      (r + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      subalgebraInProof_29 ≤ CutOutInWeightContainsSpecial * n ^ 3 →
      padicAlgCl cG (x ^ K) sc h η (Fintype.card (Fin N × Fin M') * (r + 1)) →
      MvPolynomialMatrixCarrier_2 w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (fun s => e₀ + (G' + 1) * s) subalgebraInProof_29 n
        (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-(K * c₂))) →
      ∃ (EsImpl : ℕ) (E ρ o ε : ℝ), (q : ℝ) * sc.T ^ 10 ≤ 2 ^ EsImpl ∧ (2 : ℝ) ^ EsImpl ≤ 2 * q * sc.T ^ 10 ∧
        0 ≤ E ∧ E ≤ max subalgebraInProof_29 0 + 1 ∧ E ≤ x ^ 6 ∧ 0 ≤ ρ ∧ ρ ≤ x ^ a₄ ∧ 0 ≤ o ∧ o ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ ε ∧ ε ≤ x ^ (-(A + 1)) ∧
        Nonempty (MvPolynomialMatrixCarrier_2 w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (artinLSeries_16 e₀ EsImpl) E ρ o ε) := by
  intro c₂ cG cS hG ϑ A a₄ CutOutInWeightContainsSpecial K countableAlgebraicNumbers hValuePos_4 hScInProof_4 hAK hHahnSeriesIdentity_3 hBoundedDegreeIdentity_3 B
  obtain ⟨x₁, hx₁⟩ := logBound_239
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hValuePos_4).eventually_ge_atTop ((cG : ℝ) + cS + 2))
  refine ⟨max (max x₁ x₂) (max (10 ^ 9) (max (|CutOutInWeightContainsSpecial| + 1) (10 * |B| + 1))), ?_⟩
  intro x hx η hη n hn1 hn2 w sc h hsn hT hY0Impl hTY hSubmoduleDepMembership hSup q _ hq2Impl hq3 r N M' g e₀ G' subalgebraInProof_29 hr hN hM' sizesInProof_7 hg
    hNM hmodImpl hG' he₀ hEcImpl hMaxEqBy_2 S
  obtain ⟨⟨hWithTopIdentity, hx₂'⟩, hxb, hxK, hxB⟩ :
      (x₁ ≤ x ∧ x₂ ≤ x) ∧ (10 : ℝ) ^ 9 ≤ x ∧ |CutOutInWeightContainsSpecial| + 1 ≤ x ∧ 10 * |B| + 1 ≤ x := by
    simpa only [max_le_iff] using hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hxb]
  have hx0 : (0 : ℝ) < x := by linarith only [hx1]
  have hLogEqLogNonneg_20 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogLeLx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith only [])
  have hAddIdentity_303 : (1000 : ℝ) * ((⌈a₄⌉₊ : ℝ) + cG + cS + 3 * K + 20) ≤ countableAlgebraicNumbers := by exact_mod_cast hBoundedDegreeIdentity_3
  have hLeCeilIdentity_9 : a₄ ≤ (⌈a₄⌉₊ : ℝ) := Nat.le_ceil a₄
  have hCastNonnegIdentity_47 : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have hAlgebraMapDistinct_3 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hByIdentity_586 : (20000 : ℝ) ≤ countableAlgebraicNumbers := by
    linarith only [hAddIdentity_303, (Nat.cast_nonneg ⌈a₄⌉₊ : (0 : ℝ) ≤ ⌈a₄⌉₊), hCastNonnegIdentity_47, hAlgebraMapDistinct_3, hK0]
  have hRpowAdd_2 : countableAlgebraicNumbers ≠ 0 := by omega
  have hEvalGtInl : x ≤ sc.T := (le_self_pow₀ hx1 hRpowAdd_2).trans hT
  have hT0Impl : 0 < sc.T := by linarith only [hEvalGtInl, hx0]
  have coefficientNormInProof : 1 ≤ sc.T := by linarith only [hEvalGtInl, hx1]
  have hValueNonneg_49 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogEqLogNonneg_46 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hLBound : Real.log 5 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith only [hEvalGtInl, hxb])
  have hl2Impl : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hLogEqLogNonneg : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLogIdentity_300 : 0 < Real.log 2 := by linarith only [hl2Impl]
  have hTB : Real.log sc.T ≤ |B| * x := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hLogEqLogNonneg_20
    have h2 : |B| * Real.log x ≤ |B| * x := mul_le_mul_of_nonneg_left hLogLeLx (abs_nonneg B)
    linarith only [h1, h2, hSubmoduleDepMembership, hTY]
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (0.95 : ℝ) ≤ 1 by norm_num))
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hrx : (r : ℝ) ≤ x := hrn.trans hnx
  have hAddIdentity_262 : (cG : ℝ) + cS + 2 ≤ n := (hx₂ x hx₂').trans hn1
  have hPowEqPolynomial : ∀ p y : ℝ, 0 ≤ y → p ≤ (countableAlgebraicNumbers : ℝ) * y → x ^ p ≤ sc.T ^ y := by
    intro p y hy hp
    calc x ^ p ≤ x ^ ((countableAlgebraicNumbers : ℝ) * y) := Real.rpow_le_rpow_of_exponent_le hx1 hp
      _ = (x ^ (countableAlgebraicNumbers : ℝ)) ^ y := Real.rpow_mul hx0.le _ _
      _ = (x ^ countableAlgebraicNumbers) ^ y := by rw [Real.rpow_natCast]
      _ ≤ sc.T ^ y := Real.rpow_le_rpow (pow_nonneg hx0.le _) hT hy
  have hTn : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → (k : ℝ) ≤ (countableAlgebraicNumbers : ℝ) * y → x ^ k ≤ sc.T ^ y := by
    intro k y hy hk
    rw [← Real.rpow_natCast]
    exact hPowEqPolynomial _ _ hy hk
  have hPowEqBy_614 : ∀ y : ℝ, 0 ≤ y → 1 ≤ (countableAlgebraicNumbers : ℝ) * y → x ≤ sc.T ^ y := by
    intro y hy hk
    simpa using hTn 1 y hy (by simpa using hk)
  have hPowEqLeSelfPow_52 : x ≤ x ^ K := le_self_pow₀ hx1 (by omega)
  have hPowEqPowLePowRight_162 : x ^ 6 ≤ x ^ K := pow_le_pow_right₀ hx1 hScInProof_4
  have hPowEqPowPos_22 : 0 < x ^ K := pow_pos hx0 K
  have hΘ : (10 : ℝ) ^ 9 ≤ x ^ K := hxb.trans hPowEqLeSelfPow_52
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have hPowEqPowNonneg_5 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
  have hxx : (10 * |B| + 1) * x ≤ x * x := mul_le_mul_of_nonneg_right hxB hx0.le
  have hPowEqBy_504 : x * x ≤ x ^ 3 := by
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := mul_le_mul_of_nonneg_left hx1 (mul_self_nonneg x)
      _ = x ^ 3 := by ring
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0Impl : (0 : ℝ) < q := by linarith only [hq1Impl]
  have hExpBound_10 : (0 : ℝ) < sc.T ^ 10 := pow_pos hT0Impl 10
  have hQ1Impl : (1 : ℝ) ≤ q * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le hq1Impl (one_le_pow₀ coefficientNormInProof)
  obtain ⟨EsImpl, hScInProof_30, hScInProof_32⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * (q * sc.T ^ 10) by linarith only [hQ1Impl])
    (show (1 : ℝ) < 2 by norm_num)
  have hLogEqBy_107 : (q : ℝ) * sc.T ^ 10 ≤ 2 ^ EsImpl := by rw [pow_succ (2 : ℝ) EsImpl] at hScInProof_32; linarith only [hScInProof_32]
  have hLogEqBy_129 : (2 : ℝ) ^ EsImpl ≤ 2 * q * sc.T ^ 10 := by rw [mul_assoc]; exact hScInProof_30
  have hLogIdentity_282 : Real.log ((2 : ℝ) ^ EsImpl) = EsImpl * Real.log 2 := Real.log_pow _ _
  have hLogEqBy_153 : (EsImpl : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
    have h1 := Real.log_le_log (pow_pos two_pos EsImpl) hLogEqBy_129
    rw [hLogIdentity_282, Real.log_mul (mul_pos two_pos hq0Impl).ne' hExpBound_10.ne', Real.log_mul two_ne_zero hq0Impl.ne',
      Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have hLogEqBy_281 : Real.log q + 10 * Real.log sc.T ≤ (EsImpl : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by linarith only [hQ1Impl]) hLogEqBy_107
    rw [hLogIdentity_282, Real.log_mul hq0Impl.ne' hExpBound_10.ne', Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have hLogEqBy_277 : (EsImpl : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    linarith only [hLogEqBy_153, hq3, hTB, hxx, hPowEqBy_504, hLogEqLogNonneg, hx1]
  have hPowEqBy_579 : (EsImpl : ℝ) ≤ 3 * x ^ 3 := by
    have := mul_le_mul_of_nonneg_left hl2Impl.le (Nat.cast_nonneg EsImpl : (0 : ℝ) ≤ EsImpl)
    linarith only [this, hLogEqBy_277, hPowEqPowNonneg_5]
  have hPowEqBy_640 : x ^ 2 ≤ EsImpl := by
    have := mul_le_mul_of_nonneg_left (hLogEqLogNonneg.le.trans (by norm_num) : Real.log 2 ≤ 1)
      (Nat.cast_nonneg EsImpl : (0 : ℝ) ≤ EsImpl)
    linarith only [this, hLogEqBy_281, hq2Impl, hValueNonneg_49]
  have hAddEqBy_111 : e₀ + (G' + 1) * r ≤ EsImpl := by
    have : ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ EsImpl := hmodImpl.trans ((hx₁ x hWithTopIdentity n hn2).trans hPowEqBy_640)
    exact_mod_cast this
  have hLeTransIdentity_172 : e₀ ≤ EsImpl := le_trans (Nat.le_add_right _ _) hAddEqBy_111
  have hlast : ∀ s, artinLSeries_16 e₀ EsImpl s ≤ EsImpl := by
    intro s
    unfold artinLSeries_16
    split_ifs <;> omega
  have hPowEqBy_314 : 2 * x ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : 2 * x ^ 3 ≤ x ^ 10 := by
      have h7 : x ≤ x ^ 7 := le_self_pow₀ hx1 (by norm_num)
      have e1 : x ^ 10 = x ^ 7 * x ^ 3 := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith only [h7, hxb]) hPowEqPowNonneg_5
    exact h1.trans (hTn 10 _ (by norm_num) (by push_cast; linarith only [hByIdentity_586]))
  have ha0 : 0 < sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hT0Impl _
  have hab : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hb : sc.T ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hT0Impl.le]
    have h10Impl : x ≤ sc.T ^ (1 / 10 : ℝ) := hPowEqBy_614 _ (by norm_num) (by linarith only [hByIdentity_586])
    have h4 : (1 / 4 : ℝ)⁻¹ ≤ sc.T ^ (1 / 10 : ℝ) := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
      linarith only [h10Impl, hxb]
    exact inv_le_of_inv_le₀ (by norm_num) h4
  have hWithTopIdentity_4 : sc.T ^ (-(3 / 5 : ℝ)) = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add hT0Impl]
    congr 1
    norm_num
  have hWithTopIdentity_3 : sc.T⁻¹ = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hT0Impl, ← Real.rpow_neg_one]
    congr 1
    norm_num
  have hMulEqOneLeMulOfOneLeOfOneLe_2 := mul_le_mul_of_nonneg_left hb ha0.le
  have hPowEqHb := mul_le_mul_of_nonneg_left (hab.trans hb) ha0.le
  have hPrimrecSuccIdentity : sc.T ^ (-(3 / 5 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 := by
    rw [hWithTopIdentity_4]
    linarith only [hMulEqOneLeMulOfOneLeOfOneLe_2, ha0]
  have hPrimrecSuccIdentity_2 : 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [hWithTopIdentity_4, hWithTopIdentity_3]
    linarith only [hMulEqOneLeMulOfOneLeOfOneLe_2, hPowEqHb, ha0]
  have hv0Impl : 0 < sc.T ^ (1 / 2000 : ℝ) := Real.rpow_pos_of_pos hT0Impl _
  have hvx : x ≤ sc.T ^ (1 / 2000 : ℝ) := hPowEqBy_614 _ (by norm_num) (by linarith only [hByIdentity_586])
  have hvv : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]
    congr 1
    norm_num
  have hlv : Real.log sc.T = 2000 * Real.log (sc.T ^ (1 / 2000 : ℝ)) := by
    rw [Real.log_rpow hT0Impl]
    ring
  have hLogIdentity_128 : Real.log (sc.T ^ (1 / 2000 : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    (Real.log_le_sub_one_of_pos hv0Impl).trans (by linarith only [])
  have hPowEqLeTrans : (x ^ K) ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [← pow_mul]
    exact hTn _ _ (by norm_num) (by push_cast; linarith only [hAddIdentity_303, hLeCeilIdentity_9, hHahnSeriesIdentity_3, hCastNonnegIdentity_47, hAlgebraMapDistinct_3, hK0])
  have hPowIdentity_633 : 10 ^ 9 * sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hvx, hxb]) hv0Impl.le
  have hw0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos hT0Impl _
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add hT0Impl, show (1 / 1000 : ℝ) + 999 / 1000 = 1 by norm_num, Real.rpow_one]
  have hPowIdentity_100 : x ≤ sc.T ^ (999 / 1000 : ℝ) := hPowEqBy_614 _ (by norm_num) (by linarith only [hByIdentity_586])
  have hOneBound_37 : sc.T ^ (1 / 1000 : ℝ) * 4 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith only [hPowIdentity_100, hxb]) hw0.le
  have hUT : sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := by
    linarith only [hsplit, hOneBound_37]
  have hU : 2 * sc.T ^ (1 / 2000 : ℝ) + (x ^ K) ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by
    linarith only [hvv, hlv, hLogIdentity_128, hPowEqLeTrans, hPowIdentity_633, hv0Impl]
  have hMkCoe : (N : ℝ) * M' ≤ x ^ a₄ := by exact_mod_cast hNM
  have hPowLeX_3 : 8 * x ≤ x ^ 4 := by
    have e1 : x ^ 4 = x ^ 3 * x := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx3, hxb]) hx0.le
  have hPowIdentity_663 : x ^ (a₄ + K + 4) = x ^ a₄ * x ^ K * x ^ 4 := by
    rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcard : (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hEncodeBoundDistinct : 0 ≤ x ^ a₄ := Real.rpow_nonneg hx0.le _
    have h1 : (N : ℝ) * M' * ((r : ℝ) + 1) ≤ x ^ a₄ * (2 * x) :=
      mul_le_mul hMkCoe (by linarith only [hrx, hx1]) (by linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) hEncodeBoundDistinct
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hPowEqPowPos_22] : (0 : ℝ) ≤ 4 * x ^ K)
    have h3 : x ^ a₄ * x ^ K * (8 * x) ≤ x ^ a₄ * x ^ K * x ^ 4 :=
      mul_le_mul_of_nonneg_left hPowLeX_3 (mul_nonneg hEncodeBoundDistinct hPowEqPowPos_22.le)
    have h4 : x ^ (a₄ + K + 4) ≤ sc.T ^ (1 / 1000 : ℝ) := hPowEqPolynomial _ _ (by norm_num) (by linarith only [hAddIdentity_303, hLeCeilIdentity_9, hCastNonnegIdentity_47, hAlgebraMapDistinct_3, hK0])
    calc (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ x ^ a₄ * (2 * x) * (4 * x ^ K) := h2
      _ = x ^ a₄ * x ^ K * (8 * x) := by ring
      _ ≤ x ^ a₄ * x ^ K * x ^ 4 := h3
      _ = x ^ (a₄ + K + 4) := hPowIdentity_663.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have listHeightLog : 0 ≤ h := le_trans (pow_pos hT0Impl cG).le hMaxEqBy_2.maxBound
  have hn3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 3
  have hKc : subalgebraInProof_29 ≤ |CutOutInWeightContainsSpecial| * x ^ 3 :=
    hEcImpl.trans ((mul_le_mul_of_nonneg_right (le_abs_self CutOutInWeightContainsSpecial) (pow_nonneg (Nat.cast_nonneg _) 3)).trans
      (mul_le_mul_of_nonneg_left hn3 (abs_nonneg _)))
  have hmax : max subalgebraInProof_29 0 ≤ |CutOutInWeightContainsSpecial| * x ^ 3 := max_le hKc (mul_nonneg (abs_nonneg _) hPowEqPowNonneg_5)
  have hModularFormEqBy : max subalgebraInProof_29 0 + 1 ≤ x ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right (hxK.trans hx3) hPowEqPowNonneg_5
    have e1 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
    rw [e1]
    linarith only [h1, hmax, hx3, hx1]
  have hinv : 1 / x ^ K ≤ 1 := (div_le_one hPowEqPowPos_22).mpr (one_le_pow₀ hx1)
  have hD : matrixMatrix_3 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) subalgebraInProof_29 ≤
      matrixMatrix_3 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max subalgebraInProof_29 0) := by
    unfold matrixMatrix_3
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg listHeightLog (Nat.cast_nonneg _)))
  obtain ⟨S₁, -⟩ := ArtinLSeries.BoxShearEstimates.mvPolynomialInProof_2.mono
    (D' := matrixMatrix_3 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max subalgebraInProof_29 0))
    hD le_rfl le_rfl le_rfl S
  have : Nonempty (Fin N × Fin M') := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have subgroupInProof_125 : (K : ℝ) * max c₂ 0 * Real.log x ≤ G' * Real.log 2 := by
    have e1 : (K : ℝ) * max c₂ 0 / Real.log 2 * Real.log x = (K * max c₂ 0 * Real.log x) / Real.log 2 := by
      ring
    rw [e1, div_le_iff₀ hLogIdentity_300] at hG'
    exact hG'
  have dvdRflAlg : (x ^ K) ^ c₂ ≤ (2 : ℝ) ^ G' := by
    rw [Real.rpow_def_of_pos hPowEqPowPos_22, Real.log_pow, ← Real.rpow_natCast (2 : ℝ) G', Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (le_max_left c₂ 0) (mul_nonneg hK0 hLogEqLogNonneg_20)
    linarith only [this, subgroupInProof_125]
  have hbEq_2 : ((r : ℝ) + 1) * Real.log 5 + ((cG : ℝ) + cS) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 := by
    push_cast at he₀
    linarith only [he₀]
  have ofNatCond : ∀ s ≤ r, e₀ + (G' + 1) * s ≤ artinLSeries_16 e₀ EsImpl s := by
    intro s hs
    unfold artinLSeries_16
    split_ifs with h0
    · subst h0
      simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G' + 1) hs) _) hAddEqBy_111
  have htFinrankBound : ((r : ℝ) + 1) * Real.log 5 + (cG : ℝ) * Real.log sc.T ≤
      (((e₀ + (G' + 1) * 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    simp only [mul_zero, add_zero]
    linarith only [hbEq_2, mul_nonneg hAlgebraMapDistinct_3 hValueNonneg_49]
  have mkHu : ∀ s ≤ r, (r : ℝ) ^ 2 * (artinLSeries_16 e₀ EsImpl s : ℝ) ≤ x ^ K := by
    intro s _
    have h1 : ((artinLSeries_16 e₀ EsImpl s : ℕ) : ℝ) ≤ EsImpl := by exact_mod_cast hlast s
    have h2 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrx 2
    have h3 : (r : ℝ) ^ 2 * (artinLSeries_16 e₀ EsImpl s : ℝ) ≤ x ^ 2 * (3 * x ^ 3) :=
      mul_le_mul h2 (h1.trans hPowEqBy_579) (Nat.cast_nonneg _) (pow_nonneg hx0.le 2)
    have h4 : x ^ 2 * (3 * x ^ 3) ≤ x ^ 6 := by
      have e1 : x ^ 6 = x * x ^ 5 := by ring
      have e2 : x ^ 2 * (3 * x ^ 3) = 3 * x ^ 5 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hxb]) (pow_nonneg hx0.le 5)
    linarith only [h3, h4, hPowEqPowLePowRight_162]
  have hAddCommIdentity_2 : x ^ (-((K : ℝ) * c₂)) ≤ (x ^ K) ^ (-c₂) :=
    le_of_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring)
  have hCardEqCardUnionLe : ∀ s ≤ r, Real.log ((2 : ℝ) ^ artinLSeries_16 e₀ EsImpl s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    have h1 : ((artinLSeries_16 e₀ EsImpl s : ℕ) : ℝ) * Real.log 2 ≤ EsImpl * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlast s) hLogIdentity_300.le
    linarith only [h1, hLogEqBy_277, hPowEqBy_314]
  have hValuationBoundIdentity_2 : ∀ s ≤ r, (r : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (e₀ + (G' + 1) * s)) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ ((e₀ + (G' + 1) * s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hLogIdentity_300.le
    linarith only [hbEq_2, h2, hLogEqLogNonneg_46]
  have hRpowAdd_3 : (cG : ℝ) ≤ n := by linarith only [hAddIdentity_262, hAlgebraMapDistinct_3]
  have hRpowAdd_6 : (cS : ℝ) ≤ n := by linarith only [hAddIdentity_262, hCastNonnegIdentity_47]
  have logInProof_151 : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) hY0Impl.le
  have hValuationBoundEqCardUnionLe : 2 * (sc.n : ℝ) * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY hCastNonnegIdentity_47
    have h2 := mul_le_mul_of_nonneg_right hRpowAdd_3 hY0Impl.le
    linarith only [h1, h2]
  have hValuationBoundEqCardUnionLe_2 : 3 * (n : ℝ) * Real.log sc.Y ≤ 3 * x ^ K := by
    have := hMaxEqBy_2.hLogBound_7
    rw [hsn] at this
    linarith only [this]
  have hLogEqBy_32 : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    have h1 : (r : ℝ) * Real.log 5 ≤ n * Real.log sc.Y :=
      mul_le_mul hrn (hLBound.trans hTY) hLogEqLogNonneg_46 (Nat.cast_nonneg _)
    have h2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y := mul_le_mul hRpowAdd_6 hTY hValueNonneg_49 (Nat.cast_nonneg _)
    linarith only [h1, h2, logInProof_151]
  have hs1 : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY hAlgebraMapDistinct_3
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) + cS ≤ 2 * n by linarith only [hAddIdentity_262, hCastNonnegIdentity_47]) hY0Impl.le
    linarith only [h1, h2]
  have hrs : r ≤ sc.n := by rw [hsn]; exact hr
  obtain ⟨S', -⟩ := hG (x ^ K) hΘ w sc h η r (Fin N × Fin M') (fun α => g α.1)
    (fun s => e₀ + (G' + 1) * s) (artinLSeries_16 e₀ EsImpl) G' (max subalgebraInProof_29 0) (n : ℝ) (sc.T ^ (-(3 / 5 : ℝ)))
    (x ^ (-((K : ℝ) * c₂))) (3 * (n : ℝ) * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T) 0
    ((r : ℝ) * Real.log 5 + cS * Real.log sc.T) hrs (fun ℓ k hk => sizesInProof_7 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k) ofNatCond
    (by simp [artinLSeries_16]) dvdRflAlg
    (by
      intro s _
      show e₀ + (G' + 1) * s + G' + 1 ≤ e₀ + (G' + 1) * (s + 1)
      exact le_of_eq (by ring))
    htFinrankBound mkHu (hnx.trans hPowEqLeSelfPow_52) (le_max_right _ _) (by linarith only [hModularFormEqBy, hPowEqPowLePowRight_162]) hAddCommIdentity_2 (Real.rpow_pos_of_pos hT0Impl _).le hPrimrecSuccIdentity hCardEqCardUnionLe hValuationBoundIdentity_2
    hValuationBoundEqCardUnionLe hValuationBoundEqCardUnionLe_2 (by linarith only []) le_rfl hU
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_46) (mul_nonneg hAlgebraMapDistinct_3 hValueNonneg_49)) hLogEqBy_32
    (hSup r hrs _ _ hs1 hUT) hMaxEqBy_2
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      linarith only [hcard])
    S₁
  refine ⟨EsImpl, max subalgebraInProof_29 0 + 1 / x ^ K, (x ^ K) ^ 3, 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹, (x ^ K) ^ (-(1 : ℝ)),
    hLogEqBy_107, hLogEqBy_129, add_nonneg (le_max_right _ _) (div_nonneg zero_le_one hPowEqPowPos_22.le), by linarith only [hinv], by linarith only [hinv, hModularFormEqBy],
    pow_nonneg hPowEqPowPos_22.le 3, ?_, add_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hT0Impl _).le)
      (inv_nonneg.mpr hT0Impl.le), hPrimrecSuccIdentity_2, Real.rpow_nonneg hPowEqPowPos_22.le _, ?_, ⟨S'⟩⟩
  · rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hHahnSeriesIdentity_3])
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hAK])

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
