module
public import P.ResidueBoxFamilies.BoxSideParameters.SideN2
public import P.ResidueBoxFamilies.BoxSideParameters.Small

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

theorem sideBound_13 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ sideBound_14 : ℕ, ∀ padicIntDistinct : ℕ, sideBound_14 ≤ padicIntDistinct → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogAckBoundSideData padicIntDistinct B x a n T h Y E ρ o ε U δ →
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T) ∧
      (U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T) ∧
      (C * (artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) + 1) ≤ subringMvPolynomial_2 * (E + n ^ 2)) := by
  intro C cp ϑ A₁ a c
  refine ⟨3000, fun padicIntDistinct algebraMapInProof_149 B => ?_⟩
  by_cases hValuePos_4 : 0 < ϑ
  swap
  · refine ⟨0, fun x _ η n m L side H0 => ?_⟩
    exact absurd H0.hValuePos_18 hValuePos_4
  obtain ⟨algebraMapIdentity_13, hxF⟩ := sideBound C cp ϑ A₁ a
  obtain ⟨periodPairWeierstrassP_2, hxL⟩ := logBound_97 4 ϑ hValuePos_4
  refine ⟨|algebraMapIdentity_13| + |periodPairWeierstrassP_2| + 320000 * c + 160, ?_⟩
  intro x hx η n m L side H0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 W T h Y E ρ o ε U δ valuationConditionInsertUniv
  have hSubalgebraEqLeTrans_6 : algebraMapIdentity_13 ≤ x := by linarith [le_abs_self algebraMapIdentity_13, abs_nonneg periodPairWeierstrassP_2, abs_nonneg algebraMapIdentity_13]
  have hLeAbsSelfIdentity_3 : periodPairWeierstrassP_2 ≤ x := by linarith [le_abs_self periodPairWeierstrassP_2, abs_nonneg periodPairWeierstrassP_2, abs_nonneg algebraMapIdentity_13]
  have hxc : 320000 * (c : ℝ) + 160 ≤ x := by linarith [abs_nonneg periodPairWeierstrassP_2, abs_nonneg algebraMapIdentity_13]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hCardBound_12, hn1, hAddNeZero, -, hMLeR_2, hValueNonneg_34, -⟩ :=
    hxF x hSubalgebraEqLeTrans_6 η n m L side H0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 W
  obtain ⟨hLogLePow_17, -, -⟩ := hxL x hLeAbsSelfIdentity_3
  have hx1 : 1 ≤ x := H0.hOneLeX
  have hx0 : 0 < x := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hcomapImpl : 1 ≤ C := H0.hOneLeC
  have hcp : 0 < cp := H0.hCpPos
  have coefficientNormInProof : 1 ≤ T := (one_le_pow₀ hx1).trans valuationConditionInsertUniv.tEqLeSelfPowLe
  have hT0Impl : 0 < T := by linarith
  have algebraMapInProof_149 : (3000 : ℝ) ≤ padicIntDistinct := by exact_mod_cast algebraMapInProof_149
  have hu : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h := powBoundInProof_200 (k := 1) (s := 1 / 2000) valuationConditionInsertUniv.tEqLeSelfPowLe hx1 (by norm_num) (by linarith)
    simpa using h
  set u := T ^ (1 / 2000 : ℝ) with starProjectionInProof
  have hu0 : 0 < u := by linarith
  have htu : T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [starProjectionInProof, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hLogBound_37 : Real.log T ≤ 2000 * u := by
    have h1 : Real.log u = (1 / 2000) * Real.log T := by rw [starProjectionInProof, Real.log_rpow hT0Impl]
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have hLogEqLogNonneg_5 : 0 ≤ Real.log T := Real.log_nonneg coefficientNormInProof
  have hl2Impl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogEqLogNonneg_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eq' := Nat.cast_nonneg _
  have hnx : (n : ℝ) ≤ x := by linarith
  have hrn : (r : ℝ) ≤ n := by
    have : r ≤ n := by omega
    exact_mod_cast this
  have heq : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [W.eq_eq]; omega
    exact_mod_cast this
  have aevalEqEvalEval : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r ≤ 4 * x ^ 2 := by
    have h1 : side * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left hl2Impl hs0
      linarith
    have h2 : eq' * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left hl2Impl he0
      linarith
    have h3 : C * n ≤ x * x := mul_le_mul hValueNonneg_34 hnx hn0Impl hx0.le
    have h4 : C * r ≤ x * x := mul_le_mul hValueNonneg_34 (hrn.trans hnx) hr0 hx0.le
    have hxx : x ≤ x * x := by
      have := mul_le_mul_of_nonneg_left hx1 hx0.le
      linarith
    have hsq : x ^ 2 = x * x := by ring
    linarith
  have hx3 : x ^ 3 ≤ u ^ 2 := by
    rw [← htu]
    have h := powBoundInProof_200 (k := 3) (s := 1 / 1000) valuationConditionInsertUniv.tEqLeSelfPowLe hx1 (by norm_num) (by linarith)
    have h' : x ^ (3 : ℝ) = x ^ 3 := by norm_num
    rwa [h'] at h
  have hPowEqBy_120 : 4 * x ^ 2 ≤ u ^ 2 / 40 := by
    have h := mul_le_mul_of_nonneg_right (show (160 : ℝ) ≤ x by linarith) (sq_nonneg x)
    have h' : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have logInProof_162 : 4 * c * Real.log T ≤ u ^ 2 / 40 := by
    have h1 : 4 * c * Real.log T ≤ 4 * c * (2000 * u) := by
      apply mul_le_mul_of_nonneg_left hLogBound_37; positivity
    have h2 : 320000 * (c : ℝ) ≤ u := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    have h4 : u * u = u ^ 2 := by ring
    linarith
  have hS : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r + 4 * c * Real.log T ≤
      T ^ (1 / 1000 : ℝ) / 20 := by rw [htu]; linarith
  have hU := valuationConditionInsertUniv.arithmeticAllDegreesFormLe
  have shortInProof_3 : 0 ≤ C * n := by positivity
  have hCr : 0 ≤ C * r := by positivity
  have hslImpl : 0 ≤ side * Real.log 2 := by positivity
  have hOneIdentity_13 : 0 ≤ eq' * Real.log 2 := by positivity
  have hclImpl : 0 ≤ c * Real.log T := by positivity
  have ht0Impl : 0 ≤ T ^ (1 / 1000 : ℝ) := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by
    have h := H0.hNBound
    have : (1 : ℝ) ≤ x ^ ϑ := Real.one_le_rpow hx1 hValuePos_4.le
    linarith
  have hε := valuationConditionInsertUniv.cardDepLe
  have isNilpotentInProof_21 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    rw [Real.rpow_neg hn0Impl, Real.rpow_two] at hε
    have h := mul_le_mul_of_nonneg_right hε (sq_nonneg (n : ℝ))
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have hLogLeLx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hz : side * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
    have := mul_le_mul_of_nonneg_left hl2Impl hs0
    linarith [H0.distBoundBound]
  have hz0Impl : 0 ≤ side * Real.log 2 := hslImpl
  have hε0 := valuationConditionInsertUniv.hValueNonneg_6
  have naturalInProof_40 : 4 * Real.log x ^ 6 ≤ n := by linarith [H0.hNBound]
  have hIfNegIdentity : ε * n * (side * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : (side * Real.log 2) ^ 2 ≤ (2 * n * Real.log x ^ 3) ^ 2 := pow_le_pow_left₀ hz0Impl hz 2
    have h2 : ε * n * (side * Real.log 2) ^ 2 ≤ ε * n * (2 * n * Real.log x ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ε * n * (2 * n * Real.log x ^ 3) ^ 2 = (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) := by ring
    have h4 : (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) ≤ 1 * (n * n) := by
      apply mul_le_mul isNilpotentInProof_21 (mul_le_mul_of_nonneg_left naturalInProof_40 hn0Impl) (by positivity) (by norm_num)
    rw [h3] at h2
    have h5 : (1 : ℝ) * (n * n) = (n : ℝ) ^ 2 := by ring
    linarith
  set submoduleInProof_3 : ℝ := E + n ^ 2 with hWt
  have hE0 := valuationConditionInsertUniv.hENonneg
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hLeTransIdentity_3
  have hW1Impl : 1 ≤ submoduleInProof_3 := by linarith
  have hq0Impl : 0 ≤ ((m : ℝ) + 1) / (r + 1) := by positivity
  have hinImpl : E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 ≤ 3 * submoduleInProof_3 := by linarith
  have hLogEqAddNonneg : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  set P : ℝ := 12 * C / cp with hP
  have hP0 : 0 ≤ P := by positivity
  have hX1 : X₁ C n m r side E ε ≤ P * submoduleInProof_3 := by
    unfold X₁
    have h1 : ((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
        4 / cp * (3 * submoduleInProof_3) := mul_le_mul hMLeR_2 hinImpl hLogEqAddNonneg (by positivity)
    have h2 : C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) ≤
        C * (4 / cp * (3 * submoduleInProof_3)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : C * (4 / cp * (3 * submoduleInProof_3)) = P * submoduleInProof_3 := by rw [hP]; field_simp; ring
    calc C * (((m : ℝ) + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)
        = C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by ring
      _ ≤ P * submoduleInProof_3 := h2.trans h3.le
  have hSubmoduleIdentity_152 : (n : ℝ) ^ 2 ≤ submoduleInProof_3 := by linarith
  have hValuePos_32 : ∀ X K : ℝ, X ≤ K * submoduleInProof_3 → artinLSeries_9 C n X ≤ C * (K + 1) * submoduleInProof_3 := by
    intro X K hX
    unfold artinLSeries_9
    have : X + n ^ 2 ≤ (K + 1) * submoduleInProof_3 := by linarith
    calc C * (X + n ^ 2) ≤ C * ((K + 1) * submoduleInProof_3) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (K + 1) * submoduleInProof_3 := by ring
  have hA1 := hValuePos_32 _ _ hX1
  have hA2 := hValuePos_32 _ _ hA1
  have hfin : C * (artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * submoduleInProof_3 := by
    have : artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) + 1 ≤ (C * (C * (P + 1) + 1) + 1) * submoduleInProof_3 := by linarith
    calc C * (artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) + 1) ≤ C * ((C * (C * (P + 1) + 1) + 1) * submoduleInProof_3) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (C * (C * (P + 1) + 1) + 1) * submoduleInProof_3 := by ring
  have hcoefImpl : C * (C * (C * (P + 1) + 1) + 1) ≤ subringMvPolynomial_2 := by
    rw [W.hProdGtIdentity]
    unfold prodGt
    have hc4Impl : (0 : ℝ) ≤ ofNatCond C := Nat.cast_nonneg _
    have hC3 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hcomapImpl (by norm_num)
    have submoduleMatrix_8 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hcomapImpl (by norm_num)
    have submoduleMatrix_21 : C ≤ C ^ 4 := by
      have := pow_le_pow_right₀ hcomapImpl (show 1 ≤ 4 by norm_num)
      simpa using this
    have hexpImpl : C * (C * (C * (P + 1) + 1) + 1) = 12 * C ^ 4 * (1 / cp) + C ^ 3 + C ^ 2 + C := by
      rw [hP]; field_simp
    have hSide_3 : 0 ≤ 1 / cp := by positivity
    have hPeriodPairDistinct : 0 ≤ C ^ 4 := by positivity
    have hPowIdentity_838 : 0 ≤ C ^ 4 * (1 / cp) := by positivity
    rw [hexpImpl]
    linarith
  calc C * (artinLSeries_9 C n (artinLSeries_9 C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * submoduleInProof_3 := hfin
    _ ≤ subringMvPolynomial_2 * submoduleInProof_3 := mul_le_mul_of_nonneg_right hcoefImpl (by linarith)

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
