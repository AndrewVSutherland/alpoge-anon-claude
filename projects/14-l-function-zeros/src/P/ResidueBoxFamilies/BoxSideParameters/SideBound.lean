module
public import P.ResidueBoxFamilies.BoxSideParameters.Small

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2

private theorem powBoundInProof_1523 {y a b c d o : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha : a * y ≤ 1) (hb0Impl : 0 ≤ b) (hb : b * y ≤ 1) (hc0 : 0 ≤ c) (hc : c * y ≤ 1) (hd0Impl : 0 ≤ d)
    (hd : d * y ≤ 1) (ho : o ≤ y ^ 140) :
    a * o + y ^ 180 ≤ y ^ 120 ∧
    b * (a * o + y ^ 180) + y ^ 180 ≤ y ^ 120 / 2 ∧
    c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ y ^ 120 ∧
    10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ y ^ 130 := by
  have hy1 : y ≤ 1 := by linarith
  have hp : ∀ m n : ℕ, m ≤ n → y ^ n ≤ y ^ m := fun m n h => pow_le_pow_of_le_one hy0.le hy1 h
  have hpos : ∀ n : ℕ, 0 ≤ y ^ n := fun n => pow_nonneg hy0.le n
  have finsuppSingle_53 : ∀ n : ℕ, 1 ≤ n → y ^ n ≤ 1 / 100 := fun n hn => (hp 1 n hn).trans (by rw [pow_one]; exact hy)
  have hK : a * o + y ^ 180 ≤ 2 * y ^ 139 := by
    have h1 : a * o ≤ y ^ 139 := by
      calc a * o ≤ a * y ^ 140 := mul_le_mul_of_nonneg_left ho ha0
        _ = (a * y) * y ^ 139 := by ring
        _ ≤ 1 * y ^ 139 := mul_le_mul_of_nonneg_right ha (hpos 139)
        _ = y ^ 139 := one_mul _
    have h2 := hp 139 180 (by norm_num)
    linarith
  have hU : b * (a * o + y ^ 180) + y ^ 180 ≤ 3 * y ^ 138 := by
    have h1 : b * (a * o + y ^ 180) ≤ 2 * y ^ 138 := by
      calc b * (a * o + y ^ 180) ≤ b * (2 * y ^ 139) := mul_le_mul_of_nonneg_left hK hb0Impl
        _ = 2 * ((b * y) * y ^ 138) := by ring
        _ ≤ 2 * (1 * y ^ 138) := by
          have := mul_le_mul_of_nonneg_right hb (hpos 138)
          linarith
        _ = 2 * y ^ 138 := by ring
    have h2 := hp 138 180 (by norm_num)
    linarith
  have hS : c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ 5 * y ^ 137 := by
    have h2 := hp 138 180 (by norm_num)
    calc c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ c * (5 * y ^ 138) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 5 * ((c * y) * y ^ 137) := by ring
      _ ≤ 5 * (1 * y ^ 137) := by
          have := mul_le_mul_of_nonneg_right hc (hpos 137)
          linarith
      _ = 5 * y ^ 137 := by ring
  have hF : 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ 60 * y ^ 136 := by
    have h2 := hp 137 180 (by norm_num)
    calc 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180)
        ≤ 10 * d * (6 * y ^ 137) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 60 * ((d * y) * y ^ 136) := by ring
      _ ≤ 60 * (1 * y ^ 136) := by
          have := mul_le_mul_of_nonneg_right hd (hpos 136)
          linarith
      _ = 60 * y ^ 136 := by ring
  have hPowEqFieldSimp_5 : y ^ 139 = y ^ 19 * y ^ 120 := by ring
  have hAddIdentity_74 : y ^ 138 = y ^ 18 * y ^ 120 := by ring
  have hCardEqAddMem : y ^ 137 = y ^ 17 * y ^ 120 := by ring
  have e6 : y ^ 136 = y ^ 6 * y ^ 130 := by ring
  have hMulLeMulOfNonnegRightIdentity_43 := mul_le_mul_of_nonneg_right (finsuppSingle_53 19 (by norm_num)) (hpos 120)
  have hMulLeMulOfNonnegRightIdentity_51 := mul_le_mul_of_nonneg_right (finsuppSingle_53 18 (by norm_num)) (hpos 120)
  have hMulLeMulOfNonnegRightIdentity_45 := mul_le_mul_of_nonneg_right (finsuppSingle_53 17 (by norm_num)) (hpos 120)
  have synthInstanceCheckSynthOrder := mul_le_mul_of_nonneg_right (finsuppSingle_53 6 (by norm_num)) (hpos 130)
  have hNInProof_10 := hpos 120
  have hNInProof_8 := hpos 130
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hPowEqFieldSimp_5] at hK; linarith
  · rw [hAddIdentity_74] at hU; linarith
  · rw [hCardEqAddMem] at hS; linarith
  · rw [e6] at hF; linarith

theorem sideBound_5 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ sideBound_14 : ℕ, ∀ padicIntDistinct : ℕ, sideBound_14 ≤ padicIntDistinct → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), SideAddBoundMGeSideData C cp ϑ A₁ a x η n m L side →
    ∀ (subringMvPolynomial_2 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (carrierInProof_14 hOneNeZero hOrder_17 nEq_2 : ℝ),
    SearchProcedureCarrier C cp A₁ a x η n m side subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 →
    ∀ (T h Y E ρ o ε U δ : ℝ), LogAckBoundSideData padicIntDistinct B x a n T h Y E ρ o ε U δ →
      (sqrtInProof_7 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (sqrtInProof C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2) ∧
      (sqrtInProof_6 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (10 * Real.sqrt N'' * (sqrtInProof_6 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈100 * depInProof_5 C A₁ a⌉₊ + 600, ?_⟩
  intro padicIntDistinct algebraMapInProof_149 B
  obtain ⟨x₁, hx₁⟩ := sideBound C cp ϑ A₁ a
  refine ⟨max x₁ 100, ?_⟩
  intro x hx η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, h12, h23, ltTransPolynomialIdentityLt, hPowEqBy_24, hHNInProof_10, -, -, -, -, hN', hNLeM, -, -, hnx, hAddNeZero, -, -, hValueNonneg_34, -⟩ :=
    hx₁ x (le_of_max_le_left hx) η n m L side h0 subringMvPolynomial_2 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ carrierInProof_14 hOneNeZero hOrder_17 nEq_2 hw
  have hLeTransIdentity_6 : (100 : ℝ) ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith
  have hPowEqPowLePowRight_10 : (600 : ℝ) ≤ padicIntDistinct := by exact_mod_cast (show 600 ≤ padicIntDistinct by omega)
  have setInProof_2 : 100 * depInProof_5 C A₁ a ≤ padicIntDistinct :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈100 * depInProof_5 C A₁ a⌉₊ ≤ padicIntDistinct by omega))
  have hT := hW.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ T := le_trans (one_le_pow₀ hx1) hT
  have hT0Impl : 0 ≤ T := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = T ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have hRpowPosOfPosIdentity_2 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos (by linarith) _
  have hP : x ^ depInProof_5 C A₁ a ≤ s ^ 2 := by
    have h1 := powBoundInProof_200 (s := 1 / 100) hT hx1 (by norm_num) (show depInProof_5 C A₁ a ≤ padicIntDistinct * (1 / 100) by linarith)
    have h2 : s ^ 2 = T ^ (1 / 100 : ℝ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
    rw [h2]; exact h1
  have hxs : (100 : ℝ) ≤ s := by
    have h1 := powBoundInProof_200 (k := 1) (s := 1 / 200) hT hx1 (by norm_num) (by linarith)
    rw [Real.rpow_one] at h1
    rw [hs]; linarith
  have hx3 : x ^ 3 ≤ s := by
    have h1 := powBoundInProof_200 (k := ((3 : ℕ) : ℝ)) (s := 1 / 200) hT hx1 (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hs]; exact h1
  have key : ∀ u : ℝ, u ≤ s → u * s⁻¹ ≤ 1 := by
    intro u hu
    rw [← mul_inv_cancel₀ hRpowPosOfPosIdentity_2.ne']
    exact mul_le_mul_of_nonneg_right hu (inv_nonneg.2 hRpowPosOfPosIdentity_2.le)
  have hsq : ∀ v : ℝ, v ≤ s ^ 2 → Real.sqrt v ≤ s := fun v hvImpl =>
    (Real.sqrt_le_sqrt hvImpl).trans_eq (Real.sqrt_sq hRpowPosOfPosIdentity_2.le)
  have hPowEqBy_724 : ((N₀ : ℝ) * κ) ≤ s ^ 2 := by
    push_cast at hHNInProof_10; linarith
  have hPowIdentity_54 : (N' : ℝ) ≤ s ^ 2 := by linarith
  have hNIdentity_5 : (N'' : ℝ) ≤ s ^ 2 := by linarith
  have hrx : (r : ℝ) ≤ x := by
    have : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast hAddNeZero
    push_cast at this
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have hcomapImpl := h0.hOneLeC
  have hb : C * (r : ℝ) ^ 2 ≤ s := by
    have h1 : C * (r : ℝ) ^ 2 ≤ x * x ^ 2 :=
      mul_le_mul hValueNonneg_34 (pow_le_pow_left₀ (Nat.cast_nonneg r) hrx 2) (by positivity) (by linarith)
    have h2 : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have comapIffValuation : ∀ (k : ℕ) (q : ℝ), q = k / 200 → T ^ (-q) = s⁻¹ ^ k := by
    intro k q hq
    rw [hq, inv_pow, ← Real.rpow_natCast, hs, ← Real.rpow_mul hT0Impl,
      show (1 / 200 : ℝ) * k = k / 200 by ring, Real.rpow_neg hT0Impl]
  have e6 := comapIffValuation 120 (6 / 10) (by norm_num)
  have e7Impl := comapIffValuation 140 (7 / 10) (by norm_num)
  have intermediateFieldIndepConditionMap := comapIffValuation 180 (9 / 10) (by norm_num)
  have hAddEqValuation := comapIffValuation 130 (13 / 20) (by norm_num)
  have ho := hW.powBoundInProof_47
  rw [e7Impl] at ho
  have hy : s⁻¹ ≤ 1 / 100 := by
    calc s⁻¹ = 1 / s := (one_div s).symm
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hxs
  simp only [sqrtInProof_6, sqrtInProof, sqrtInProof_7]
  rw [e6, intermediateFieldIndepConditionMap, hAddEqValuation]
  exact powBoundInProof_1523 (inv_pos.2 hRpowPosOfPosIdentity_2) hy (Real.sqrt_nonneg _) (key _ (hsq _ hPowEqBy_724))
    (mul_nonneg (by linarith) (by positivity)) (key _ hb) (Real.sqrt_nonneg _) (key _ (hsq _ hPowIdentity_54))
    (Real.sqrt_nonneg _) (key _ (hsq _ hNIdentity_5)) ho

end ArtinLSeries.RampProfiles.NSideTheory.NSideTheory_2
