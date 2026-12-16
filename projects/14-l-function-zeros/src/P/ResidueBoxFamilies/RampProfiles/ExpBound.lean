module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.CoefficientNormLeTrans
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.HjjMulNegOfNegOfPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem famIdentity_18 {Γ : Type} [Fintype Γ] (a b : ℝ≥0) (y : FamImpl w Γ) :
    FamImpl.smul a (FamImpl.smul b y) = FamImpl.smul (a * b) y := by
  apply yIdentity_10
  funext X
  simp only [FamImpl.smul, smul_smul]

theorem famEqY {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) : FamImpl.smul 1 y = y := by
  apply yIdentity_10
  funext X
  simp only [FamImpl.smul, one_smul]

theorem sqrtInProof_14 {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {y y' : FamImpl w (Box fun _ : σ => q)} {e : ℝ} (he : 0 ≤ e) (h : CondSuccCondition y y' e) :
    CondSuccCondition (famBox_5 r y) (famBox_5 r y') (r * Real.sqrt (r + 1) * e) := by
  unfold famBox_5
  refine existsEqAddOfLeIterateAddApplySubset (CondSuccCondition.comapSubmodule _ (CondSuccCondition.productSubmodules fun l : Fin (r + 1) => CondSuccCondition.smul _ h)) ?_
  have hl : ∀ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2 ≤ ((r : ℝ) * e) ^ 2 := by
    intro l
    have h1 : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le r l
    have h0 : 0 ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e := mul_nonneg (NNReal.coe_nonneg _) he
    exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right h1 he) 2
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2)
      ≤ Real.sqrt (∑ _l : Fin (r + 1), ((r : ℝ) * e) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => hl l)
    _ = r * Real.sqrt (r + 1) * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg r) he)]
        push_cast
        ring

theorem famGtSqrt_3 {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {h η : ℝ} {P : σ → MatrixInProof}
    {q Q : ℕ} [NeZero q] [NeZero Q] {D R o ε : ℝ} (st : mvPolynomialInProof_2 w sc h η P (fun _ => q) D R o ε)
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hLogLePow_13 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hjj_2 : ∀ a, w.AtTopMeasureCondition sc Q ((P a).of_applyInProof h η))
    (J : ∀ a, w.AtTopMeasureCondition sc q ((P a).of_applyInProof h η)) :
    CondSuccCondition st.y (FamImpl.productSubmodules fun a => (J a).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (ε * Real.sqrt (Fintype.card σ) + 2 / sc.T * Real.sqrt (Fintype.card σ)) := by
  have hc : ∀ a, CondSuccCondition (st.ζ a).toFamImpl (J a).toNeZeroSubmoduleZModDigitsData.toFamImpl (2 / sc.T) := by
    intro a
    obtain ⟨ζ, hζ, -⟩ := ResidueFamilyEstimates.existsOneDivInvAnti hT hLogLePow_13 (J a)
    have h1 := ResidueFamilyEstimates.coefficientNormLeTrans hQ hLogLePow_11 (hjj_2 a) (st.ζ a) ζ
    rw [hζ] at h1
    exact h1
  refine valuationStrictBound_3 st.isOpenMemTarget (existsEqAddOfLeIterateAddApplySubset (CondSuccCondition.productSubmodules hc) (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (div_nonneg (by norm_num) (le_trans (by norm_num) sc.tEqLeSelfPowLe))]
  ring


theorem logNonneg_72 {η : ℝ} (hη : 0 < η) {k : ℤ}
    (hk : 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) : 0 ≤ k ∧ k < logInProof_3 η := by
  obtain ⟨h1, h2⟩ := hk
  constructor
  · by_contra hneg
    push_neg at hneg
    have h3 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hη
    have h4 : Real.exp (k * η) < 1 := by
      have h5 := Real.exp_lt_exp.mpr h3
      rwa [Real.exp_zero] at h5
    linarith
  · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      rw [← Real.log_exp (((k : ℝ) + 1) * η)]
      exact Real.log_le_log (Real.exp_pos _) h2
    have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have h6Impl : Real.log 1.8 / η ≤ (logInProof_3 η : ℝ) := by
      unfold logInProof_3
      exact Int.le_ceil _
    have h7 : (k : ℝ) + 1 < (logInProof_3 η : ℝ) := lt_of_lt_of_le h5 h6Impl
    have h8Impl : k + 1 < logInProof_3 η := by exact_mod_cast h7
    omega

theorem matrixLog_3 {η : ℝ} (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (MatrixInProof.matrixInProof_42 g).SubringLamCondition m 0 (logInProof_3 η) := by
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [MatrixInProof.matrixInProof_42]
    by_cases h1 : j < g k <;> by_cases h2 : j' < g k <;> simp [h1, h2] <;> omega
  · simp only [MatrixInProof.matrixInProof_42]
    split_ifs <;> simp
  · simp only [MatrixInProof.matrixInProof_42]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [MatrixInProof.matrixInProof_42] at hNeInProof
    split_ifs at hNeInProof with h1
    · exact logNonneg_72 hη (hg k (by omega))
    · exact absurd rfl hNeInProof

theorem logInProof_37 {η : ℝ} (hη : 0 < η) {m r : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (matrixInProof_103 r g l).SubringLamCondition m 0 (logInProof_3 η) := by
  have hpos : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [matrixInProof_103]
    by_cases h2 : j' < g k
    · have h1 : j < g k := lt_of_le_of_lt hjj' h2
      rw [if_pos h2, if_pos h1]
      apply (div_le_div_iff_of_pos_right hpos).mpr
      have hN : 5 * r + (r - (l + j')) - (l + j' + 1 - g k) ≤ 5 * r + (r - (l + j)) - (l + j + 1 - g k) := by
        omega
      exact_mod_cast hN
    · rw [if_neg h2]
      exact zero_le'
  · simp only [matrixInProof_103]
    split_ifs
    · rw [div_le_one hpos]
      have hN : 5 * r + (r - (l + j)) - (l + j + 1 - g k) ≤ 10 * r := by omega
      exact_mod_cast hN
    · exact zero_le_one
  · simp only [matrixInProof_103]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [matrixInProof_103] at hNeInProof
    split_ifs at hNeInProof with h1
    · exact logNonneg_72 hη (hg k (by omega))
    · exact absurd rfl hNeInProof

theorem expBound_8 {r C C₄ ε o h T s t u v v₁ τ : ℝ} (hr : 1 ≤ r) (hValueNonneg_45 : 1 ≤ C₄) (hC : 2 * C₄ ≤ C)
    (hε : 0 ≤ ε) (ho : 0 ≤ o) (hs : 1 ≤ s) (ht : 1 ≤ t) (hT : 0 < T) (hh : 0 < h) (hu : u ≤ τ)
    (hLe_103 : 1 / T ≤ τ) (hLe_125 : 1 / h ≤ τ) (hτ : 100 * τ ≤ v) (hv₁ : 100 * v₁ ≤ v) (hValueNonneg_103 : 0 ≤ v₁) :
    (10 * r)⁻¹ * (3 * (4 * (C₄ * r ^ 2 * o + u) + 4 / (2 / 5 * h)) +
        3 * (4 * (r * t * (ε * s + 2 / T * s)) + 2 / (2 / 5 * h)) + v₁ * (s * t)) ≤
      (C * ε + C * r ^ 2 * o + v) * (s * t) := by
  have hr0 : 0 < r := by linarith
  have hP : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs ht
  have inlInProof_57 : 0 ≤ τ := le_trans (by positivity) hLe_103
  have hh1Impl : 4 / (2 / 5 * h) = 10 * (1 / h) := by field_simp <;> ring
  have hh2Impl : 2 / (2 / 5 * h) = 5 * (1 / h) := by field_simp <;> ring
  have hT2Impl : 2 / T * s = 2 * (1 / T) * s := by ring
  rw [hh1Impl, hh2Impl, hT2Impl, inv_mul_le_iff₀ (by positivity)]
  have hC0Impl : 0 ≤ C := by linarith
  have hLeMinIdentity : 0 ≤ s * t := by linarith
  have hx1 : 12 * (C₄ * r ^ 2 * o) ≤ 10 * r * (C * r ^ 2 * o) * (s * t) := by
    have h1a : C ≤ r * C := le_mul_of_one_le_left hC0Impl hr
    have h1b : r * C ≤ r * C * (s * t) := le_mul_of_one_le_right (by positivity) hP
    have h1 : 12 * C₄ ≤ 10 * r * C * (s * t) := by nlinarith
    have h2 : 0 ≤ r ^ 2 * o := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]
  have hx2 : 12 * r * t * ε * s ≤ 10 * r * (C * ε) * (s * t) := by
    have h1 : 0 ≤ r * ε * (s * t) := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 10 * C - 12 by linarith) h1]
  have hx3 : 24 * r * t * (1 / T) * s ≤ 24 * r * τ * (s * t) := by
    have h1 : 0 ≤ r * (s * t) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hLe_103) h1]
  have hPowLeX_3 : 12 * u + 30 * (1 / h) + 15 * (1 / h) ≤ 57 * τ := by linarith
  have hv0Impl : 0 ≤ v := by linarith
  have hSubalgebraEqLeTrans_2 : 57 * τ + 24 * r * τ * (s * t) + v₁ * (s * t) ≤ 10 * r * v * (s * t) := by
    have h3 : 0 ≤ r * (s * t) := by positivity
    have h4 : 1 ≤ r * (s * t) := one_le_mul_of_one_le_of_one_le hr hP
    have h1 : 57 * τ ≤ 57 * r * τ * (s * t) := by nlinarith [mul_nonneg inlInProof_57 (sub_nonneg.mpr h4)]
    have h2 : v₁ * (s * t) ≤ r * v₁ * (s * t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hValueNonneg_103 hLeMinIdentity)]
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr hτ), mul_nonneg h3 (sub_nonneg.mpr hv₁), mul_nonneg h3 hv0Impl]
  nlinarith [hx1, hx2, hx3, hPowLeX_3, hSubalgebraEqLeTrans_2]

end ArtinLSeries.RampProfiles.HjjMulNegOfNegOfPosTheory
