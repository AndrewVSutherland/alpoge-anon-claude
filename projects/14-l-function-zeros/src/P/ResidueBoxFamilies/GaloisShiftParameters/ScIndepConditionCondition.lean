module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.GaloisShiftParameters.ToFunElim
public import P.ResidueBoxFamilies.GaloisShiftParameters.SqrtBound
public import P.GaloisReductionEstimates.PrimeDigitCones.ExistsMatrixNeZero
public import P.ResidueBoxFamilies.ProductApproximation.DBound
public import P.ResidueBoxFamilies.BoxSideParameters.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.CeilNonnegHxposTheory

def ScIndepConditionCondition_2 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS countableAlgebraicNumbers : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ countableAlgebraicNumbers → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : PairMemDomUpperData) (sc sc' : UltrafilterTendstoAtTopRepData) (h : ℝ) (k₀ : ℤ), IndepCondition countableAlgebraicNumbers B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → ResidueFamilyEstimates.TendstoNhdsCondition sc' →
      AddBoundThinThinData ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → LogCondition_9 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ EsImpl cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → AddMonoidAlgebraCondition η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ EsImpl → (2 : ℝ) ^ EsImpl ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      matrixMatrix_3 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (artinLSeries_16 e₀ EsImpl) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      MvPolynomialMatrixCarrier_2 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (artinLSeries_16 e₀ EsImpl) E ρ o ε →
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧ 0 ≤ ε₁ ∧
        o₁ + (ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T) *
              Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) +
            2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤
          x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (mvPolynomialInProof_2 w sc' (h * Real.exp (-(k₀ * η))) η
          (fun β : Fin N × Fin r × Fin M' => MatrixInProof.matrixInProof_42 fun k => g β.1 k - β.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

set_option maxHeartbeats 800000 in
theorem hdropDBound : ScIndepConditionCondition_2 := by
  obtain ⟨cd, hdrop⟩ := existsMatrixNeZero_2
  obtain ⟨cr, hres⟩ := dBound_3
  refine ⟨cd + cr + 10000, fun c₄ hc₄ A a₄ ce cS countableAlgebraicNumbers hce hBoundedDegreeIdentity_3 B => ⟨100 * (|B| + cd + cr + 100), ?_⟩⟩
  intro x hx η hValueNonneg_21 hOneBound_22 n hn1 hnx w sc sc' h k₀ hsetImpl hk₀ hSideHM hn' hT' hY' heImpl hEnvIdentity scHn hsup q _ hq2Impl hq3
    r N M' g e₀ EsImpl cF E ρ o ε D R hr1 hr hN hM' he₀ hNM sizesInProof_7 hg differentiableOnEqExp hScInProof_30 hScInProof_32 hE0 hE1 kInProof algebraMapInProof_148 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow
    hD hR st
  rw [← hT'] at differentiableOnEqExp hScInProof_30 hScInProof_32 hPrimrecSuccIdentity
  have hLogLePow_16 : x ^ countableAlgebraicNumbers ≤ sc'.T := by rw [hT']; exact hsetImpl.tEqLeSelfPowLe
  have hScEqLeTrans_2 : (10 : ℝ) ^ 12 ≤ sc'.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hEnvIdentity.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) hScEqLeTrans_2
  have hT0Impl : (0 : ℝ) < sc'.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hMulEqMulNonneg_60 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) hValueNonneg_21.le
  have hWithZeroIdentity : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have expInProof_149 : 1 ≤ h * Real.exp (-(k₀ * η)) := le_trans (one_le_pow₀ coefficientNormInProof) scHn.hPowLeH
  have hLogHeightEqLogHeightNonneg : h * Real.exp (-(k₀ * η)) ≤ h := by
    have hLtOfLtOfLeIdentity_3 : 0 < h := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith [Real.exp_pos (-(k₀ * η))]
    calc h * Real.exp (-(k₀ * η)) ≤ h * 1 := mul_le_mul_of_nonneg_left hWithZeroIdentity hLtOfLtOfLeIdentity_3.le
      _ = h := mul_one h
  generalize hH : h * Real.exp (-(k₀ * η)) = H at st scHn hsup hD hLogHeightEqLogHeightNonneg expInProof_149
  have hB0 := abs_nonneg B
  have hAlgebraMapEqValuation : (0 : ℝ) ≤ cd := Nat.cast_nonneg _
  have hCastNonnegIdentity_3 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hx0 : 10000 + 100 * |B| + 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hstepImpl : ∀ k : ℕ, 100 * x ^ k ≤ x ^ k * x := fun k => by
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ x by linarith) (pow_nonneg hxpos.le k)
    linarith
  have hAevalIdentity_71 : 100 * |B| ≤ x := by linarith
  have hAddIdentity_322 : 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have hEvalGtInl : x ^ c₄ ≤ sc'.T := scHn.tEqLeSelfPowLe
  have hHT : sc'.T ^ c₄ ≤ H := scHn.hPowLeH
  have hLogBound_43 := ArtinLSeries.RampProfiles.logBound_201 scHn hxpos
  have hScInProof_16 : (1 : ℝ) ≤ c₄ := by exact_mod_cast (by omega : 1 ≤ c₄)
  have hLogEqLogLeSubOneOfPos_5 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have hLogEqLogNonneg_140 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hScEqLeMulOfOneLeLeft : sc'.T ≤ H * sc'.T := le_mul_of_one_le_left hT0Impl.le expInProof_149
  have hScEqCoefficientNorm : 1 ≤ H * sc'.T := coefficientNormInProof.trans hScEqLeMulOfOneLeLeft
  have hLogEqLogNonneg_147 : 0 ≤ Real.log (H * sc'.T) := Real.log_nonneg hScEqCoefficientNorm
  have hordle : B * Real.log x ≤ |B| * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) hLogEqLogNonneg_140).trans (mul_le_mul_of_nonneg_left hLogEqLogLeSubOneOfPos_5 hB0)
  have hLogEqBy_230 : Real.log (H * sc'.T) ≤ |B| * x := by
    have := mul_le_mul_of_nonneg_right hScInProof_16 hLogEqLogNonneg_147
    linarith
  have hLogEqLogNonneg_108 : 0 ≤ Real.log sc'.T := Real.log_nonneg coefficientNormInProof
  have hLogBound_68 : Real.log sc'.T ≤ |B| * x := (Real.log_le_log hT0Impl hScEqLeMulOfOneLeLeft).trans hLogEqBy_230
  have hPowEqBy_698 : 30 * (|B| * x) ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show 30 * |B| ≤ x by linarith) hxpos.le
    linarith
  have hScEqLeTrans_3 : sc'.T ^ 14 ≤ H := le_trans (pow_le_pow_right₀ coefficientNormInProof (show 14 ≤ c₄ by omega)) hHT
  have hCoeffMembership : 10000 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) ≤ countableAlgebraicNumbers := le_trans (Nat.mul_le_mul (by omega) (by omega)) hBoundedDegreeIdentity_3
  have hu : x ^ (10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1)) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have := powBoundInProof_304 hx1 hT0Impl _ 1000 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) * 1000 ≤ countableAlgebraicNumbers by omega)) hLogLePow_16)
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = 1 / 1000 by norm_num] at this
  have hw : x ^ (⌈A⌉₊ + ⌈a₄⌉₊ + 6) ≤ sc'.T ^ (1 / 243 : ℝ) := by
    have := powBoundInProof_304 hx1 hT0Impl _ 243 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show (⌈A⌉₊ + ⌈a₄⌉₊ + 6) * 243 ≤ countableAlgebraicNumbers by omega)) hLogLePow_16)
    rwa [show ((243 : ℕ) : ℝ)⁻¹ = 1 / 243 by norm_num] at this
  have hPowEqOneLeRpow : (1 : ℝ) ≤ x ^ ⌈a₄⌉₊ := one_le_pow₀ hx1
  have hua : x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    rw [← pow_add, ← pow_add]
    exact le_trans (pow_le_pow_right₀ hx1 (show ⌈a₄⌉₊ + ⌈a₄⌉₊ + 9 ≤ 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) by omega)) hu
  have logHeightInProof_11 : 1 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ := one_le_mul_of_one_le_of_one_le hPowEqOneLeRpow hPowEqOneLeRpow
  have hPowLeX : x ^ 9 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 := le_mul_of_one_le_left (by positivity) logHeightInProof_11
  have hu0 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := by positivity
  have logNumberField_3 : 3 * sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := powLeT_2 hT0Impl (by
    linarith [hstepImpl 1, hstepImpl 2, pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num)])
  have hMulEqMulLeMul_5 : (1 : ℝ) ≤ ((N * M' : ℕ) : ℝ) := by exact_mod_cast (by simpa using Nat.mul_le_mul hN hM' : 1 ≤ N * M')
  have hOneStrictBound_4 : x ^ a₄ ≤ x ^ ⌈a₄⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a₄)
  have hX1 : (1 : ℝ) ≤ x ^ a₄ := hMulEqMulLeMul_5.trans hNM
  have hAddEqNEq : (n : ℝ) ≤ x :=
    hnx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans (Real.rpow_one x).le)
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hFinrankIdentity_2 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hCardIdentity_9 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardIdentity_67 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * r := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardEqMul : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * n := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hcF : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) ≤ ((N * M' : ℕ) : ℝ) * n := by
    have h1 : ((n - r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
    have h2 : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have locInProof_67 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ a₄ * (2 * x) := by
    rw [hCardIdentity_9]
    exact mul_le_mul hNM (by linarith) (by positivity) (by positivity)
  have hCardIdentity_12 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ ⌈a₄⌉₊ * (2 * x) :=
    locInProof_67.trans (mul_le_mul_of_nonneg_right hOneStrictBound_4 (by positivity))
  have hCardEqBy_104 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := by
    rw [hCardIdentity_9, hCardIdentity_67]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hCardEqBy_127 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ x ^ a₄ * x := by
    rw [hCardIdentity_67]
    exact mul_le_mul hNM (hrn.trans hAddEqNEq) (by positivity) (by positivity)
  have hCardEqBy_32 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin r × Fin M') := by
    rw [hCardIdentity_67]
    exact one_le_mul_of_one_le_of_one_le hMulEqMulLeMul_5 hFinrankIdentity_2
  have castAddCard : (1 : ℝ) ≤ Fintype.card (Fin N × Fin n × Fin M') := by
    rw [hCardEqMul]
    exact one_le_mul_of_one_le_of_one_le hMulEqMulLeMul_5 hLeTransIdentity_3
  have hPowBound_123 : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ≤ x ^ ⌈a₄⌉₊ * x := by
    rw [hCardEqMul]
    exact mul_le_mul (hNM.trans hOneStrictBound_4) hAddEqNEq (by positivity) (by positivity)
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogEqLogNonneg : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hLBound : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hLogEqLogLeSubOneOfPos_12 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hLogEqBy_107 : Real.log q + 10 * Real.log sc'.T ≤ (EsImpl : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) hScInProof_30
    rw [Real.log_mul hq0Impl.ne' (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hLogEqBy_129 : (EsImpl : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc'.T := by
    have := Real.log_le_log (by positivity) hScInProof_32
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hq0Impl.ne', Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  push_cast at differentiableOnEqExp
  have hLogEqMulNonneg_12 : 0 ≤ (cF : ℝ) * Real.log sc'.T := mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_108
  have hValueNonneg_51 : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg _
  have hLogEqBy_295 : (e₀ : ℝ) * Real.log 2 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left hLogEqLogNonneg.le hValueNonneg_51
    linarith
  have hLogIdentity_375 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ (e₀ : ℝ) * Real.log 2 := by linarith
  have hLogIdentity_158 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ x ^ 2 := hLogIdentity_375.trans hLogEqBy_295
  have hLogEqBy_222 : (cS : ℝ) * Real.log sc'.T ≤ x ^ 2 := by
    have : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) hLBound
    linarith
  have hlm : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (artinLSeries_13 r (artinLSeries_16 e₀ EsImpl) α) =
      ((artinLSeries_16 e₀ EsImpl α.2 : ℕ) : ℝ) * Real.log 2 := by
    intro α
    unfold artinLSeries_13
    push_cast
    exact Real.log_pow _ _
  have hSpanGtArtinLSeries := hstepImpl 2
  have hx12 := hstepImpl 1
  have hPowEqPowLePowRight_22 := hstepImpl 3
  have hLogEqBy_328 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (artinLSeries_13 r (artinLSeries_16 e₀ EsImpl) α) ≤ 2 * x ^ 3 := by
    intro α
    rw [hlm]
    unfold artinLSeries_16
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hLogEqBy_100 : ∀ α : (Fin N × Fin M') × Fin (r + 1),
      (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log (artinLSeries_13 r (artinLSeries_16 e₀ EsImpl) α) := by
    intro α
    rw [hlm]
    unfold artinLSeries_16
    split_ifs
    · exact hLogIdentity_375
    · linarith
  have hqz : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (artinLSeries_13 r (artinLSeries_16 e₀ EsImpl) α) ≤ x ^ 4 :=
    fun α => (hLogEqBy_328 α).trans (by linarith [pow_nonneg hxpos.le 3])
  have hz1Impl : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
  have hMaxEqMaxLe_5 : max (Real.log sc'.Y) 0 ≤ |B| * x := max_le (scHn.hLogBound_5.trans hordle) (by positivity)
  have hLoNonneg_2 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ x ^ 3 := by
    have h1 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ (3 * x) * (|B| * x) :=
      mul_le_mul (by linarith) hMaxEqMaxLe_5 (le_max_right _ _) (by positivity)
    have h2 : 3 * |B| * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo : ((sc'.n : ℝ) + 2) * Real.log sc'.Y + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    rw [hn']
    have h1 : ((n : ℝ) + 2) * Real.log sc'.Y ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) hLBound
    linarith
  have hScEqBy_18 : 100 * x ^ 3 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [hstepImpl 4, hstepImpl 5, hstepImpl 6, hstepImpl 7, hstepImpl 8, pow_nonneg hxpos.le 3, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6,
      pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have hScEqPowNonneg : x ^ 2 ≤ sc'.T := by linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hUT : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T / 4 := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hsupp := hsup r (by omega) (((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
    cS * Real.log sc'.T) (sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T) hlo hUT
  have hTe : ∀ c : ℕ, c ≤ ce → sc'.e ≤ (sc'.T ^ c)⁻¹ := fun c hc => by
    rw [heImpl, ← hT']
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hc)
  have hed : sc'.e ≤ (sc'.T ^ cd)⁻¹ := hTe cd (by omega)
  have torsionPoints_2 : sc'.e ≤ (sc'.T ^ cr)⁻¹ := hTe cr (by omega)
  have hok : ∀ α : (Fin N × Fin M') × Fin (r + 1), (matrixInProof_106 r (fun α : Fin N × Fin M' => g α.1) α).SubringLamCondition r 0 (logInProof_3 η) :=
    matrixLog_11 hValueNonneg_21 (fun ℓ k hk => sizesInProof_7 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k)
  have hMapMulIdentity : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ 2 * x ^ ⌈a₄⌉₊ * x ^ 5 := by
    have := mul_le_mul_of_nonneg_right hCardIdentity_12 (by positivity : (0 : ℝ) ≤ x ^ 4)
    linarith
  have hPowEqBy_457 : 2 * x ^ 5 ≤ x ^ 9 := by
    linarith [hstepImpl 5, hstepImpl 6, hstepImpl 7, hstepImpl 8, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have hScEqBy_21 : x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hua
    have := mul_le_mul_of_nonneg_right hPowEqOneLeRpow (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ 9)
    linarith
  have hcz : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine hMapMulIdentity.trans (le_trans ?_ hScEqBy_21)
    have := mul_le_mul_of_nonneg_left hPowEqBy_457 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have hScIdentity_23 : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by linarith
  have hCardIdentity_142 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T := hcz.trans hScIdentity_23
  have hMvPolynomialIdentity_41 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hCardEqBy_104 (by positivity)) hcz
  have hCardIdentity_172 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T := hMvPolynomialIdentity_41.trans hScIdentity_23
  have hAddLeFoldl : ElimBoundHRData ((H * sc'.T) ^ 2) sc'.T (1 / sc'.T) :=
    artinLSeries_56 hScEqLeTrans_2 (le_trans (pow_le_pow_right₀ coefficientNormInProof (show 3 ≤ c₄ by omega)) hHT)
      (le_trans (pow_le_pow_right₀ hScEqCoefficientNorm (show 280 ≤ c₄ by omega)) scHn.hPowBound)
  have hSqrtEqBy_4 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have hs1 : (1 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := hCardEqBy_32.trans hCardEqBy_104
    have h1 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤
        x ^ ⌈a₄⌉₊ * (x ^ ⌈a₄⌉₊ * (2 * x)) :=
      mul_le_mul (algebraMapInProof_148.trans hOneStrictBound_4) ((hsq _ hs1).trans hCardIdentity_12) (Real.sqrt_nonneg _) (by positivity)
    refine h1.trans (le_trans ?_ hua)
    have h2 : 2 * x ≤ x ^ 9 := by
      have := pow_le_pow_right₀ hx1 (by norm_num : 2 ≤ 9)
      linarith [hstepImpl 1]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊)
    linarith
  have hInsertNotMem : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T / 2 := by linarith
  have sqrtCard_3 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) + 1 / sc'.T ≤ sc'.T / 2 := by
    have : 1 / sc'.T ≤ 1 := (div_le_one hT0Impl).mpr coefficientNormInProof
    linarith
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hBaseChangeIdentity_2 : ∀ s : ℕ, ((artinLSeries_16 e₀ EsImpl s : ℕ) : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    intro s
    unfold artinLSeries_16
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hSubringIdentityNeValuation : matrixMatrix_3 H η r (fun α : Fin N × Fin M' => g α.1) (artinLSeries_16 e₀ EsImpl) E ≤ H * sc'.T := by
    refine (matrixMatrixLeCard (Λ := Fin N × Fin M') hH0 hValueNonneg_21 hOneBound_22 (fun α : Fin N × Fin M' => g α.1) (fun ℓ k => hg ℓ.1 k) (artinLSeries_16 e₀ EsImpl) E (2 * x ^ 3) hBaseChangeIdentity_2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hH0
    have hMulLeMulOfNonnegRightIdentity_48 := mul_le_mul_of_nonneg_right (hrn.trans hAddEqNEq) (pow_nonneg hxpos.le 3)
    have h6Impl : 3 * (r : ℝ) * (2 * x ^ 3) + E ≤ 7 * x ^ 6 := by
      linarith [hstepImpl 4, hstepImpl 5, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5]
    have hc1 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * (3 * (r : ℝ) * (2 * x ^ 3) + E) ≤
        (x ^ ⌈a₄⌉₊ * (2 * x)) * (7 * x ^ 6) :=
      mul_le_mul hCardIdentity_12 h6Impl (by positivity) (by positivity)
    have h7 : 14 * x ^ 7 ≤ x ^ 9 := by
      linarith [hstepImpl 7, hstepImpl 8, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
    have hc2Impl := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have hScEqLeTrans_6 : 2 * 10 ^ 10 ≤ H * sc'.T := le_trans (by norm_num) (hScEqLeTrans_2.trans hScEqLeMulOfOneLeLeft)
  have hScEqBy_14 : 2 * (H * sc'.T) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hScEqLeTrans_6 (by linarith : (0 : ℝ) ≤ H * sc'.T)
    linarith
  have hDd : matrixMatrix_3 H η r (fun α : Fin N × Fin M' => g α.1) (artinLSeries_16 e₀ EsImpl) E ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have hLogEqBy_260 : Real.log ((H * sc'.T) ^ 2) ≤ x ^ 2 := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hScEqLeTrans_7 : sc'.T ^ 7 ≤ H := le_trans (pow_le_pow_right₀ coefficientNormInProof (show 7 ≤ 14 by norm_num)) hScEqLeTrans_3
  have hScEqBy_17 : sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ sc'.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (hLogEqBy_260.trans hScEqPowNonneg) (by positivity : (0 : ℝ) ≤ sc'.T ^ 6)
    linarith
  have hScEqLeMulOfOneLeRight : sc'.T ^ 7 ≤ H * sc'.T := hScEqLeTrans_7.trans (le_mul_of_one_le_right hH0 coefficientNormInProof)
  have hDr : matrixMatrix_3 H η r (fun α : Fin N × Fin M' => g α.1) (artinLSeries_16 e₀ EsImpl) E +
      sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have hLogLeU : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (artinLSeries_13 r (artinLSeries_16 e₀ EsImpl) α) + 30 * Real.log sc'.T ≤
      sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    have := hLogEqBy_328 α
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hloc : ∀ c : ℕ, (c : ℝ) ≤ cd + cr → ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
      cS * Real.log sc'.T + (c + 30) * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun c hc => by
    have h1 : ((c : ℝ) + 30) * Real.log sc'.T ≤ x * (|B| * x) :=
      mul_le_mul (by linarith) hLogBound_68 hLogEqLogNonneg_108 (by linarith)
    have h2 : |B| * x * x ≤ x * x * x := by
      have := mul_le_mul_of_nonneg_right (by linarith : |B| ≤ x) (by positivity : (0 : ℝ) ≤ x * x)
      linarith
    have h3 : (r : ℝ) * Real.log 5 ≤ x * 4 := mul_le_mul (hrn.trans hAddEqNEq) hLogEqLogLeSubOneOfPos_12 hLBound (by linarith)
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hScInProof_23 := hloc cd (by linarith)
  have hScInProof_24 := hloc cr (by linarith)
  have hLogBound_56 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    have : 0 ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  have hUuImpl : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hpos : 0 < Fintype.card (Fin N × Fin r × Fin M') := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hN (Nat.mul_pos hr1 hM')
  obtain ⟨s1, -, -⟩ := hdrop (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := logInProof_3 η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (realInProof_39 := 1 / sc'.T) (toFunElim_6 N r M') hEnvIdentity hed hsupp hok
    hLogEqBy_100 hqz hz1Impl hcz hAddLeFoldl hInsertNotMem hCardIdentity_142 hDd hLogLeU hScInProof_23 hLogBound_56 hUuImpl hpos st
  have hLogIdentity_353 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log q := hLogIdentity_158.trans hq2Impl
  have hScBound_3 : ∀ a : Fin N × Fin r × Fin M', (q : ℝ) * sc'.T ^ 4 ≤
      (artinLSeries_13 r (artinLSeries_16 e₀ EsImpl) (toFunElim_6 N r M' (Sum.inl a)) : ℝ) := by
    intro a
    rw [inlEqPow_2]
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (Nat.cast_nonneg _)) hScInProof_30
  have injectivePos_2 : 1 ≤ Fintype.card (Fin N × Fin r × Fin M') := hpos
  obtain ⟨s2, -, -⟩ := hres (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := logInProof_3 η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (realInProof_39 := 1 / sc'.T) (fun _ => q) hEnvIdentity torsionPoints_2 hsupp
    (fun a => hok _) (fun a => hLogEqBy_100 _) (fun a => hqz _) hz1Impl hMvPolynomialIdentity_41 hAddLeFoldl sqrtCard_3 hCardIdentity_172 hDr (fun a => hLogLeU _) hScInProof_24 hLogBound_56
    hUuImpl hScBound_3 (fun _ => hLogIdentity_353) injectivePos_2 s1
  have hPeq : (fun a : Fin N × Fin r × Fin M' =>
      matrixInProof_106 r (fun α : Fin N × Fin M' => g α.1) (toFunElim_6 N r M' (Sum.inl a))) =
      fun β : Fin N × Fin r × Fin M' => MatrixInProof.matrixInProof_42 fun k => g β.1 k - β.2.1 :=
    funext fun a => matrixIdentity_573 g a
  rw [hPeq] at s2
  have hValueNonneg_85 : 0 ≤ o₁ sc' := by unfold o₁ ResidueFamilyEstimates.oneInProof; positivity
  refine ⟨_, _, _, _, ?_, ?_, add_nonneg (add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _)) hValueNonneg_85) hValueNonneg_85, ?_, ⟨s2⟩⟩
  ·
    have h3 : 3 * sc'.T ^ 7 ≤ sc'.T ^ 14 := by
      have := pow_le_pow_right₀ coefficientNormInProof (by norm_num : 8 ≤ 14)
      have pointsInProof_16 := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ sc'.T by linarith) (pow_nonneg hT0Impl.le 7)
      linarith
    linarith
  ·
    exact sqrtLeR (by linarith) hAevalIdentity_71 coefficientNormInProof hX1 algebraMapInProof_148 (hCardEqBy_32.trans hCardEqBy_104) locInProof_67 hCardEqBy_32 hCardEqBy_127 hLogEqLogNonneg_108 hLogBound_68 hR
  ·
    have hcc : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 4 * Fintype.card (Fin N × Fin r × Fin M') := by
      rw [hCardIdentity_9, hCardIdentity_67]
      have := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 4 * r by linarith)
        (by positivity : (0 : ℝ) ≤ ((N * M' : ℕ) : ℝ))
      linarith
    exact sqrtBound_45 ⌈A⌉₊ ⌈a₄⌉₊ (by linarith) coefficientNormInProof hw hε0 hSubMemPow (Nat.le_ceil A) hPrimrecSuccIdentity (by unfold o₁ ResidueFamilyEstimates.oneInProof; rfl) castAddCard hPowBound_123
      (hcF.trans hCardEqMul.symm.le) (by linarith) hcc

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
