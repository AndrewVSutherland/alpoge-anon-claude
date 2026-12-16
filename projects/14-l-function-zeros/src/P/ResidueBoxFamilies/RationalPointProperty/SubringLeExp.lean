module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.LogBound3
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.Base.RpowAddOneThinTheory

open ZeroFreeHalfPlane RpowAddOneRpowTwoTheory

theorem oneLeLog_19 {ce c : ℕ} {B x h : ℝ} {sc : UltrafilterTendstoAtTopRepData} (hx : 1 ≤ x) (hc : c ≠ 0)
    (hS : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h) :
    1 ≤ sc.T ∧ x ≤ sc.T ∧ sc.T ≤ h ∧ 1 ≤ h * sc.T ∧ 0 ≤ Real.log sc.Y ∧
      c * Real.log (h * sc.T) ≤ Real.log sc.Y ∧ Real.log sc.T ≤ Real.log (h * sc.T) ∧
      c * Real.log x ≤ Real.log sc.T ∧ (sc.n : ℝ) ≤ x + 1 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hxTImpl : x ≤ sc.T := (le_self_pow₀ hx hc).trans hS.tEqLeSelfPowLe
  have intermediateFieldInProof_131 : sc.T ≤ h := (le_self_pow₀ coefficientNormInProof hc).trans hS.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := by nlinarith
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.expLeAdd
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    exact (sc.existsComputableEffectiveCase P hP).1.trans (sc.existsComputableEffectiveCase P hP).2
  have hOneLeLo : 1 ≤ sc.lo := (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe).trans hS.mulBoundInProof_2
  have hx0 : 0 < x := by linarith
  refine ⟨coefficientNormInProof, hxTImpl, intermediateFieldInProof_131, hMulEqOneLeMulOfOneLeOfOneLe, Real.log_nonneg (by linarith), ?_, Real.log_le_log hT0Impl (by nlinarith), ?_, ?_⟩
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith) _) (hS.mulBoundInProof_2.trans hLtOfMulLtMulLeft)
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hx0 _) hS.tEqLeSelfPowLe
  · have h2 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.addBound_6
    linarith [Nat.ceil_lt_add_one hx0.le]

theorem logBound_199 {ce c c₀ : ℕ} {B x h η logBound_714 realInProof_101 M a : ℝ} {sc : UltrafilterTendstoAtTopRepData} (hS : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (hx : 16 ≤ x) (hOneLeLog : 1 ≤ Real.log x) (hValueNonneg_48 : 0 < realInProof_101)
    (hMBound_17 : realInProof_101 ≤ M) (e5 : M * Real.log x + 3 ≤ x) (hPowBound_98 : η⁻¹ ≤ x ^ |a|) (hValueNonneg_159 : 0 ≤ logBound_714)
    (hLogBound_69 : logBound_714 ≤ realInProof_101 * Real.log x) (hCBound_8 : c₀ ≤ c) (realInProof_113 : (c₀ : ℝ) + realInProof_101 + 1 ≤ c) (hAddLeC_2 : |a| + 1 ≤ c) :
    SubringOrderExponentTestData c₀ sc (expMulPos h η hh hη existsCongr ⌈logBound_714 / η⌉₊ ⌈Real.log 2 / η⌉₊) sc.T ∧
      (expMulPos h η hh hη existsCongr ⌈logBound_714 / η⌉₊ ⌈Real.log 2 / η⌉₊).β⁻¹ ≤ sc.τ ∧
      ((expMulPos h η hh hη existsCongr ⌈logBound_714 / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ c₀ ≤ sc.G := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hC0NeDivNeZero := Nat.cast_nonneg (α := ℝ) c₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at realInProof_113
    linarith
  have hS0 := ArtinLSeries.CutOutInWeightImpl.PostCarrier.leTransMaxBound hx1 hCBound_8 hS
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hxTImpl : x ≤ sc.T := (le_self_pow₀ hx1 hc0).trans hS.tEqLeSelfPowLe
  have hPowEqRpowNatCast : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.tEqLeSelfPowLe
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogHeightIdentity_3 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hLogEqLogNonneg_67 : 0 ≤ Real.log x := by linarith
  set kl : ℕ := ⌈logBound_714 / η⌉₊ with existsDenCast
  set hMap : ℕ := ⌈Real.log 2 / η⌉₊ with hLogIdentity_7
  have hAddEqCeilLtAddOne_5 : (kl : ℝ) ≤ logBound_714 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg hValueNonneg_159 hη.le)).le
  have hLogEqCeilLtAddOne_4 : (hMap : ℝ) ≤ Real.log 2 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg hL2.le hη.le)).le
  have hLogEqBy_137 : (kl : ℝ) * η ≤ realInProof_101 * Real.log x + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right hAddEqCeilLtAddOne_5 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have hLogEqBy_69 : (hMap : ℝ) * η ≤ Real.log 2 + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right hLogEqCeilLtAddOne_4 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have hexpImpl : ∀ t : ℝ, t ≤ realInProof_101 * Real.log x + 1 → Real.exp t ≤ x ^ (realInProof_101 + 1) := by
    intro t ht
    calc Real.exp t ≤ Real.exp (realInProof_101 * Real.log x + 1) := Real.exp_le_exp.2 ht
      _ = x ^ realInProof_101 * Real.exp 1 := by rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
      _ ≤ x ^ realInProof_101 * x :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) (Real.rpow_pos_of_pos hx0 _).le
      _ = x ^ (realInProof_101 + 1) := (Real.rpow_add_one hx0.ne' realInProof_101).symm
  have hPowIdentity_409 : x ^ (realInProof_101 + 1) ≤ sc.T := (hrp (by linarith)).trans hPowEqRpowNatCast
  have hPowEqBy_718 : x ^ (realInProof_101 + 1) ≤ sc.T ^ (c - c₀) := by
    have h1 : x ^ (realInProof_101 + 1) ≤ x ^ ((c - c₀ : ℕ) : ℝ) := hrp (by push_cast [Nat.cast_sub hCBound_8]; linarith)
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ hx0.le hxTImpl _)
  have hExpIdentity_111 : Real.exp (kl * η) ≤ x ^ (realInProof_101 + 1) := hexpImpl _ (by linarith)
  have hValuationIdentity_6 : h * Real.exp (-(kl * η)) ≤ h := by
    have : Real.exp (-((kl : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) kl) hη.le; linarith)
    nlinarith
  have filterInProof_54 : 0 < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have hPowBound_72 : sc.T ^ c₀ ≤ h * Real.exp (-(kl * η)) := by
    have h1 : sc.T ^ c₀ * sc.T ^ (c - c₀) = sc.T ^ c := by rw [← pow_add, Nat.add_sub_cancel' hCBound_8]
    have h2 : sc.T ^ c₀ * Real.exp (kl * η) ≤ h :=
      calc sc.T ^ c₀ * Real.exp (kl * η) ≤ sc.T ^ c₀ * sc.T ^ (c - c₀) :=
            mul_le_mul_of_nonneg_left (hExpIdentity_111.trans hPowEqBy_718) (pow_nonneg hT0Impl.le _)
        _ = sc.T ^ c := h1
        _ ≤ h := hS.hPowLeH
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h2
  have logInProof_149 : (h * Real.exp (-(kl * η)) * sc.T) ^ c₀ ≤ (h * sc.T) ^ c₀ :=
    pow_le_pow_left₀ (mul_pos filterInProof_54 hT0Impl).le (mul_le_mul_of_nonneg_right hValuationIdentity_6 hT0Impl.le) _
  have hOneLeMul_2 : (((kl + hMap : ℕ) : ℝ)) ≤ sc.T := by
    have h3 : logBound_714 / η ≤ realInProof_101 * Real.log x * x ^ |a| := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hLogBound_69 hPowBound_98 (inv_nonneg.2 hη.le) (mul_nonneg hValueNonneg_48.le hLogEqLogNonneg_67)
    have h4 : Real.log 2 / η ≤ x ^ |a| := by
      rw [div_eq_mul_inv]
      have hi := inv_nonneg.2 hη.le
      have := mul_le_mul_of_nonneg_right hLogHeightIdentity_3.le hi
      linarith
    have hPowEqOneLeRpow : 1 ≤ x ^ |a| := Real.one_le_rpow hx1 (abs_nonneg a)
    have h5 : x ^ |a| * x ≤ sc.T := by
      rw [← Real.rpow_add_one hx0.ne']; exact (hrp (by linarith)).trans hPowEqRpowNatCast
    have h6Impl : realInProof_101 * Real.log x * x ^ |a| ≤ M * Real.log x * x ^ |a| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMBound_17 hLogEqLogNonneg_67) (by linarith)
    have h7 : (M * Real.log x + 3) * x ^ |a| ≤ x * x ^ |a| := mul_le_mul_of_nonneg_right e5 (by linarith)
    push_cast
    linarith
  have expInProof_150 : Real.exp (((kl + hMap : ℕ) : ℝ) * η) ≤ sc.T := (hexpImpl _ (by push_cast; linarith)).trans hPowIdentity_409
  have hArithmeticActionMemSubmodule : (h * Real.exp (-(kl * η)))⁻¹ ≤ sc.τ := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (kl * η) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left (hExpIdentity_111.trans hPowIdentity_409) (inv_nonneg.2 hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.hMulBound_3
  refine ⟨?_, hArithmeticActionMemSubmodule, logInProof_149.trans hS0.hPowBound_5⟩
  unfold SubringOrderExponentTestData
  exact ⟨hOneLeMul_2, expInProof_150, hPowBound_72, logInProof_149.trans hS0.mulBoundInProof_2, logInProof_149.trans hS0.hPowBound, hS0.realInProof_7, hS0.thin, hS0.powBoundInProof_17⟩

theorem logBound_13 {A realInProof_101 PosLinMonLinData ℓ colIdentityMemValuationSubring BinaryPolynomialImpl IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 powerSeries AbsNormPosOfNonZeroDivisorsExistsTheory : ℝ} {k₁ u : ℕ} (hA : A = |PosLinMonLinData| + 2 * realInProof_101 + 4) (hValueNonneg_48 : 0 < realInProof_101)
    (hValueNonneg_25 : 0 ≤ ℓ) (rpowAddOne : (A + 5) * Real.log 2 ≤ ℓ) (hk1Impl : A ≤ k₁) (hk2Impl : (k₁ : ℝ) ≤ A + 1)
    (hu1 : ℓ ≤ u * Real.log 2) (hu2 : (u : ℝ) * Real.log 2 ≤ ℓ + Real.log 2)
    (hP1 : colIdentityMemValuationSubring ≤ Real.exp ((1 + realInProof_101) * ℓ)) (hP2 : BinaryPolynomialImpl ≤ Real.exp ((2 + 2 * realInProof_101) * ℓ))
    (hQ1Impl : IsNoetherianRingIsAlgebraicCondition ≤ Real.exp (ℓ / 8)) (hQ2Impl : valuationSubringInProof_4 ≤ Real.exp (ℓ / 8)) (hT0Impl : powerSeries ≤ Real.exp (ℓ / 8))
    (hExpBound_10 : AbsNormPosOfNonZeroDivisorsExistsTheory ≤ Real.exp (ℓ / 8)) (hBinaryPolynomialNonneg : 0 ≤ BinaryPolynomialImpl) (hAevalNeZero_4 : 0 ≤ IsNoetherianRingIsAlgebraicCondition) (hValuationSubringNonneg_3 : 0 ≤ valuationSubringInProof_4) (hPowerSeriesNonneg : 0 ≤ powerSeries) :
    ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ ∧
      ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) ∧
      BinaryPolynomialImpl * valuationSubringInProof_4 * powerSeries ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ∧
      colIdentityMemValuationSubring * powerSeries ≤ ((2 ^ (k₁ * u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u) : ℕ) : ℝ) * AbsNormPosOfNonZeroDivisorsExistsTheory ≤ ((2 ^ (k₁ * u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u) : ℕ) : ℝ) * AbsNormPosOfNonZeroDivisorsExistsTheory ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4 * powerSeries ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogIdentity_218 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have hpowImpl : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) = Real.exp (j * Real.log 2) := fun j => by
    push_cast; exact powEqExp_2 j
  have hA0Impl : 0 ≤ A := by rw [hA]; linarith [abs_nonneg PosLinMonLinData]
  have hkA : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul hk1Impl hu1 hValueNonneg_25 (Nat.cast_nonneg _)
  have hLogEqBy_118 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ := by
    have h1 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 4) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 hLogIdentity_218 (by linarith)
    nlinarith
  have hLogBound : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) := by
    rw [hpowImpl]; congr 1; push_cast; ring
  have hE : ∀ (j : ℕ) (t : ℝ), t ≤ u * Real.log 2 →
      ((2 ^ j : ℕ) : ℝ) * Real.exp t ≤ ((2 ^ (j + u) : ℕ) : ℝ) := by
    intro j t ht
    rw [hpowImpl, hpowImpl, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  refine ⟨hLogEqBy_118, hLogBound, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLogBound]
    have h1 : (2 + 2 * realInProof_101) * ℓ + ℓ / 8 + ℓ / 8 ≤ (A + 3) * ℓ := by rw [hA]; nlinarith [abs_nonneg PosLinMonLinData]
    have h2 : (A + 3) * ℓ ≤ ((k₁ : ℝ) + 3) * (u * Real.log 2) := mul_le_mul (by linarith) hu1 hValueNonneg_25 (by linarith)
    calc BinaryPolynomialImpl * valuationSubringInProof_4 * powerSeries ≤ Real.exp ((2 + 2 * realInProof_101) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) :=
          mul_le_mul (mul_le_mul hP2 hQ2Impl hValuationSubringNonneg_3 (Real.exp_pos _).le) hT0Impl hPowerSeriesNonneg (by positivity)
      _ = Real.exp ((2 + 2 * realInProof_101) * ℓ + ℓ / 8 + ℓ / 8) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [hpowImpl]
    have h1 : (1 + realInProof_101) * ℓ + ℓ / 8 ≤ A * ℓ := by rw [hA]; nlinarith [abs_nonneg PosLinMonLinData]
    calc colIdentityMemValuationSubring * powerSeries ≤ Real.exp ((1 + realInProof_101) * ℓ) * Real.exp (ℓ / 8) :=
          mul_le_mul hP1 hT0Impl hPowerSeriesNonneg (Real.exp_pos _).le
      _ = Real.exp ((1 + realInProof_101) * ℓ + ℓ / 8) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
  · exact (mul_le_mul_of_nonneg_left hExpBound_10 (by positivity)).trans (hE _ _ (by linarith))
  · exact (mul_le_mul_of_nonneg_left hExpBound_10 (by positivity)).trans (hE _ _ (by linarith))
  · have e : k₁ * u + u + 2 * u = (k₁ * u + u + u) + u := by ring
    rw [e]
    have h2 : IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4 * powerSeries ≤ Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) := by
      rw [Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul hQ1Impl hQ2Impl hValuationSubringNonneg_3 (Real.exp_pos _).le) hT0Impl hPowerSeriesNonneg (by positivity)
    calc ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4 * powerSeries =
          ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * (IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4 * powerSeries) := by ring
      _ ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := hE _ _ (by linarith)

theorem subringLeExp {A ℓ subringInProof_13 IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 H s hLeibnizLieIdentity : ℝ} (hA0Impl : 0 ≤ A) (hValueNonneg_25 : 0 ≤ ℓ) (hLogBound : subringInProof_13 ≤ Real.exp ((A + 7) * ℓ))
    (hQ1Impl : IsNoetherianRingIsAlgebraicCondition ≤ Real.exp (ℓ / 8)) (hQ2Impl : valuationSubringInProof_4 ≤ Real.exp (ℓ / 8)) (hH : H ≤ Real.exp hLeibnizLieIdentity)
    (hAevalNeZero_4 : 0 ≤ IsNoetherianRingIsAlgebraicCondition) (hValuationSubringNonneg_3 : 0 ≤ valuationSubringInProof_4) (hH0 : 0 ≤ H) (hs : (A + 8) * ℓ ≤ s * hLeibnizLieIdentity) (hLogBound_48 : hLeibnizLieIdentity ≤ s * hLeibnizLieIdentity) :
    subringInProof_13 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4 * H ≤ Real.exp (3 * s * hLeibnizLieIdentity) := by
  have h1 : subringInProof_13 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4 * H ≤ Real.exp ((A + 7) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) * Real.exp hLeibnizLieIdentity :=
    mul_le_mul (mul_le_mul (mul_le_mul hLogBound hQ1Impl hAevalNeZero_4 (Real.exp_pos _).le) hQ2Impl hValuationSubringNonneg_3 (by positivity)) hH hH0
      (by positivity)
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

end ArtinLSeries.Base.RpowAddOneThinTheory
