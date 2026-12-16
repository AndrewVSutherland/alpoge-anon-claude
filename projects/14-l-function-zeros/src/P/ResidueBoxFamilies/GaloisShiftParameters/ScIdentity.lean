module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog2
public import P.ResidueBoxFamilies.GaloisShiftParameters.MaxBoundValuePos

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

namespace IsLittleOLogRpowAtTopRpowLtRpowOfTheory

theorem coefficientNormMaxBound {c c' ce : ℕ} {B x h : ℝ} {s : UltrafilterTendstoAtTopRepData} (hs : AddBoundThinThinData_2 c B x s h) (hx : 1 ≤ x) (hcc : c' ≤ c)
    (hh : 1 ≤ h) (h0 : 0 < (s.T ^ ce)⁻¹) (h1 : (s.T ^ ce)⁻¹ ≤ 1 / s.T)
    (h2 : s.τ ≤ ((s.T ^ ce)⁻¹ / s.T) ^ 4) (h3 : (s.G / (s.T ^ ce)⁻¹) ^ 20 ≤ s.ω.Λ)
    (hMulBound_29 : s.T * h⁻¹ ≤ s.τ) :
    AddBoundThinThinData ce c' B x (s.maxBoundValuePos (s.T ^ ce)⁻¹ h0 h1 h2 h3) h := by
  have coefficientNormInProof : (1 : ℝ) ≤ s.T := by linarith [s.tEqLeSelfPowLe]
  have hG1Impl : (1 : ℝ) ≤ s.G := by linarith [s.tEqLeSelfPowLe, s.maxBound]
  have hhT : (1 : ℝ) ≤ h * s.T := one_le_mul_of_one_le_of_one_le hh coefficientNormInProof
  have isPreconnectedInProof_12 : s.T ^ c' ≤ s.T ^ c := pow_le_pow_right₀ coefficientNormInProof hcc
  have hLtOfLtOfLeIdentity : 0 < s.T ^ c' := by positivity
  exact
    { tEqLeSelfPowLe := (pow_le_pow_right₀ hx hcc).trans hs.tEqLeSelfPowLe
      addBound_6 := hs.addBound_6
      hLe_13 := hs.hLe_13
      hPowLeH := isPreconnectedInProof_12.trans hs.hPowLeH
      mulBoundInProof_2 := (pow_le_pow_right₀ hhT hcc).trans hs.mulBoundInProof_2
      hPowBound := (pow_le_pow_right₀ hhT hcc).trans hs.hPowBound
      realInProof_7 := hs.realInProof_7
      thin := fun P hP => by
        obtain ⟨ha, hb⟩ := hs.thin P hP
        refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
        have hinv := inv_anti₀ hLtOfLtOfLeIdentity isPreconnectedInProof_12
        show (1 : ℝ) + (s.T ^ c)⁻¹ ≤ 1 + (s.T ^ c')⁻¹
        linarith
      powBoundInProof_17 := hs.powBoundInProof_17
      hLogBound_5 := hs.hLogBound_5
      hPowBound_5 := (pow_le_pow_right₀ hhT hcc).trans hs.hPowBound_5
      hPowBound_15 := (pow_le_pow_right₀ hG1Impl hcc).trans hs.hPowBound_15
      fderivEqElim := rfl
      hMulBound_3 := hMulBound_29 }

end IsLittleOLogRpowAtTopRpowLtRpowOfTheory

theorem scIdentity_3 (hH : NeZeroMeasurableConditionCondition) : ∃ hScIdentity_24 : ℕ, ∀ ce : ℕ, hScIdentity_24 ≤ ce → ∃ cS c₁ : ℕ,
    ∀ (continuousGtFderiv subalgebraMatrixOfReal K : ℕ), subalgebraMatrixOfReal ≤ ce → ∀ (ϑ h₀ a elimInProof_8 : ℝ), 0 < ϑ → (K * subalgebraMatrixOfReal + 1 : ℝ) ≤ h₀ →
    ∀ countableAlgebraicNumbers : ℕ, c₁ * (ce + continuousGtFderiv + subalgebraMatrixOfReal + cS + K + ⌈a⌉₊ + ⌈elimInProof_8⌉₊ + ⌈h₀⌉₊ + 1) ≤ countableAlgebraicNumbers →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), IndepCondition countableAlgebraicNumbers B x sc h → ∀ k₀ : ℤ, 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
    ∃ sc' : UltrafilterTendstoAtTopRepData, sc'.n = n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ sc'.e = (sc.T ^ ce)⁻¹ ∧ ResidueFamilyEstimates.TendstoNhdsCondition sc' ∧
      (∀ c : ℕ, c ≤ continuousGtFderiv → AddBoundThinThinData ce c B x sc' (h * Real.exp (-(k₀ * η)))) ∧
      x ^ countableAlgebraicNumbers ≤ sc.T ∧ 0 < Real.log sc.Y ∧ Real.log sc.T ≤ Real.log sc.Y ∧ Real.log sc.Y ≤ B * Real.log x ∧
      (∀ c : ℕ, c ≤ subalgebraMatrixOfReal → ∀ Θ : ℝ, (n : ℝ) ^ 4 ≤ Θ → Θ ≤ x ^ K → ∀ M : ℕ, (M : ℝ) ≤ x ^ elimInProof_8 →
        padicAlgCl c Θ sc' (h * Real.exp (-(k₀ * η))) η M) ∧
      LogCondition_9 w sc' (h * Real.exp (-(k₀ * η))) η cS ∧
      ∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), MeasurableCondition n p → ∀ J : w.AtTopMeasureCondition sc q p,
        ∃ J' : w.AtTopMeasureCondition sc' q p, J'.Y = J.Y := by
  obtain ⟨hHjj_5, hS⟩ := uLeLog_2 hH
  refine ⟨max hHjj_5 20, fun ce hce => ?_⟩
  have hLeTransIdentity_170 : hHjj_5 ≤ ce := le_trans (le_max_left _ _) hce
  have hLeTransIdentity_26 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨cS, hcSImpl⟩ := hS ce hLeTransIdentity_170
  refine ⟨cS, 2000, fun continuousGtFderiv subalgebraMatrixOfReal K hMulLeJ ϑ h₀ a elimInProof_8 hValuePos_4 hh₀ countableAlgebraicNumbers hBoundedDegreeIdentity_3 B => ?_⟩
  obtain ⟨sumSubtypeAddSumSubtype, hNNRealIdentity_4⟩ : ∃ t : ℝ, t = min ϑ (1 / 20) := ⟨_, rfl⟩
  have hLtMinIdentity_12 : 0 < sumSubtypeAddSumSubtype := by rw [hNNRealIdentity_4]; exact lt_min hValuePos_4 (by norm_num)
  have hMinLeLeftIdentity_23 : sumSubtypeAddSumSubtype ≤ ϑ := by rw [hNNRealIdentity_4]; exact min_le_left _ _
  have hMinLeRightIdentity_13 : sumSubtypeAddSumSubtype ≤ 1 / 20 := by rw [hNNRealIdentity_4]; exact min_le_right _ _
  have ev : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ^ 5000 ≤ x ∧ (|B| + 1) * Real.log x ≤ x ^ sumSubtypeAddSumSubtype := by
    refine (Filter.eventually_ge_atTop _).and ?_
    have hB : 0 < |B| + 1 := by positivity
    have ho := (isLittleO_log_rpow_atTop hLtMinIdentity_12).def (c := 1 / (|B| + 1)) (by positivity)
    filter_upwards [ho, Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc (|B| + 1) * Real.log x ≤ (|B| + 1) * (1 / (|B| + 1) * x ^ sumSubtypeAddSumSubtype) := by gcongr
      _ = x ^ sumSubtypeAddSumSubtype := by field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨x₀, fun x hx η hOneBound_22 hLe_52 n hn1 hn2 w sc h hs k₀ hk₀ hSideHM => ?_⟩
  obtain ⟨hHxpos_7, hHxpos_8⟩ := hx₀ x hx
  have hPowIdentity_731 : ∀ _u : Unit, (10 : ℝ) ^ 5000 ≤ x := fun _ => hHxpos_7
  have hLeTransIdentity_119 : 50 ≤ x := le_trans (le_trans (by norm_num : (50 : ℝ) ≤ 10 ^ 2)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hHxpos_7
  clear hHxpos_7
  have hx1 : 1 ≤ x := le_trans (by norm_num) hLeTransIdentity_119
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
  obtain ⟨c0, rfl⟩ : ∃ c0, countableAlgebraicNumbers = c0 + 1 := ⟨countableAlgebraicNumbers - 1, by omega⟩
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hxTImpl : x ^ (c0 + 1) ≤ sc.T := hs.tEqLeSelfPowLe
  have hPowEqPowLePowRight_198 : ∀ j : ℕ, j ≤ c0 + 1 → x ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hx1 hj).trans hxTImpl
  have hHxpos_5 : x ≤ sc.T := by simpa using hPowEqPowLePowRight_198 1 (by omega)
  have hxr : ∀ r : ℝ, r ≤ ((c0 + 1 : ℕ) : ℝ) / 1000 → x ^ r ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro r hr
    have h1 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hxTImpl (by norm_num)
    have h2 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) = x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
    have h3 : x ^ r ≤ x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hx1 hr
    linarith
  have hh : sc.T ^ (c0 + 1) ≤ h := hs.hPowLeH
  have hhT : sc.T ≤ h := le_trans (le_self_pow₀ coefficientNormInProof (by omega)) hh
  have hh1Impl : 1 ≤ h := le_trans coefficientNormInProof hhT
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hOneBound_22
  have hMulEqMulNonneg_82 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) hValueNonneg_21.le
  have hMulEqLeAbsSelf : (k₀ : ℝ) * η ≤ 1 := (le_abs_self _).trans hSideHM
  have hWithZeroIdentity : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hExpIdentity_36 : 1 / 3 ≤ Real.exp (-(k₀ * η)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(k₀ * η)) := Real.exp_le_exp.2 (by linarith)
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1.le
    linarith
  have hExpEqBy_106 : h / 3 ≤ h * Real.exp (-(k₀ * η)) := by
    have := mul_le_mul_of_nonneg_left hExpIdentity_36 (le_trans zero_le_one hh1Impl)
    linarith
  have hExpEqBy_90 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have := mul_le_mul_of_nonneg_left hWithZeroIdentity (le_trans zero_le_one hh1Impl)
    linarith
  have hExpIdentity_100 : 1 ≤ h * Real.exp (-(k₀ * η)) := by linarith
  have hn0Impl : 1 ≤ n := by
    have h0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hn1
    exact Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h0)
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by exact_mod_cast hn0Impl
  have hnx : (n : ℝ) < x := lt_of_le_of_lt hn2 (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < x) (by norm_num : (0.95 : ℝ) < 1))
  have hnlt : n < sc.n := by
    rw [hs.n_eq]
    have : (n : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hnx (Nat.le_ceil x)
    exact_mod_cast this
  have hnle : n ≤ sc.n := hnlt.le
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra hNeInProof
    rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
    have h1 := sc.ω.expLeAdd
    rw [hNeInProof, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have naturalInProof_35 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.naturalInProof P hP
  have hPropDecidable := (sc.existsComputableEffectiveCase P hP).1
  have hPY := (sc.existsComputableEffectiveCase P hP).2
  have hPowEqPowLtOne : (7 : ℝ) ≤ sc.Y := by linarith
  have hDisjointUnionIdentity : sc.T ≤ sc.lo := by
    have h1 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) hh1Impl
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c0 + 1) :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof) (by omega)
    linarith [hs.mulBoundInProof_2]
  have hLogEqLogNonneg_12 : 0 < Real.log sc.Y := Real.log_pos (by linarith)
  have hLogEqLogLeLog_20 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log hLtOfLtOfLeIdentity (by linarith)
  have hLogIdentity_8 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogEqBy_320 : Real.log sc.Y ≤ x ^ sumSubtypeAddSumSubtype := by
    have : B * Real.log x ≤ (|B| + 1) * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) hLogIdentity_8
    linarith [hs.hLogBound_5]
  have hPowEqLeTrans_78 : x ^ sumSubtypeAddSumSubtype ≤ n := le_trans (Real.rpow_le_rpow_of_exponent_le hx1 hMinLeLeftIdentity_23) hn1
  have hLogEqLeTrans_8 : Real.log sc.Y ≤ n := le_trans hLogEqBy_320 hPowEqLeTrans_78
  have subIff_4 : (n : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (n : ℝ) * Real.log sc.Y ≤ x ^ (0.95 : ℝ) * x ^ sumSubtypeAddSumSubtype :=
      mul_le_mul hn2 hLogEqBy_320 hLogEqLogNonneg_12.le (by positivity)
    have h2 : x ^ (0.95 : ℝ) * x ^ sumSubtypeAddSumSubtype ≤ x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num at hMinLeRightIdentity_13 ⊢; linarith)
    have hYInProof_2 : (2000 : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2000 ≤ c0 + 1)
    have h3 := hxr 1 (by linarith)
    rw [Real.rpow_one] at h2 h3
    linarith
  have hD := hs.differentialEqAevalAeval hx1 hExpEqBy_106 hExpEqBy_90 n hn0Impl hnle
  have h0 : 0 < ((sc.logBound_114 n hn0Impl hnle).rootInProof_11.T ^ ce)⁻¹ := inv_pos.2 (pow_pos hLtOfLtOfLeIdentity _)
  have h1 : ((sc.logBound_114 n hn0Impl hnle).rootInProof_11.T ^ ce)⁻¹ ≤ 1 / (sc.logBound_114 n hn0Impl hnle).rootInProof_11.T := by
    show (sc.T ^ ce)⁻¹ ≤ 1 / sc.T
    rw [one_div]; exact inv_anti₀ hLtOfLtOfLeIdentity (le_self_pow₀ coefficientNormInProof (by omega))
  have hee : sc.e ≤ (sc.T ^ ce)⁻¹ :=
    hs.addLeLog.trans (inv_anti₀ (pow_pos hLtOfLtOfLeIdentity _) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have h2 : (sc.logBound_114 n hn0Impl hnle).rootInProof_11.τ ≤
      (((sc.logBound_114 n hn0Impl hnle).rootInProof_11.T ^ ce)⁻¹ / (sc.logBound_114 n hn0Impl hnle).rootInProof_11.T) ^ 4 := by
    show sc.τ / 2 / 2 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4
    have hτ := sc.hPowBound_2
    have inlInProof_57 := sc.valuePos_2
    have h4 : (sc.e / sc.T) ^ 4 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg sc.valuePos.le hLtOfLtOfLeIdentity.le) (div_le_div_of_nonneg_right hee hLtOfLtOfLeIdentity.le) 4
    linarith
  have h3 : ((sc.logBound_114 n hn0Impl hnle).rootInProof_11.G / ((sc.logBound_114 n hn0Impl hnle).rootInProof_11.T ^ ce)⁻¹) ^ 20 ≤
      (sc.logBound_114 n hn0Impl hnle).rootInProof_11.ω.Λ := by
    show (sc.G / (sc.T ^ ce)⁻¹) ^ 20 ≤ sc.ω.Λ
    have hGT : sc.T ≤ sc.G := sc.maxBound
    have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
    calc (sc.G / (sc.T ^ ce)⁻¹) ^ 20 = (sc.G * sc.T ^ ce) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G * sc.G ^ ce) ^ 20 := by gcongr
      _ = sc.G ^ (20 * (ce + 1)) := by ring
      _ ≤ sc.G ^ (c0 + 1) := pow_le_pow_right₀ hG1Impl (by omega)
      _ ≤ sc.ω.Λ := hs.hPowBound_15
  have hE : ∀ c : ℕ, c ≤ c0 → AddBoundThinThinData ce c B x ((sc.logBound_114 n hn0Impl hnle).rootInProof_11.maxBoundValuePos _ h0 h1 h2 h3)
      (h * Real.exp (-(k₀ * η))) := fun c hc => IsLittleOLogRpowAtTopRpowLtRpowOfTheory.coefficientNormMaxBound hD hx1 hc hExpIdentity_100 h0 h1 h2 h3 (hs.mulBoundInProof_223 hExpEqBy_106)
  have hEnvIdentity : ResidueFamilyEstimates.TendstoNhdsCondition ((sc.logBound_114 n hn0Impl hnle).rootInProof_11.maxBoundValuePos _ h0 h1 h2 h3) := by
    refine ⟨by exact le_trans (hPowIdentity_731 ()) hHxpos_5, subIff_4, ?_⟩
    show (sc.T ^ ce)⁻¹ ≤ sc.T ^ (-20 : ℝ)
    rw [Real.rpow_neg hLtOfLtOfLeIdentity.le]; norm_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_26)
  refine ⟨(sc.logBound_114 n hn0Impl hnle).rootInProof_11.maxBoundValuePos _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, hEnvIdentity,
    fun c hc => hE c (by omega), hxTImpl, hLogEqLogNonneg_12, hLogEqLogLeLog_20, hs.hLogBound_5, ?_, ?_, ?_⟩
  · intro c hc Θ hOneStrictBound_2 hTBound_3 M hM
    have hEcImpl := hE c (by omega)
    have hLeTransIdentity_64 : (n : ℝ) ≤ Θ := le_trans (le_self_pow₀ hLeTransIdentity_3 (by norm_num) : (n : ℝ) ≤ (n : ℝ) ^ 4) hOneStrictBound_2
    have hZeroLtIffIdentity : 0 < Θ := by linarith
    have hAddIdentity_284 : ((K * subalgebraMatrixOfReal : ℕ) : ℝ) + 1 ≤ h₀ := by push_cast; linarith
    have hMulEqBy_193 : K * subalgebraMatrixOfReal ≤ ⌈h₀⌉₊ := by
      have : ((K * subalgebraMatrixOfReal : ℕ) : ℝ) ≤ ⌈h₀⌉₊ := by linarith [Nat.le_ceil h₀]
      exact_mod_cast this
    have hKc : K * c ≤ K * subalgebraMatrixOfReal := Nat.mul_le_mul_left K hc
    have hAddIdentity_383 : K * c ≤ c0 + 1 := by omega
    have hMulEqBy_282 : ((K * c : ℕ) : ℝ) ≤ h₀ := by
      have : ((K * c : ℕ) : ℝ) ≤ ((K * subalgebraMatrixOfReal : ℕ) : ℝ) := by exact_mod_cast hKc
      linarith
    refine
      { subfieldIdentity_2 := hEnvIdentity
        addLeLog := ?_
        hLe_13 := hEcImpl.hLe_13
        mulBoundInProof_2 := hEcImpl.mulBoundInProof_2
        hPowBound := hEcImpl.hPowBound
        realInProof_7 := hEcImpl.realInProof_7
        thin := hEcImpl.thin
        powBoundInProof_17 := hEcImpl.powBoundInProof_17
        hPowBound_5 := hEcImpl.hPowBound_5
        hPowBound_10 := ?_
        maxBound := hEcImpl.hPowLeH
        hCardLePow := ?_
        hValuePos_2 := hValueNonneg_21
        hLe_3 := ?_
        logBound_22 := ?_
        hLogBound_13 := ?_
        hLogBound_7 := ?_
        hPowBound_8 := ?_
        hPowBound_16 := hEcImpl.hPowBound_15 }
    · show (sc.T ^ ce)⁻¹ ≤ (sc.T ^ c)⁻¹
      exact inv_anti₀ (pow_pos hLtOfLtOfLeIdentity _) (pow_le_pow_right₀ coefficientNormInProof (by omega))
    · show Θ ^ c ≤ sc.T
      calc Θ ^ c ≤ (x ^ K) ^ c := pow_le_pow_left₀ hZeroLtIffIdentity.le hTBound_3 c
        _ = x ^ (K * c) := by rw [← pow_mul]
        _ ≤ sc.T := hPowEqPowLePowRight_198 _ hAddIdentity_383
    · show (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
      refine le_trans hM (hxr elimInProof_8 ?_)
      have h1 : elimInProof_8 ≤ ⌈elimInProof_8⌉₊ := Nat.le_ceil elimInProof_8
      have h2 : ((1000 * ⌈elimInProof_8⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1000 * ⌈elimInProof_8⌉₊ ≤ c0 + 1)
      push_cast at h2 ⊢
      linarith
    · show η ≤ Θ ^ (-(c : ℝ))
      calc η ≤ x ^ (-h₀) := hLe_52
        _ ≤ x ^ (-((K * c : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = (x ^ K) ^ (-(c : ℝ)) := by
          rw [← Real.rpow_natCast x K, ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
        _ ≤ Θ ^ (-(c : ℝ)) := Real.rpow_le_rpow_of_nonpos hZeroLtIffIdentity hTBound_3 (by simp)
    · show Real.log sc.T ≤ Θ
      linarith
    · show Real.log sc.Y ≤ Θ
      linarith
    · show (n : ℝ) * Real.log sc.Y ≤ Θ
      have h1 := mul_le_mul_of_nonneg_left hLogEqLeTrans_8 (by positivity : (0 : ℝ) ≤ n)
      have h2 : (n : ℝ) * n ≤ (n : ℝ) ^ 4 := by
        calc (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hLeTransIdentity_3 (by norm_num)
      linarith
    · show sc.T ^ (-(1 / 2 : ℝ)) ≤ η
      have ha : a ≤ ⌈a⌉₊ := Nat.le_ceil a
      have ha2Impl : ((2 * ⌈a⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * ⌈a⌉₊ ≤ c0 + 1)
      push_cast at ha2Impl
      calc sc.T ^ (-(1 / 2 : ℝ)) ≤ (x ^ (c0 + 1)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hxTImpl (by norm_num)
        _ = x ^ (-(((c0 + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
        _ ≤ x ^ (-a) := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
        _ ≤ η := hOneBound_22
  · intro m hm lo U hlo hU
    have hHxpos_3 := hE cS (by omega)
    have hLeAddOfNonnegLeftIdentity : 1 ≤ h₀ := by
      have : (0 : ℝ) ≤ (K : ℝ) * subalgebraMatrixOfReal := by positivity
      linarith
    have hLe_62 : η ≤ 1 / 50 := by
      calc η ≤ x ^ (-h₀) := hLe_52
        _ ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x⁻¹ := Real.rpow_neg_one x
        _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) hLeTransIdentity_119
    have hL0Impl : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
    have hL1Impl : Real.log 1.8 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8); linarith
    have hw0 : (0 : ℤ) ≤ logInProof_3 η := Int.ceil_nonneg (div_nonneg hL0Impl.le hValueNonneg_21.le)
    have hExpEqCeilLtAddOne : (logInProof_3 η : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
    have hMulEqMapDiv : (logInProof_3 η : ℝ) * η ≤ Real.log 1.8 + η := by
      have := mul_le_mul_of_nonneg_right hExpEqCeilLtAddOne.le hValueNonneg_21.le
      rw [add_mul, div_mul_cancel₀ _ hValueNonneg_21.ne', one_mul] at this
      exact this
    have hExpEqBy_17 : Real.exp ((logInProof_3 η : ℝ) * η) ≤ 4 := by
      have h2 : η ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.exp ((logInProof_3 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 1.8 * 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        _ ≤ 4 := by norm_num
    have hPowEqBy_618 : η⁻¹ ≤ x ^ a := by
      have := inv_anti₀ (Real.rpow_pos_of_pos hxpos _) hOneBound_22
      rwa [Real.rpow_neg hxpos.le, inv_inv] at this
    have hwTImpl : (logInProof_3 η : ℝ) ≤ sc.T := by
      have h1 : x ^ a ≤ x ^ ⌈a⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a)
      have h2 : x ^ ⌈a⌉₊ + 1 ≤ x ^ (⌈a⌉₊ + 1) := by
        have hp := one_le_pow₀ (M₀ := ℝ) hx1 (n := ⌈a⌉₊)
        have hp2 : x ^ ⌈a⌉₊ * 2 ≤ x ^ ⌈a⌉₊ * x :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [pow_succ]; linarith
      have h3 := hPowEqPowLePowRight_198 (⌈a⌉₊ + 1) (by omega)
      have h4 : Real.log 1.8 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 hValueNonneg_21.le) hL1Impl
      linarith
    refine hcSImpl cS le_rfl B x w _ _ η m 0 (logInProof_3 η) lo U hHxpos_3 hEnvIdentity hValueNonneg_21 hLe_62 hw0 ?_ ?_ ?_ ?_ ?_ hm hlo hU
    · simpa using hExpEqBy_17
    · simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact coefficientNormInProof
    · simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hD.hLe_13
    · show Real.exp ((logInProof_3 η : ℝ) * η) ≤ sc.T
      linarith
    · push_cast; simp only [sub_zero]; exact hwTImpl
  · intro q _ p hp J
    obtain ⟨LamAlgebraicNumbersCondition, hJ1⟩ := J.existsLogBound w n hn0Impl hnlt hp (by linarith)
    obtain ⟨NumberFieldIsCMCondition, hJ2⟩ := PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w LamAlgebraicNumbersCondition (sc' := (sc.logBound_114 n hn0Impl hnle).rootInProof_11.maxBoundValuePos _ h0 h1 h2 h3)
      rfl rfl rfl rfl le_rfl hee le_rfl le_rfl LamAlgebraicNumbersCondition.hat
    exact ⟨NumberFieldIsCMCondition, hJ2.trans hJ1⟩

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
