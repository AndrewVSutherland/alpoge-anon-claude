module

public import P.ResidueConePoints.GaloisConjugateShifts.RangeInclusionCard
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.GaloisShiftParameters.AppIdentity
public import P.ResidueBoxFamilies.GaloisShiftParameters.ResGtBMembership
public import P.ResidueBoxFamilies.GaloisShiftParameters.ExpBound2
public import P.ResidueBoxFamilies.GaloisShiftParameters.MaxBoundValuePos
public import P.ResidueBoxFamilies.GaloisShiftParameters.NumberFieldLogHeightCondition
public import P.ResidueBoxFamilies.GaloisShiftParameters.ExpBound3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def galInProof_2 (A x : ℝ) : ℕ := ⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10

def comapIffValuation_2 (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) : ℝ := 100 * Real.log (max (intermediateFieldAdjoin_6 w₀ ϖ) 4) + 1

theorem LogbRpowAddTheory.indepCondition_10 {c c' : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hs : IndepCondition c B x sc h) (hx : 1 ≤ x)
    (hc : c' ≤ c) : IndepCondition c' B x sc h := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hs.hPowLeH
  have hhT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have isPreconnectedInProof_12 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
  have hLogEqLeMulOfOneLeLeft : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hhT hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) isPreconnectedInProof_12
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.tEqLeSelfPowLe, hs.n_eq, hs.addLeLog.trans hinv, hs.hLe_13, hs.hMulBound_14,
    isPreconnectedInProof_12.trans hs.hPowLeH, hLogEqLeMulOfOneLeLeft.trans hs.mulBoundInProof_2, hLogEqLeMulOfOneLeLeft.trans hs.hPowBound, hs.realInProof_7, fun P hP => ?_, hs.powBoundInProof_17,
    hs.hLogBound_5, hLogEqLeMulOfOneLeLeft.trans hs.hPowBound_5, (pow_le_pow_right₀ hG1Impl hc).trans hs.hPowBound_15⟩
  exact ⟨(hs.thin P hP).1, (hs.thin P hP).2.trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem LogbRpowAddTheory.scIdentity_8 {c countableAlgebraicNumbers : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hs : IndepCondition c B x sc h) (hx : 1 ≤ x)
    (hc : 20 * (countableAlgebraicNumbers + 2) ≤ c) : ∃ sc' : UltrafilterTendstoAtTopRepData, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.T = sc.T ∧
      sc'.e = (sc.T ^ (countableAlgebraicNumbers + 1))⁻¹ ∧ sc'.τ = sc.τ ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      IndepCondition countableAlgebraicNumbers B x sc' h := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have h0 : 0 < (sc.T ^ (countableAlgebraicNumbers + 1))⁻¹ := by positivity
  have h1 : (sc.T ^ (countableAlgebraicNumbers + 1))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (Nat.succ_ne_zero _))
  have hee : sc.e ≤ (sc.T ^ (countableAlgebraicNumbers + 1))⁻¹ :=
    hs.addLeLog.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have h2 : sc.τ ≤ ((sc.T ^ (countableAlgebraicNumbers + 1))⁻¹ / sc.T) ^ 4 :=
    sc.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le) (div_le_div_of_nonneg_right hee hT0Impl.le) 4)
  have h3 : (sc.G / (sc.T ^ (countableAlgebraicNumbers + 1))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (countableAlgebraicNumbers + 1)) ^ 20 ≤ (sc.G * sc.G ^ (countableAlgebraicNumbers + 1)) ^ 20 := by
          gcongr; exact sc.maxBound
      _ = sc.G ^ (20 * (countableAlgebraicNumbers + 2)) := by rw [← pow_succ', ← pow_mul]; ring_nf
      _ ≤ sc.G ^ c := pow_le_pow_right₀ hG1Impl hc
      _ ≤ sc.ω.Λ := hs.hPowBound_15
  refine ⟨sc.maxBoundValuePos _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (LogbRpowAddTheory.indepCondition_10 hs hx (by omega)).maxBoundValuePos _ h0 h1 h2 h3 ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (Nat.le_succ _))

theorem LogbRpowAddTheory.valueNonneg_434 (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) : 0 ≤ intermediateFieldAdjoin_6 w₀ ϖ := by
  unfold intermediateFieldAdjoin_6
  split_ifs with hϖ
  · exact (Classical.choose_spec (existsNeZeroMatrix w₀ hϖ.1 hϖ.2)).1.le
  · exact le_rfl

open Classical in
set_option maxHeartbeats 800000 in
theorem logLeSc (w₀ : PairMemDomUpperData L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (elimNode : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hLe_68 : β₀ ≤ 1 / 100) :
    ∀ A a aQ scInProof_10 : ℝ, 0 ≤ A → ∃ c₀ : ℝ, scInProof_10 ≤ c₀ ∧ 0 < c₀ ∧ ∀ countableAlgebraicNumbers : ℕ, ∃ c : ℕ, countableAlgebraicNumbers ≤ c ∧ ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, ArtinLSeriesCondition_3 β₀ η n (f t)) →
    ∀ w : PairMemDomUpperData L, w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData → ∀ (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), IndepConditionNumberFieldIsGalois w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∃ (G m ν : ℝ) (sc' : UltrafilterTendstoAtTopRepData) (_ : NeZero (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m)),
      IntermediateFieldValMaskMaskData w sc h n N M f β₀ η q (galInProof_2 A x) (x ^ c₀) G w₀ ϖ m ∧ h ^ 2 * x ^ (100 * c₀) ≤ G ∧
      (x ^ c₀) ^ 50 ≤ h ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ x ^ c₀ ≤ sc'.T ∧ sc'.e ≤ (x ^ c₀)⁻¹ ^ 14 ∧ sc'.τ ≤ rankLeMinpoly (x ^ c₀) ∧
      IndepCondition countableAlgebraicNumbers B x sc' h ∧
      x ^ 2 ≤ Real.log (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m) ∧ Real.log (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m) ≤ x ^ 3 ∧
      Real.log (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m) ≤ Real.log q + comapIffValuation_2 w₀ ϖ * n + Real.log x ^ 3 ∧
      Nonempty (∀ α : Fin N × Fin n × Fin M, w.derivationInProof.AtTopMeasureCondition sc' (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m)
        (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) h η)) ∧
      x ^ aQ ≤ (x ^ c₀) ^ 7 ∧ 0 ≤ ν ∧ ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 ∧ sc.n = ⌈x⌉₊ ∧
      ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
        (E : ((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)),
        IsUniformLocal (fun o i => E i o) →
          radius (resInProof_7 w P sc.n (fun β i => bMembership N n M • artinLSeries (n := n) f h η (rangeInclusion n) β i) (fun _ => s) E) ≤ ν := by
  intro A a aQ scInProof_10 hA
  have hClosureMembership : 0 ≤ intermediateFieldAdjoin_6 w₀ ϖ := LogbRpowAddTheory.valueNonneg_434 w₀ ϖ
  obtain ⟨c₀, hMaxInProof_5, hc₀, hc⟩ := LogbRpowAddTheory.addLtCard A a aQ scInProof_10 (max (intermediateFieldAdjoin_9 w₀ ϖ) (intermediateFieldAdjoin_6 w₀ ϖ))
    (intermediateFieldAdjoin_6 w₀ ϖ) (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) hA hClosureMembership
  refine ⟨c₀, hMaxInProof_5, hc₀, fun countableAlgebraicNumbers => ?_⟩
  obtain ⟨subringInProof_20, hJImpl⟩ := LogbRpowAddTheory.expBound_90
  obtain ⟨c, hBoundedDegreeIdentity_3, hcJ, hC2Nonneg, hSubring_16, hLeTransIdentity_18, hx⟩ := hc countableAlgebraicNumbers subringInProof_20
  refine ⟨c, hBoundedDegreeIdentity_3, fun B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hx B
  refine ⟨x₁, fun x hxx η hOneBound_22 hLe_52 n hn1 hnx N M f hN hM hMulEqOneLeCast hIcoInclusion w hw sc h hs q _ hq1Impl hq2Impl => ?_⟩
  have K : LogbRpowAddTheory.NumberFieldLogHeightCondition A a aQ c₀ c countableAlgebraicNumbers subringInProof_20 B (max (intermediateFieldAdjoin_9 w₀ ϖ) (intermediateFieldAdjoin_6 w₀ ϖ)) (intermediateFieldAdjoin_6 w₀ ϖ)
      (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) (galInProof_2 A x) x := hx₁ x hxx
  have hx2 : (2 : ℝ) ≤ x := K.two
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hLogLeLx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hc1 : 1 ≤ c := by omega
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hPowIdentity_736 : x ^ c ≤ sc.T := hs.tEqLeSelfPowLe
  have hxTImpl : x ≤ sc.T := (le_self_pow₀ hx1 (by omega)).trans hPowIdentity_736
  have hhT : sc.T ^ c ≤ h := hs.hPowLeH
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hhT
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hLogEqLeMulOfOneLeLeft : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)
  have hlo : (h * sc.T) ^ c ≤ sc.lo := hs.mulBoundInProof_2
  have hTleImpl : sc.T ≤ h * sc.T := le_mul_of_one_le_left hT0Impl.le hh1Impl
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.expLeAdd]; exact one_ne_zero)
  have hY : (h * sc.T) ^ c ≤ sc.Y := hlo.trans ((sc.existsComputableEffectiveCase P₀ hP₀).1.trans (sc.existsComputableEffectiveCase P₀ hP₀).2)
  have hY0Impl : 0 < sc.Y := by linarith
  have hLLeY : Real.log sc.Y ≤ B * Real.log x := hs.hLogBound_5
  have logInProof_166 : Real.log (h * sc.T) ≤ B * Real.log x :=
    calc Real.log (h * sc.T) ≤ Real.log ((h * sc.T) ^ c) := Real.log_le_log (by positivity) hLogEqLeMulOfOneLeLeft
      _ ≤ Real.log sc.Y := Real.log_le_log (by positivity) hY
      _ ≤ _ := hLLeY
  have hLogMulIdentity := Real.log_mul listHeightLog.ne' hT0Impl.ne'
  have hValueNonneg_49 := Real.log_nonneg coefficientNormInProof
  have hUnfoldIdentity_3 := Real.log_nonneg hh1Impl
  have hlh : Real.log h ≤ B * Real.log x := by linarith
  have hLogBound_42 : Real.log sc.T ≤ B * Real.log x := by linarith
  have hScInProof : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := fun P hP => by
    rw [hs.realInProof_7]; exact_mod_cast (hs.thin P hP).1
  have hPY : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ≤ sc.Y := fun P hP => (sc.existsComputableEffectiveCase P hP).2
  have hPx : ∀ P ∈ sc.ω.S, x < ((P : ℕ) : ℝ) := fun P hP => by
    linarith [hScInProof P hP, hLogEqLeMulOfOneLeLeft, hlo, hTleImpl]
  have hAddEqNEq : (sc.n : ℝ) ≤ x + 1 := by rw [hs.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hPowEqRpowNonneg_6 : x ^ (0.9 : ℝ) ≤ x := by linarith [K.hPowLeX_2, Real.rpow_nonneg hx0.le (0.9 : ℝ)]
  have hByIdentity_120 : n ≤ sc.n := by
    rw [hs.n_eq]; exact_mod_cast (hnx.trans hPowEqRpowNonneg_6).trans (Nat.le_ceil x)
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hOneBound_22
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hS1 : (1 : ℝ) ≤ x ^ c₀ := Real.one_le_rpow hx1 hc₀.le
  have hAbsoluteValue : ∀ k : ℕ, (k : ℝ) * c₀ ≤ c → (x ^ c₀) ^ k ≤ sc.T := fun k hk => by
    rw [← Real.rpow_mul_natCast hx0.le]
    calc x ^ (c₀ * k) ≤ x ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ c := Real.rpow_natCast x c
      _ ≤ sc.T := hPowIdentity_736
  have hST : x ^ c₀ ≤ sc.T := by
    simpa using hAbsoluteValue 1 (by push_cast; linarith)
  have hPowIdentity_177 : (x ^ c₀) ^ 14 ≤ sc.T := hAbsoluteValue 14 (by push_cast; linarith)
  have hValueNonneg_28 : (x ^ c₀) ^ 20 ≤ sc.T := hAbsoluteValue 20 (by push_cast; linarith)
  have hPowEqPowLePowRight_9 : (x ^ c₀) ^ 50 ≤ h := (hAbsoluteValue 50 (by push_cast; linarith)).trans (isPreconnectedInProof_12.trans hhT)
  have he1 : sc.e ≤ sc.T⁻¹ := hs.addLeLog.trans (inv_anti₀ hT0Impl isPreconnectedInProof_12)
  have hPowBound_106 : sc.e ≤ (x ^ c₀)⁻¹ ^ 14 := by
    rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) hPowIdentity_177)
  have hLe_101 : sc.τ ≤ rankLeMinpoly (x ^ c₀) := by
    show sc.τ ≤ (x ^ c₀)⁻¹ ^ 20
    have hMulEqMulNonneg_2 : 0 ≤ sc.e / sc.T := div_nonneg sc.valuePos.le hT0Impl.le
    have hMulLeOne_5 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]; linarith [sc.addLeLog, div_le_one_of_le₀ coefficientNormInProof hT0Impl.le, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one hMulEqMulNonneg_2 hMulLeOne_5 (by norm_num)
      _ ≤ sc.e := div_le_self sc.valuePos.le coefficientNormInProof
      _ ≤ (x ^ c₀)⁻¹ ^ 20 := by rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) hValueNonneg_28)
  have hPowEqOneLeRpow_6 : (1 : ℝ) ≤ x ^ (100 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have permInProof_12 : h ≤ h ^ 2 := by nlinarith
  have hBallMembership_3 : (x ^ c₀) ^ 50 ≤ h ^ 2 * x ^ (100 * c₀) :=
    hPowEqPowLePowRight_9.trans (permInProof_12.trans (le_mul_of_one_le_right (by positivity) hPowEqOneLeRpow_6))
  have hLogLeS_2 : Real.log (h ^ 2 * x ^ (100 * c₀)) ≤ x ^ c₀ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx0]
    have := K.hLogLePow_10 _ hlh; push_cast; linarith
  have hPowEqPowLePowRight : (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ sc.ω.Λ := by
    set k := ⌈100 * c₀⌉₊ with hk
    have hxk : x ^ (100 * c₀) ≤ sc.T ^ k :=
      calc x ^ (100 * c₀) ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
        _ = x ^ k := Real.rpow_natCast x k
        _ ≤ sc.T ^ k := pow_le_pow_left₀ hx0.le hxTImpl k
    have hEBound_2 : h ^ 2 * x ^ (100 * c₀) ≤ (h * sc.T) ^ (k + 2) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ hh1Impl (by omega))
        (hxk.trans (pow_le_pow_right₀ coefficientNormInProof (by omega))) (by positivity) (by positivity)
    calc (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ ((h * sc.T) ^ (k + 2)) ^ 1000 :=
          pow_le_pow_left₀ (by positivity) hEBound_2 1000
      _ = (h * sc.T) ^ (1000 * (k + 2)) := by rw [← pow_mul, Nat.mul_comm (k + 2) 1000]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hLeTransIdentity_18
      _ ≤ sc.ω.Λ := hs.hPowBound
  have hcLT : w.algebraMapInProof ≤ sc.T := by
    by_cases hAlgebraMapLeT : w.algebraMapInProof ≤ 1
    · linarith
    · push_neg at hAlgebraMapLeT
      have := Real.log_le_sub_one_of_pos hx0
      linarith [le_self_pow₀ hAlgebraMapLeT.le (by norm_num : (10 : ℕ) ≠ 0), hs.algebraMapLeS]
  have hbEq : h / (bMembership N n M : ℝ) ≤ h ^ 2 * x ^ (100 * c₀) := by
    have hK0 : (0 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha : (bMembership N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg hK0 _)
    rw [ha, Real.rpow_neg hK0, div_inv_eq_mul, ← Real.sqrt_eq_rpow]
    calc h * Real.sqrt ((N * n * M : ℕ) : ℝ) ≤ h * x ^ (100 * c₀) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hMulEqOneLeCast).trans K.hSqrtLePow_4) listHeightLog.le
      _ ≤ h ^ 2 * x ^ (100 * c₀) := mul_le_mul_of_nonneg_right permInProof_12 (by positivity)
  set m : ℝ := max (intermediateFieldAdjoin_6 w₀ ϖ) 4 ^ (50 * n) * (x ^ c₀) ^ 30 with hm
  have h4 : (0 : ℝ) < max (intermediateFieldAdjoin_6 w₀ ϖ) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm0 : 0 < m := mul_pos (pow_pos h4 _) (by positivity)
  have hPowEqCeilPos : 0 < ⌈(x ^ c₀) ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hCeilPosIdentity_5 : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  haveI hNZ : NeZero (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m) :=
    ⟨by unfold artinLSeries_42 artinLSeries_52; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q)
      (pow_ne_zero _ hPowEqCeilPos.ne')) hCeilPosIdentity_5.ne') hCeilPosIdentity_5.ne'⟩
  have hPowIdentity_957 : (0 : ℝ) < (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) := by exact_mod_cast hPowEqCeilPos
  have hScInProof_22 : (0 : ℝ) < (⌈m⌉₊ : ℝ) := by exact_mod_cast hCeilPosIdentity_5
  have hq3 : Real.log (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m : ℝ) = Real.log q +
      (2 * (galInProof_2 A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ)) := by
    unfold artinLSeries_42 artinLSeries_52
    push_cast
    rw [Real.log_mul (by positivity) hScInProof_22.ne', Real.log_mul (by positivity) hScInProof_22.ne',
      Real.log_mul hq0Impl.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have hGalEqBy : 0 ≤ 2 * (galInProof_2 A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ) := by
    have := Real.log_natCast_nonneg ⌈(x ^ c₀) ^ 20⌉₊
    have := Real.log_natCast_nonneg ⌈m⌉₊
    positivity
  have hmodImpl := K.mod n hn1 hnx (Real.log q) hq2Impl
  have hLogIdentity_202 : Real.log (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m : ℝ) ≤ x ^ 3 := by rw [hq3]; exact hmodImpl.1
  have hGalEqBy_2 : (0 : ℝ) < (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hLogIdentity_373 : Real.log q ≤ Real.log (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m : ℝ) := by rw [hq3]; linarith
  obtain ⟨sc', hScIdentity_4, hn', hT', heImpl, hτ', hG', hScIdentity_5, hY', hSMemQ⟩ :=
    LogbRpowAddTheory.scIdentity_8 hs.toIndepCondition hx1 hC2Nonneg
  have topInProof_65 : ((artinLSeries_8 β₀ η : ℤ) : ℝ) ≤ sc.T := by
    unfold artinLSeries_8
    have hAckMembershipIdentity_3 : 1 / η ≤ x ^ a := by
      have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 _) hOneBound_22
      rw [Real.rpow_neg hx0.le, one_div (x ^ a)⁻¹, inv_inv] at this; exact this
    have hDivLeDivOfNonnegRightIdentity_2 : β₀ / η ≤ 1 / η := div_le_div_of_nonneg_right (by linarith) hValueNonneg_21.le
    have := Int.ceil_lt_add_one (β₀ / η)
    have := K.tendstoGtElimDistinct
    linarith
  have hYDvdQ : sc.Y ^ sc.n * (h * sc.T ^ (countableAlgebraicNumbers + 1)) ^ subringInProof_20 ≤ (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hGalEqBy_2, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul listHeightLog.ne' (by positivity), Real.log_pow]
    have := K.matrixNeZero _ _ _ hLLeY hlh hLogBound_42 sc.n hAddEqNEq
    push_cast
    linarith
  have hqe : (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m : ℝ) ≤ Real.exp sc.T := by
    calc (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m : ℝ) = Real.exp (Real.log (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m : ℝ)) :=
          (Real.exp_log hGalEqBy_2).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr (by linarith [K.powBoundInProof_2])
  have sinInProof_4 := hJImpl (M := M) countableAlgebraicNumbers c hcJ hC2Nonneg w.derivationInProof hs.toIndepCondition hScIdentity_4 hn' hT' heImpl hτ' hG' hScIdentity_5 hY' f hβ₀ hLe_68 hValueNonneg_21
    (hLe_52.trans K.hPowBound_65) topInProof_65 hIcoInclusion hByIdentity_120 (artinLSeries_42 q (galInProof_2 A x) (x ^ c₀) m) hYDvdQ hqe
  have sizesInProof_7 : AddMonoidAlgebraCondition sc.ω sc.n n f β₀ h η :=
    ⟨listHeightLog, hValueNonneg_21, sc.nBound, hByIdentity_120, hIcoInclusion, hLe_68, hh1Impl, fun P hP => by
      linarith [hScInProof P hP, hLogEqLeMulOfOneLeLeft, hlo, hTleImpl, hTBound_2, mul_le_mul_of_nonneg_left hTBound_2 listHeightLog.le]⟩
  have hD : Fintype.card w.toSubmoduleMaskElimMaskData.D = Fintype.card w₀.toSubmoduleMaskElimMaskData.D := by rw [hw]
  refine ⟨h ^ 2 * x ^ (100 * c₀), m, Real.sqrt (2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4), sc', hNZ,
    ?_, le_rfl, hPowEqPowLePowRight_9, hScIdentity_4, hn', hT' ▸ hST, ?_, hτ' ▸ hLe_101, hSMemQ,
    hq1Impl.trans hLogIdentity_373, hLogIdentity_202, ?_, sinInProof_4, K.hPowBound_48, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).le,
    hs.n_eq, fun P hP s E hE => (le_abs_self _).trans
      (Real.abs_le_sqrt (resGtBMembership w sc f β₀ h η sizesInProof_7 hN hM P hP s E hE))⟩
  · exact
      { host := hw
        reg := ⟨⟨K.sBound_9, hBallMembership_3, hLogLeS_2, hPowEqPowLePowRight⟩, hs.thinInProof.2.1, hs.algebraMapLeS.trans K.hLogLePow_8⟩
        ST := hST
        mvPolynomialAeval_4 := hPowBound_106
        hLe_46 := hLe_101
        hAlgebraMapBound_6 := hcLT
        subInProof := sizesInProof_7
        hS := (pow_le_pow_right₀ hS1 (by norm_num)).trans hPowEqPowLePowRight_9
        hG := hbEq
        card := K.card n (N * n * M) hn1 hnx (Nat.mul_pos (Nat.mul_pos hN hn1) hM) hMulEqOneLeCast
        univIdentityMemSpan := K.univIdentityMemSpan
        hGBound := Nat.le_add_left _ _
        hPowBound_45 := hLe_52.trans K.hPowBound_45
        factorialBound := fun P hP => by
          have naturalInProof_35 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
          have hValueNonneg_30 : Real.log ((P : ℕ) : ℝ) ≤ B * Real.log x :=
            (Real.log_le_log (by linarith) (hPY P hP)).trans hLLeY
          have := K.factorialBound _ hValueNonneg_30 sc.n hAddEqNEq
          rw [← Real.log_le_log_iff (by positivity) hq0Impl, Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_rpow hx0]
          push_cast
          linarith
        hCardLeS := fun P hP => by
          show (Fintype.card w.toSubmoduleMaskElimMaskData.D : ℝ) * _ ≤ _
          rw [hD]
          exact (mul_le_mul_of_nonneg_left hLogIdentity_202 (Nat.cast_nonneg _)).trans K.mulEqCard
        hMaxLeRangeInclusion := fun P hP => by
          refine ⟨K.EncArrTopEncData.trans (hPx P hP).le, ?_⟩
          have hLamEqZeroLe : ((50 * n : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by
            push_cast; linarith [hPx P hP, K.hPowLeX_2, hnx]
          exact_mod_cast hLamEqZeroLe
        hRangeInclusionBound := ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hClosureMembership (le_max_left _ _) _) (by positivity),
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _) (by positivity)⟩
        gen := hgen
        conj := hconj
        node := elimNode }
  · rw [heImpl, inv_pow]
    exact inv_anti₀ (by positivity) (hPowIdentity_177.trans (le_self_pow₀ coefficientNormInProof (Nat.succ_ne_zero _)))
  · rw [hq3]; unfold comapIffValuation_2; linarith [hmodImpl.2]

end ArtinLSeries.GaloisConjugateShifts
