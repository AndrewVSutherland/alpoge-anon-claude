module
public import P.GaloisPrimeEstimates.TowerConstants.MGePowLePowRight
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.TowerConstants.ExpBound2
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroLogCondition
public import P.GaloisPrimeEstimates.ProfileRealization.PowGtMin
public import P.GaloisPrimeEstimates.TowerConstants.LogLePrim
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.DepthMeasures.MatrixEqCard
public import P.GaloisPrimeEstimates.TowerConstants.PowLeAdd
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.DepTauCardDepData

private theorem primesGtLog {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition)
    {S : ℝ} (hS : 0 ≤ S) (h : ℕ) (β : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] (ℓ h₀ l : ℝ) (j : ℤ) {B e : ℝ}
    (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun μ =>
      (matrixEqCard (2 ^ h) α (logInProof_12 (fun x => (measurableNNRealHbase (200 * ℓ) (maxMinToNNReal (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) β (fun _ => q) B e := by
  have hfunImpl : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun μ =>
      (matrixEqCard (2 ^ h) α (logInProof_12 (fun x => (measurableNNRealHbase (200 * ℓ) (maxMinToNNReal (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [MeasurableFloorMeasurableOfTheory.mulEqZero_11, matrixEqCard, digitsInProof, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [hfunImpl]
  intro X _
  exact (w.isRatExt ω hS 1 _).mono hB he

set_option maxHeartbeats 800000 in
theorem expBound_11 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : NeZeroAlgebraMapCondition L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (g : TendstoFinsetSumCondition) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (j₁ j₂ : ℤ),
      w.AlgebraMapCondition_7 κ ω g Lp m h k Y ℓ S G wd → LogCondition κ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.expInProof_8 Lp / 2 * Real.exp (((j₂ : ℝ) + icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => digitsInProof fun μ =>
          (matrixEqCard (2 ^ h) α (logInProof_12 ((fun x => (measurableNNRealHbase (200 * ℓ) (maxMinToNNReal (1 / 20)) x : ℝ))) (1 / 20)
            ((m : ℝ) ^ 40)⁻¹ (g.expInProof_8 Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, logInProof_12 ((fun x => (measurableNNRealHbase (200 * ℓ) (maxMinToNNReal (1 / 20)) x : ℝ)))
            (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.expInProof_8 Lp / 2) j₁ j₂ μ) +
          g.expInProof_8 Lp / 2 * Real.exp (((j₂ : ℝ) + icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ))
        ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := expBound_19 L hP
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd j₁ j₂ injectiveAlgebraMap_25 containsSpecialLinearLog hj₁ hj₁₂ htop
  have hR := injectiveAlgebraMap_25.1
  have hreg : w.UltrafilterFilterAtTopUniformOnData ω S G := injectiveAlgebraMap_25.powBoundAlgebraMap
  rcases hj₁₂.lt_or_eq with hlt | heq
  swap
  · subst heq
    have hj0 : 0 ≤ g.expInProof_8 Lp := by
      unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11
      have := g.hValuePos
      positivity
    have hValueNonneg_25 : (0 : ℝ) ≤ 200 * ℓ := by linarith [hR.hLe_8]
    have hq0Impl : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg q
    refine primesGtLog w ω (by linarith [hR.powBoundAlgebraMap.1]) h β _ _ _ j₁ ?_ (by positivity)
    simp only [MeasurableFloorMeasurableOfTheory.mulEqZero_11, integral_zero, mul_zero, zero_add]
    positivity
  set h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹ with hh₀
  set ρ : ℕ := icc_2 (1 / 20) h₀ with hρ
  set j₀ : ℝ := g.expInProof_8 Lp with hMulLeAdd
  set T : ℝ := 4 * ((m : ℝ) ^ 2 * wd) with hT
  set t : ℝ := j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) with ht
  set φ : ℝ → ℝ := logInProof_12 (fun x => (measurableNNRealHbase (200 * ℓ) (maxMinToNNReal (1 / 20)) x : ℝ)) (1 / 20) h₀
    (j₀ / 2) j₁ j₂ with hφ
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hPowIdentity_33 : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hPowEqPowLePowRight_34 : (m : ℝ) ^ 400 ≤ S := (pow_le_pow_right₀ hm1 (by omega)).trans hR.hPowLeS
  have hS : (100 : ℝ) ≤ S := hR.powBoundAlgebraMap.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hmSImpl : (m : ℝ) ≤ S := (le_self_pow₀ hm1 (by norm_num)).trans hPowEqPowLePowRight_34
  have hℓ : (200 : ℝ) ≤ ℓ := hR.hLe_8
  have hL1Impl : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hLLeM : (200 * ℓ) ^ c ≤ (m : ℝ) := (pow_le_pow_right₀ hL1Impl (by omega)).trans hR.hPowLeM
  have hMem_24 : ℓ ≤ (m : ℝ) := by
    have := (le_self_pow₀ hL1Impl (by omega : c + 50 ≠ 0)).trans hR.hPowLeM
    linarith
  have hLogBound_40 := hR.hLogBound_9
  have logInProof_153 : Real.log m ≤ ℓ := (Real.log_le_log hm0 hmSImpl).trans hLogBound_40
  have realInProof_128 : (h : ℝ) ≤ 10 * ℓ := MeasurableFloorMeasurableOfTheory.mulBoundInProof_69 hm0 (by linarith) hR.powBoundInProof_5 logInProof_153
  have hpr : 1 ≤ g.expInProof_11 Lp := by
    unfold TendstoFinsetSumCondition.expInProof_11
    exact Real.one_le_exp (by have := g.hValuePos_2; positivity)
  have hPowEqOneLePow_10 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have hPowEqBy_33 : S ^ (c + 50) ≤ j₀ := by
    have h1 : S ^ (c + 50) ≤ (S * g.expInProof_11 Lp) ^ (c + 50) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _
    have h2 := hR.hExpBound
    have h3 : g.β ≤ j₀ := by
      rw [hMulLeAdd]; unfold TendstoFinsetSumCondition.expInProof_8; exact le_mul_of_one_le_right g.hValuePos.le hpr
    linarith
  have hPowEqPowLePowRight_9 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
  have hPowEqPowLePowLeft_15 : (100 : ℝ) ^ 50 ≤ S ^ 50 := pow_le_pow_left₀ (by norm_num) hS 50
  have hLeMulOfOneLeRight_4 : 1 ≤ j₀ / 2 := by norm_num at hPowEqPowLePowLeft_15; linarith
  have hLeMulOfOneLeRight_3 : 0 < j₀ / 2 := by linarith
  have hLeMulOfOneLeRight_2 : (0 : ℝ) ≤ j₂ := by exact_mod_cast hj₁.trans hj₁₂
  have hWithZeroIdentity : 1 ≤ Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
    Real.one_le_exp (by positivity)
  have htjImpl : j₀ / 2 ≤ t := le_mul_of_one_le_right hLeMulOfOneLeRight_3.le hWithZeroIdentity
  have ht0Impl : 0 ≤ t := by linarith
  have htS : S ^ 50 / 2 ≤ t := by linarith
  have htT : t ≤ T := htop
  have hT2Impl : 2 ≤ T := by norm_num at hPowEqPowLePowLeft_15; linarith
  have hIndepGt : T ^ 4 ≤ G := hR.hPowLeG_2
  have hLogBound_37 : Real.log T ≤ ℓ := by
    have h1 : Real.log (T ^ 4) ≤ Real.log G := Real.log_le_log (by positivity) hIndepGt
    rw [Real.log_pow] at h1
    have h2 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have := hR.hLogBound_10
    push_cast at h1
    linarith
  have hAddEqBy_22 : ((j₂ : ℝ) + ρ) * h₀ ≤ ℓ := by
    have h1 : Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ T :=
      calc Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
            le_mul_of_one_le_left (Real.exp_pos _).le hLeMulOfOneLeRight_4
        _ ≤ T := htT
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have hD0 : (0 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast sub_nonneg.mpr hj₁₂
  have hDle : (((j₂ - j₁ : ℤ) : ℝ)) ≤ ℓ * (m : ℝ) ^ 40 := by
    have h1 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := by
      push_cast
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
      linarith
    calc (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := h1
      _ = ((j₂ : ℝ) + ρ) * h₀ * (m : ℝ) ^ 40 := by rw [hh₀, inv_mul_cancel_right₀ hPowIdentity_33.ne']
      _ ≤ ℓ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hAddEqBy_22 hPowIdentity_33.le
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra hNeInProof
    rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
    have := ω.expLeAdd
    rw [hNeInProof, Finset.sum_empty] at this
    norm_num at this
  have consValFinOne := hR.thin
  have hTS : 1 ≤ T * S := one_le_mul_of_one_le_of_one_le (by linarith) hS1
  have hPowIdentity_58 : S ^ (c + 50) ≤ (T * S) ^ (c + 50) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) _
  have hPowIdentity_98 : (T * S) ^ (c + 50) ≤ (Y : ℝ) := hR.hPowLeY
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := by linarith
  have hPY : ∀ P ∈ ω.S, (Y : ℝ) < P ∧ (P : ℝ) ≤ 2 * Y := by
    intro P hP
    obtain ⟨h1, h2⟩ := consValFinOne P hP
    refine ⟨by exact_mod_cast h1, h2.trans ?_⟩
    have : (S ^ (c + 50))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hPowEqOneLePow_10
    calc (Y : ℝ) * (1 + (S ^ (c + 50))⁻¹) ≤ Y * (1 + 1) := by gcongr
      _ = 2 * Y := by ring
  have hLogBound_41 : Real.log Y ≤ ℓ :=
    (Real.log_le_log (by linarith) (hPY P₀ hP₀).1.le).trans (hR.hLogLePow P₀ hP₀)
  obtain ⟨hQExpansionIdentity, logInProof_150⟩ := containsSpecialLinearLog
  have hPowBound_79 : (Y : ℝ) * (T * S) ^ (c + 50) ≤ q := by
    have := hQExpansionIdentity P₀ hP₀
    rw [pow_one] at this
    exact (mul_le_mul_of_nonneg_right (hPY P₀ hP₀).1.le (by positivity)).trans this
  have hq1Impl : (1 : ℝ) ≤ q := (one_le_mul_of_one_le_of_one_le hHahnSeriesIdentity (one_le_pow₀ hTS)).trans hPowBound_79
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
  have mvPolynomialInProof_11 : 4 * S ^ 20 ≤ (T * S) ^ (c + 50) :=
    calc 4 * S ^ 20 ≤ S * S ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = S ^ 21 := by ring
      _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
      _ ≤ (T * S) ^ (c + 50) := hPowIdentity_58
  have realInProof_31 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
    intro P hP
    have h1 := hQExpansionIdentity P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one] at h1 ⊢
    calc 4 * (P : ℝ) * S ^ 20 = P * (4 * S ^ 20) := by ring
      _ ≤ P * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left mvPolynomialInProof_11 hP0
      _ ≤ q := h1
  obtain ⟨hByIdentity_14, D₁, hLeTransIdentity_24, hPowBound_73, hZcLeLog_2⟩ := MeasurableFloorMeasurableOfTheory.logIdentity_34 (q := q) (h := h) hq1Impl hS1 (by linarith) hLogBound_40 realInProof_128
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  have : NeZero q₁ := ⟨by
    intro h0
    have : (q₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith⟩
  set z : ℝ := Real.log q₁ with hz
  have hz0Impl : 0 ≤ z := by rw [hZcLeLog_2]; linarith
  have hOneBound_39 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hMem_24 2
    calc (m : ℝ) * ℓ ^ 2 ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this hm0.le
      _ = (m : ℝ) ^ 3 := by ring
  have hz2 : z ≤ 2 * (m : ℝ) ^ 3 := by
    rw [hZcLeLog_2]
    have : 420 * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hMem_24 2
      calc 420 * ℓ ^ 2 ≤ 420 * (m : ℝ) ^ 2 := by linarith
        _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (m : ℝ) ^ 3 := by ring
    linarith
  have hPowEqLeTrans_21 : 2 * (m : ℝ) ^ 3 ≤ S := by
    calc 2 * (m : ℝ) ^ 3 ≤ m * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hPowEqPowLePowRight_34
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.cardLeAlgebraMap).trans (injectiveAlgebraMap_25.2.2.trans hMem_24)
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hDistStrictBound : (Fintype.card w.D : ℝ) * z ≤ S := by
    have h1 : (Fintype.card w.D : ℝ) * z ≤ m * (2 * (m : ℝ) ^ 3) :=
      mul_le_mul hd hz2 hz0Impl hm0.le
    have h2 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 400 := by
      have h5 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 5 := by
        have : (2 : ℝ) * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith [this]
      exact h5.trans (pow_le_pow_right₀ hm1 (by norm_num))
    linarith
  have hDLtQ : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul_of_nonneg_left logInProof_150 hd0Impl).trans injectiveAlgebraMap_25.cardLeOne
  have unitInProof_3 : w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q₁) := fun _ =>
    ⟨hDistStrictBound, fun P hP => (realInProof_31 P hP).trans hByIdentity_14⟩
  have elimSym_2 : w.MatrixPosCardBitsData ω S 1 (fun _ : Fin (2 ^ h) => q) := fun _ =>
    ⟨hDLtQ, realInProof_31⟩
  obtain ⟨b, hNormEqLtOfLeOfLt_2, hLogPos, hPowEqBy_18, hLogBound_53⟩ := MeasurableFloorMeasurableOfTheory.logPos_8 hHahnSeriesIdentity hS hℓ hLogBound_41 hLogBound_40
  have : NeZero b := ⟨hNormEqLtOfLeOfLt_2.ne'⟩
  have hPowIdentity_15 : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b := by
    intro P hP
    have h1 := (hPY P hP).2
    calc 8 * (P : ℝ) * S ^ 21 ≤ 8 * (2 * Y) * S ^ 21 := by gcongr
      _ = 16 * Y * S ^ 21 := by ring
      _ ≤ b := hLogPos
  have hByIdentity_55 : b ≤ q₁ := by
    have h1 : (2 : ℝ) ^ 25 * S ^ 21 ≤ (T * S) ^ (c + 50) := by
      have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
      calc (2 : ℝ) ^ 25 * S ^ 21 ≤ S ^ 4 * S ^ 21 :=
            mul_le_mul_of_nonneg_right (by norm_num at h4 ⊢; linarith) (by positivity)
        _ = S ^ 25 := by ring
        _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
        _ ≤ (T * S) ^ (c + 50) := hPowIdentity_58
    have h2 : (b : ℝ) ≤ q₁ :=
      calc (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := hPowEqBy_18
        _ = Y * (2 ^ 25 * S ^ 21) := by ring
        _ ≤ Y * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ q := hPowBound_79
        _ ≤ q₁ := hByIdentity_14
    exact_mod_cast h2
  have hLeMulOfOneLeRight : 0 < h₀ := by positivity
  have hPowEqBy_69 : h₀ ≤ (1 / 20) ^ 2 / 100 := by
    calc h₀ ≤ ((10 : ℝ) ^ 6)⁻¹ := inv_anti₀ (by norm_num) (hm.trans (le_self_pow₀ hm1 (by norm_num)))
      _ ≤ (1 / 20) ^ 2 / 100 := by norm_num
  have hBallMembership : (200 * ℓ) ^ c ≤ S ^ ((1 : ℝ) / 4) := by
    apply MeasurableFloorMeasurableOfTheory.xLePow_10 (by positivity)
    calc ((200 * ℓ) ^ c) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hLLeM 4
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hPowEqPowLePowRight_34
  have hDS : (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S := by
    rw [Real.le_sqrt hD0 (by linarith)]
    have : ℓ * (m : ℝ) ^ 40 ≤ (m : ℝ) ^ 41 :=
      calc ℓ * (m : ℝ) ^ 40 ≤ m * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hMem_24 hPowIdentity_33.le
        _ = (m : ℝ) ^ 41 := by ring
    calc (((j₂ - j₁ : ℤ) : ℝ)) ^ 2 ≤ ((m : ℝ) ^ 41) ^ 2 := pow_le_pow_left₀ hD0 (hDle.trans this) 2
      _ = (m : ℝ) ^ 82 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hPowEqPowLePowRight_34
  have hSc : S ^ c ≤ j₀ / 2 * Real.exp (j₁ * h₀) := by
    have h1 : 1 ≤ Real.exp (j₁ * h₀) := Real.one_le_exp (by
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      positivity)
    have h2 : S ^ c * 2 ≤ S ^ (c + 50) := by
      rw [pow_add]
      have : (2 : ℝ) ≤ S ^ 50 := by norm_num at hPowEqPowLePowLeft_15; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc S ^ c ≤ j₀ / 2 := by linarith
      _ ≤ j₀ / 2 * Real.exp (j₁ * h₀) := le_mul_of_one_le_right hLeMulOfOneLeRight_3.le h1
  have htY : t ^ c ≤ (Y : ℝ) :=
    (pow_le_pow_left₀ ht0Impl (htT.trans (le_mul_of_one_le_right (by linarith) hS1)) c).trans
      ((pow_le_pow_right₀ hTS (by omega)).trans hPowIdentity_98)
  have realInProof_49 : t ^ 4 ≤ G := (pow_le_pow_left₀ ht0Impl htT 4).trans hIndepGt
  have floorNatCast : ω.LowStepFtopData (t ^ c) (Real.exp (200 * ℓ)) := by
    intro P hP
    refine ⟨htY.trans (hPY P hP).1.le, ?_⟩
    have hPosOfMulPosRightIdentity : (0 : ℝ) < P := by have := (hPY P hP).1; linarith
    rw [← Real.log_le_iff_le_exp hPosOfMulPosRightIdentity]
    have := hR.hLogLePow P hP
    linarith
  have hPowEqBy_59 : w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ :=
    PairMemDomUpperData.SubalgebraIdealCondition.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) injectiveAlgebraMap_25.2.1
  have hCoeffMemS : z ≤ S ^ ((1 : ℝ) / 4) := by
    apply MeasurableFloorMeasurableOfTheory.xLePow_10 hz0Impl
    calc z ^ 4 ≤ (2 * (m : ℝ) ^ 3) ^ 4 := pow_le_pow_left₀ hz0Impl hz2 4
      _ = 16 * (m : ℝ) ^ 12 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 16 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have expInProof_148 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 16 :=
            calc (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 12 :=
                  mul_le_mul_of_nonneg_right expInProof_148 (by positivity)
              _ = (m : ℝ) ^ 16 := by ring
          linarith
      _ ≤ S := hPowEqPowLePowRight_34
  have hAlgebraMapIdentity_151 : w.algebraMapInProof ≤ 200 * ℓ := by linarith [injectiveAlgebraMap_25.2.2]
  have hMulIdentity_48 := hc w ω β S G (200 * ℓ) (1 / 20) h₀ (j₀ / 2) z Y b q₁ j₁ j₂ hreg hAlgebraMapIdentity_151 (by linarith)
    (hLogBound_40.trans (by linarith)) (hR.hLogBound_10.trans (by linarith)) hBallMembership (by norm_num) (by norm_num)
    (by rw [one_div_one_div]; linarith) hLeMulOfOneLeRight hPowEqBy_69 hlt hDS hLeMulOfOneLeRight_3 hSc htY realInProof_49 floorNatCast hPowEqBy_59 hPowIdentity_15 hLogBound_53 unitInProof_3 hByIdentity_55 le_rfl hCoeffMemS
  have hmem := MeasurableFloorMeasurableOfTheory.mulMemIcc (β := j₀ / 2) hL1Impl hLeMulOfOneLeRight hPowEqBy_69 j₁ j₂
  have hIS := MeasurableFloorMeasurableOfTheory.expNonneg_2 hL1Impl hLeMulOfOneLeRight hPowEqBy_69 hLeMulOfOneLeRight_3 j₁ j₂
  obtain ⟨hst, hPrimesGt⟩ := MeasurableFloorMeasurableOfTheory.measurableConditionLeOne_2 (β := j₀ / 2) hL1Impl hLeMulOfOneLeRight hPowEqBy_69 j₁ j₂
  have hIsSaturatedIdentity : ∀ P ∈ ω.S, MeasurableCondition 1 ((fun (_ : Nat.Primes) => digitsInProof fun μ => (φ μ).toNNReal) P) :=
    fun _ _ => hst
  have hΘ : ∀ P ∈ ω.S, ∀ n μ, (((fun (_ : Nat.Primes) => digitsInProof fun μ => (φ μ).toNNReal) P n μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun _ _ => hPrimesGt
  have hA : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply MeasurableFloorMeasurableOfTheory.xLePow_10 (by positivity)
    calc ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hR.powBoundInProof_5 4
      _ = 16 * (m : ℝ) ^ 24 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 28 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have expInProof_148 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 28 :=
            calc (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 24 :=
                  mul_le_mul_of_nonneg_right expInProof_148 (by positivity)
              _ = (m : ℝ) ^ 28 := by ring
          linarith
      _ ≤ S := hPowEqPowLePowRight_34
  have hValueNonneg_23 : (0 : ℝ) ≤ (200 * ℓ) ^ c := by positivity
  have hErrBound := MeasurableFloorMeasurableOfTheory.powBoundInProof_212 (h := h) hm hPowEqPowLePowRight_34 hMem_24 hValueNonneg_23 hLLeM hD0 hDle hR.powBoundInProof_5 realInProof_128
  have hPowEqHmono_2 : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have hToSubringIdentity : 0 ≤ 1 / S := by positivity
  have hDetEqBy := MeasurableFloorMeasurableOfTheory.powLeG (h := h) (Λ := (200 * ℓ) ^ c) hm hmSImpl hS hR.powBoundAlgebraMap.2.1 hT2Impl hIndepGt hIS.1 hIS.2 htT hz0Impl hz2 hValueNonneg_23 hLLeM
    hMem_24 realInProof_128
  have hLeRflIdentity_10 := powGtMin w hreg hA le_rfl hS1 rfl elimSym_2 unitInProof_3 hIsSaturatedIdentity hΘ hDetEqBy
    (by rw [div_one] at hErrBound; linarith) hMulIdentity_48
  rw [← MeasurableFloorMeasurableOfTheory.primesIdentity_2 (φ := φ) (fun μ => (hmem μ).1)]
  refine hLeRflIdentity_10.localResolutionDataMatrix ?_ ?_
  · rw [div_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_add]
    exact MeasurableFloorMeasurableOfTheory.powLeAdd_9 hm hmSImpl hS hℓ hMem_24 htS hIS.1 hIS.2 hZcLeLog_2 hPowBound_73 hz2
      (one_le_pow₀ hL1Impl) (pow_le_pow_right₀ hL1Impl (by norm_num)) realInProof_128
  · exact hErrBound

end ZeroFreeHalfPlane.Field.QuantitativeImpl
