module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroMatrix6
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroMatrix3
public import P.ResidueBoxFamilies.OrderReduction.SqrtBound3
public import P.ResidueBoxFamilies.BoxPlaceSplittings.FamGtRangeIoi
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.OrderReduction.LamEqMul
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

set_option maxHeartbeats 800000 in
theorem existsNeZeroMatrix_7 (hS : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    padicAlgCl c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → AlgNumberFieldDegPadicValNatData a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.matrixInProof_10 a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (ofApply h η (matrixInProof_118 A f) α))
      (ζ' : ∀ α, NeZeroFamZModCellData w sc (e.matrixInProof_10 a q α) (ofApply h η (matrixInProof_148 e h η lam A f) α)),
    (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) → (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ' α)) →
      CondSuccCondition (e.famBox_7 hH.inj wi t R'' hH.completionIdentityGt (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl)
        (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) + o₁ sc) := by
  obtain ⟨c₁, hA⟩ := RCeilPosTheory.existsNeZeroMatrix_20 hS
  obtain ⟨c₂, hN⟩ := RCeilPosTheory.existsNeZeroMatrix_14 hS
  refine ⟨c₁ + 8 * c₂ + 1000, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl rInProof_4 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE tendstoFilter_6 hMBound_6
    hSup hEvalGtElim hR1 hR2Impl hfl cardInProof_128 hlo hLogLeU hLogBoundIdentity_2 mvPolynomialInProof_1059 hMulIdentity_61 hUT hM1 ζ ζ' hζ hζ'
  have hT := hE.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have down : ∀ c' : ℕ, c' ≤ c₁ + 8 * c₂ + 1000 →
      padicAlgCl c' Θ sc h η (Fintype.card σ) ∧ sc.T ^ c' ≤ (t : ℝ) ∧
      (∀ α, zc + c' * Real.log sc.T ≤ Real.log (q α) ∧ zc + c' * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α) ∧
        Real.log (q α) ≤ z ∧ Real.log (e.matrixInProof_10 a q α) ≤ z) ∧
      (∀ α, ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) ∧
        ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (e.matrixInProof_10 a q α)) ∧
      (∀ α, 20 * Θ + c' * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) := by
    intro c' hc'
    have hclImpl : (c' : ℝ) * Real.log sc.T ≤ ((c₁ + 8 * c₂ + 1000 : ℕ) : ℝ) * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hLogBound_37
    refine ⟨padicAlgCl.mono hc' hE, (pow_le_pow_right₀ coefficientNormInProof hc').trans tendstoFilter_6, fun α => ?_, fun α => ?_, fun α => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hfl α
      exact ⟨by linarith, by linarith, h3, h4⟩
    · obtain ⟨h1, h2⟩ := hLogBoundIdentity_2 α
      exact ⟨by linarith, by linarith⟩
    · linarith [hMulIdentity_61 α]
  obtain ⟨hE1, hMulBound_26, hfl1, hDown_10, hDown_13⟩ := down c₁ (by omega)
  have hAb := hA hH hE1 hMulBound_26 hMBound_6 hSup hEvalGtElim hR1 hR2Impl hfl1 cardInProof_128 hlo hLogLeU hDown_10 mvPolynomialInProof_1059 hDown_13 hUT ζ hζ
  obtain ⟨hE2Impl, hEquivIdentity_4, hfl2, hDown_14, hDown_11⟩ := down c₂ (by omega)
  have hLogBound := hN hH hE2Impl hEquivIdentity_4 hMBound_6 hSup hEvalGtElim hR1 hR2Impl hfl2 cardInProof_128 hlo hLogLeU hDown_14 mvPolynomialInProof_1059 hDown_11 hUT hM1 ζ hζ
  have hLogEqBy_98 : (2 : ℝ) ≤ Real.log sc.T := by
    have he1 := Real.exp_one_lt_d9
    have he2Impl : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hExpIdentity_2 : Real.exp 2 ≤ sc.T := by
      have : Real.exp 2 ≤ 9 := by rw [he2Impl]; nlinarith [Real.exp_pos 1]
      exact this.trans (le_trans (by norm_num : (9 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)).trans hT.1))
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) hExpIdentity_2
  have hTBound_3 : (2 : ℝ) ≤ Θ := hLogEqBy_98.trans hE.logBound_22
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLeT := hE.hPowBound_10
  have hHn : (1 : ℝ) ≤ Hn := by
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by have := hH.powLeCur; omega⟩
    exact le_trans (by exact_mod_cast h1) h2
  have hLogEqLogNonneg_30 : 0 ≤ Real.log Hn := Real.log_nonneg hHn
  have hValueNonneg_21 : 0 < η := hE.hValuePos_2
  have hOneBound_22 : η ≤ 1 := hE.hLe_3.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneStrictBound_2 (neg_nonpos.2 (Nat.cast_nonneg _)))
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hValueNeZero_16 : 0 ≤ ϖ := hH.hValueNonneg_7
  have hM0Impl : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have hMulIdentity_57 : ∀ α, (e.matrixInProof_10 a q α : ℝ) ≤ 2 * q α := fun α => by
    exact_mod_cast PowRpowInvNatCastMulSelfSqrtTheory.matrixLeMul_4 e hH.leSupMemUnivLe q α
  have hCastPosIdentity : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hMatrixIdentity_101 : ∀ α, (1 : ℝ) ≤ e.matrixInProof_10 a q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (e.matrixInProof_10 a q α))
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q : σ → ℕ, Q = fun α => ⌈max (Real.exp lo) ((e.matrixInProof_10 a q α : ℝ) * sc.T ^ 10)⌉₊ := ⟨_, rfl⟩
  have hMaxEqLeTrans_2 : ∀ α, 1 ≤ max (Real.exp lo) ((e.matrixInProof_10 a q α : ℝ) * sc.T ^ 10) := fun α =>
    le_max_of_le_right (one_le_mul_of_one_le_of_one_le (hMatrixIdentity_101 α) (one_le_pow₀ coefficientNormInProof))
  have hMaxIdentity_11 : ∀ α, max (Real.exp lo) ((e.matrixInProof_10 a q α : ℝ) * sc.T ^ 10) ≤ Q α := fun α => by
    rw [hQEqAdd]; exact Nat.le_ceil _
  have hMaxIdentity_9 : ∀ α, (Q α : ℝ) < max (Real.exp lo) ((e.matrixInProof_10 a q α : ℝ) * sc.T ^ 10) + 1 := fun α => by
    rw [hQEqAdd]; exact Nat.ceil_lt_add_one (by linarith [hMaxEqLeTrans_2 α])
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [hMaxEqLeTrans_2 α, hMaxIdentity_11 α]
  haveI : ∀ α, NeZero (Q α) := fun α => ⟨fun h0 => by have := hQPos α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hQ : ∀ α, (e.matrixInProof_10 a q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => (le_max_right _ _).trans (hMaxIdentity_11 α)
  have hPosOfNeZeroIdentity : ∀ α, lo ≤ Real.log (Q α) := fun α => by
    calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos lo) ((le_max_left _ _).trans (hMaxIdentity_11 α))
  have mvPowerSeriesPderiv_2 : ∀ α, Real.log (Q α) ≤ U - Real.log Hn - 20 * Real.log sc.T := fun α => by
    have hl2Impl : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hltInProof : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have b1Impl : 2 * Real.exp lo ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * Real.exp lo = Real.exp (Real.log 2 + lo) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have b2Impl : 2 * ((e.matrixInProof_10 a q α : ℝ) * sc.T ^ 10) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * ((e.matrixInProof_10 a q α : ℝ) * sc.T ^ 10) ≤ 4 * (q α : ℝ) * sc.T ^ 10 := by
            nlinarith [hMulIdentity_57 α, pow_pos hT0Impl 10]
        _ = Real.exp (Real.log 4 + Real.log (q α) + Real.log (sc.T ^ 10)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (hCastPosIdentity α),
              Real.exp_log (pow_pos hT0Impl 10)]
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            rw [Real.log_pow]
            push_cast
            linarith [hLogLeU α]
    have b4Impl : 2 * max (Real.exp lo) ((e.matrixInProof_10 a q α : ℝ) * sc.T ^ 10) ≤
        Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; exact max_le b1Impl b2Impl
    have b3Impl : (Q α : ℝ) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      linarith [hMaxIdentity_9 α, hMaxEqLeTrans_2 α]
    calc Real.log (Q α) ≤ Real.log (Real.exp (U - Real.log Hn - 20 * Real.log sc.T)) :=
          Real.log_le_log (hQPos α) b3Impl
      _ = _ := Real.log_exp _
  have hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    linarith [mvPowerSeriesPderiv_2 α]
  have MatrixCenDecData : ∀ α, w.AtTopMeasureCondition sc (Q α) (ofApply h η (matrixInProof_148 e h η lam A f) α) := fun α =>
    Classical.choice ((hSup (matrixInProof_148 e h η lam A f α) (lamInProof_21 hH α)).1 (Q α) (hPosOfNeZeroIdentity α)
      (by linarith [mvPowerSeriesPderiv_2 α]))
  have hRangeIoiOfApply : ∀ α, rangeIoi sc.n (ofApply h η (matrixInProof_148 e h η lam A f) α)
      (ofApply h η (matrixInProof_148 e h η lam A f) α) ≤ Θ := fun α => by
    have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [sc.logLe]
    have hs : ∀ j μ, (ofApply h η (matrixInProof_148 e h η lam A f) α) j μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun j μ hj =>
      ⟨((MatrixCenDecData α).supp j μ hj).1, lt_of_lt_of_le ((MatrixCenDecData α).supp j μ hj).2 sc.logLe_2⟩
    exact (rangeIoiLeLog (MatrixCenDecData α).of_applyInProof.1 (MatrixCenDecData α).le_one hHahnSeriesIdentity hs).trans hE.hLogBound_7
  have hgp : ∀ α, rangeIoi sc.n (ofApply h η (matrixInProof_148 e h η lam A f) α)
      (ofApply h η (matrixInProof_148 e h η lam A f) α) ≤ Θ ^ 2 := fun α => (hRangeIoiOfApply α).trans (by nlinarith)
  have hDetEqBy : (∑ α, rangeIoi sc.n (ofApply h η (matrixInProof_148 e h η lam A f) α)
      (ofApply h η (matrixInProof_148 e h η lam A f) α)) ≤ Θ ^ 2 * (Fintype.card σ : ℝ) := by
    calc _ ≤ ∑ _α : σ, Θ ^ 2 := Finset.sum_le_sum fun α _ => hgp α
      _ = Θ ^ 2 * (Fintype.card σ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsG : Real.sqrt (∑ α, rangeIoi sc.n (ofApply h η (matrixInProof_148 e h η lam A f) α)
      (ofApply h η (matrixInProof_148 e h η lam A f) α)) ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    calc _ ≤ Real.sqrt (Θ ^ 2 * (Fintype.card σ : ℝ)) := Real.sqrt_le_sqrt hDetEqBy
      _ = Θ * Real.sqrt (Fintype.card σ : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg Θ), Real.sqrt_sq (by linarith)]
  have hpowImpl : ∀ n : ℕ, n ≠ 0 → n ≤ c₁ + 8 * c₂ + 1000 → Θ ≤ sc.T ^ ((n : ℝ)⁻¹) := fun n hn hnc =>
    PowRpowInvNatCastMulSelfSqrtTheory.aLePow_8 hOneStrictBound_2 hn hnc hPowLeT
  have hPowBound_3 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := hpowImpl 1000 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have hPowLeT_4 : Θ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have := hpowImpl 8 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ Θ ^ c₂ := one_le_pow₀ hOneStrictBound_2
  have hPowIdentity_52 : Θ ^ c₂ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have h8Impl : (Θ ^ c₂) ^ 8 ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowLeT
    have := PowRpowInvNatCastMulSelfSqrtTheory.aLePow_8 (c := 8) (n := 8) hP1 (by norm_num) le_rfl h8Impl
    rw [one_div]; exact_mod_cast this
  have expInProof_148 : (6 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have h6Impl : (6 : ℝ) ^ 16 ≤ sc.T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ 10) 16).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 16 ≤ 5000))).trans hT.1
    have := PowRpowInvNatCastMulSelfSqrtTheory.aLePow_8 (c := 16) (n := 16) (by norm_num : (1 : ℝ) ≤ 6) (by norm_num) le_rfl h6Impl
    rw [one_div]; exact_mod_cast this
  have hOneLeSM : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have hPowEqPowSucc_4 : (Fintype.card σ : ℝ) ≤ (sc.T ^ (1 / 16 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
      exact hE.hCardLePow.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
    calc Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt ((sc.T ^ (1 / 16 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hPowEqPowSucc_4
      _ = sc.T ^ (1 / 16 : ℝ) := Real.sqrt_sq (by positivity)
  have hcoordEach_2 : sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) * sc.T ^ (1 / 16 : ℝ) = sc.T ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hT0Impl, ← Real.rpow_add hT0Impl]; norm_num
  have hT2Impl : sc.T ^ (1 / 4 : ℝ) * sc.T ^ (1 / 4 : ℝ) = sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have hPowEqBy_689 : (2 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : sc.T ^ (1 / 16 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith
  have hONonneg_2 : 0 < o₁ sc := Real.rpow_pos_of_pos hT0Impl _
  have hPrimrecSuccIdentity : o₁ sc ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hce : ResidueFamilyEstimates.artinLSeries_4 sc ≤ o₁ sc := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hCeNonneg : 0 ≤ ResidueFamilyEstimates.artinLSeries_4 sc := (Real.rpow_pos_of_pos hT0Impl _).le
  have hLogLePow_14 : (Fintype.card σ : ℝ) / sc.T ≤ o₁ sc ^ 2 := by
    have h1 : (Fintype.card σ : ℝ) / sc.T ≤ sc.T ^ (1 / 1000 - 1 : ℝ) := by
      rw [Real.rpow_sub hT0Impl, Real.rpow_one]
      exact div_le_div_of_nonneg_right hE.hCardLePow hT0Impl.le
    have h2 : o₁ sc ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 5) * 2) := by
      unfold o₁ ResidueFamilyEstimates.oneInProof; rw [Real.rpow_mul hT0Impl.le, Real.rpow_two]
    rw [h2]; exact h1.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have hLogEqBy_136 : ϖ ≤ 4 := by
    have hJ0Impl : 0 < J := by linarith [hH.powBoundInProof_9]
    have hl : Real.log J ≤ J := (Real.log_le_sub_one_of_pos hJ0Impl).trans (by linarith)
    have h10Impl : ϖ ^ 2 ≤ 10 := by
      rw [hH.hPowEqLog_2, div_le_iff₀ hJ0Impl]; nlinarith
    nlinarith only [h10Impl, hH.hValueNonneg_7]
  set s := Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) with hs
  have hs0 : 0 ≤ s := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hValueNonneg_21.le _)) (Real.sqrt_nonneg _)
  have hSBound_4 : s ≤ 4 := by
    have a1 : Real.sqrt ϖ ≤ 2 := (Real.sqrt_le_sqrt hLogEqBy_136).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num))
    have a2 : η ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hValueNonneg_21.le hOneBound_22 (by norm_num)
    have a3 : Real.sqrt (o₁ sc) ≤ 1 := (Real.sqrt_le_sqrt hPrimrecSuccIdentity).trans_eq Real.sqrt_one
    linarith
  have hSqrtIdentity_14 : ϖ ≤ s ^ 2 := by
    have : ϖ = Real.sqrt ϖ ^ 2 := (Real.sq_sqrt hH.hValueNonneg_7).symm
    have h0 : Real.sqrt ϖ ≤ s := by
      have := Real.rpow_nonneg hValueNonneg_21.le (1 / 4 : ℝ); have := Real.sqrt_nonneg (o₁ sc); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg ϖ]
  have hSupportMembership_2 : Real.sqrt η ≤ s ^ 2 := by
    have h4 : Real.sqrt η = (η ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hValueNonneg_21.le, Real.sqrt_eq_rpow]; norm_num
    have h0 : η ^ (1 / 4 : ℝ) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.sqrt_nonneg (o₁ sc); linarith
    rw [h4]; nlinarith only [h0, Real.rpow_nonneg hValueNonneg_21.le (1 / 4 : ℝ)]
  have heightOneSpectrum_6 : o₁ sc ≤ s ^ 2 := by
    have : o₁ sc = Real.sqrt (o₁ sc) ^ 2 := (Real.sq_sqrt hONonneg_2.le).symm
    have h0 : Real.sqrt (o₁ sc) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.rpow_nonneg hValueNonneg_21.le (1 / 4 : ℝ); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg (o₁ sc)]
  set e₀ := Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) with divLeDivOfNonnegRight
  have hClosedBallMembership : 0 ≤ ϖ + Real.sqrt η + o₁ sc := add_nonneg (add_nonneg hValueNeZero_16 (Real.sqrt_nonneg _)) hONonneg_2.le
  have hValueNonneg_51 : 0 ≤ e₀ := mul_nonneg (mul_nonneg (by linarith) hClosedBallMembership) (Real.sqrt_nonneg _)
  have hSqrtEqBy_15 : e₀ ≤ 3 * Θ ^ c₂ * s ^ 2 * Real.sqrt (Fintype.card σ : ℝ) := by
    rw [divLeDivOfNonnegRight]
    have : ϖ + Real.sqrt η + o₁ sc ≤ 3 * s ^ 2 := by linarith
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ Θ ^ c₂ * (3 * s ^ 2) * Real.sqrt (Fintype.card σ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hPowBound_116 : e₀ ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : ϖ + Real.sqrt η + o₁ sc ≤ 6 := by
      have : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt hOneBound_22).trans_eq Real.sqrt_one
      linarith
    rw [divLeDivOfNonnegRight, ← hcoordEach_2]
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ sc.T ^ (1 / 8 : ℝ) * 6 * sc.T ^ (1 / 16 : ℝ) :=
          mul_le_mul (mul_le_mul hPowIdentity_52 this hClosedBallMembership (by positivity)) hOneLeSM (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  have hy : ∀ X : MixedSampleSpace → ∀ α, ZMod (e.matrixInProof_10 a q α), IsUniformLocal X →
      radius ((e.famBox_7 hH.inj wi t R'' hH.completionIdentityGt (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := hLogBound X hX
    have h3 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
      rw [← hcoordEach_2]
      have hPowIdentity_902 : (1 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by linarith
      calc Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hPowIdentity_902
    rw [← hT2Impl]
    have h4 := mul_le_mul_of_nonneg_right hPowEqBy_689 (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ))
    linarith [hsG]
  have valuationAlgebraMap_5 := ResidueFamilyEstimates.famGtRangeIoi (p := ofApply h η (matrixInProof_148 e h η lam A f)) hT hE.hCardLePow (mulIdentity := Θ) hOneStrictBound_2 hPowBound_3
    hgp (e.famBox_7 hH.inj wi t R'' hH.completionIdentityGt (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) hAb hy hValueNonneg_51 hPowBound_116 hLogBound hQ
    (fun α => ⟨hPosOfNeZeroIdentity α, mvPowerSeriesPderiv_2 α⟩) hLogLePow_11 MatrixCenDecData hζ'
  refine fun X hX => (valuationAlgebraMap_5 X hX).trans ?_
  have hδ : Θ * Real.sqrt η + 3 * o₁ sc + ResidueFamilyEstimates.artinLSeries_4 sc ≤ 5 * Θ * s ^ 2 := by
    have : Θ * Real.sqrt η ≤ Θ * s ^ 2 := mul_le_mul_of_nonneg_left hSupportMembership_2 (by linarith)
    have : o₁ sc ≤ Θ * s ^ 2 := le_trans heightOneSpectrum_6 (le_mul_of_one_le_left (sq_nonneg s) hOneStrictBound_2)
    linarith
  have hc : (Θ ^ c₂) ^ 2 * Θ ^ 10 ≤ Θ ^ (2 * (c₁ + 8 * c₂ + 1000)) := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  exact PowRpowInvNatCastMulSelfSqrtTheory.sqrtBound_3 hTBound_3 hP1 hs0 hSBound_4 hM0Impl hONonneg_2.le hValueNonneg_51 hSqrtEqBy_15 hsG hδ hLogLePow_14 hc

end ArtinLSeries.BoxShearEstimates
