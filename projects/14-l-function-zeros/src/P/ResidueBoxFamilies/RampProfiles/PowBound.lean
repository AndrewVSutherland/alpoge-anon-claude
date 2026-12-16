module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxProfiles.RampProfileBounds.MatrixGt
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.RampProfiles.FamGtMatrix
public import P.GaloisReductionEstimates.EquivariantFamilies.FamGt
public import P.ResidueBoxFamilies.RampProfiles.PowLeMatrix

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeHqTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter

open Classical

open ArtinLSeries.ProjectiveLineCones (SpecAlgebraicClosureCarrier)

theorem yInProof_5 {Γ : Type} [Fintype Γ] {w : PairMemDomUpperData} {y y' y'' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e)
    (h' : CondSuccCondition y' y'' e') : CondSuccCondition y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem artinLSeries_77 {Γ : Type} [Fintype Γ] {w : PairMemDomUpperData} {y y' : FamImpl w Γ} {e e' : ℝ} (h : CondSuccCondition y y' e)
    (he : e ≤ e') : CondSuccCondition y y' e' := fun X hX => (h X hX).trans he

theorem gcdCondition_9 : GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩

theorem injectiveFam {Γ : Type} [Fintype Γ] {w : PairMemDomUpperData} {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ)
    {z z' : SpecAlgebraicClosureCarrier → FamImpl w Γ} (h : ∀ v, CondSuccCondition (z v) (z' v) 0) :
    CondSuccCondition (famInProof_3 ϖ R z) (famInProof_3 ϖ R z') (6 * (ϖ : ℝ)⁻¹) := by
  have h1 := CondSuccCondition.aevalEqAlgebraMap injectiveInProof_2 gcdCondition_9 (by norm_num) hϖ R
    (z := fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (z (artinLSeriesFilter_2 i)))
    (z' := fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (z' (artinLSeriesFilter_2 i))) (e := 0)
    (fun i => by
      have := CondSuccCondition.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (h (artinLSeriesFilter_2 i))
      rw [mul_zero] at this
      exact this)
  intro X hX
  have h2 := CondSuccCondition.smul 3 h1 X hX
  unfold famInProof_3
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem famSmul_7 {Γ : Type} [Fintype Γ] {w : PairMemDomUpperData} {c : ℝ≥0} (hc : c ≠ 0) {Z P : FamImpl w Γ}
    (h : CondSuccCondition (FamImpl.smul c⁻¹ Z) P 0) : CondSuccCondition Z (FamImpl.smul c P) 0 := by
  intro X hX
  have e0 : c⁻¹ • Z.Y X = P.Y X := dist_le_zero.1 (h X hX)
  show dist (Z.Y X) (c • P.Y X) ≤ 0
  rw [← e0, smul_smul, mul_inv_cancel₀ hc, one_smul, dist_self]

theorem powLeMul_60 {Y T τ h Q : ℝ} {n c : ℕ} (hHahnSeriesIdentity : 1 ≤ Y) (hTBound_2 : 100 ≤ T) (hh1Impl : 100 * T ≤ h) (hc : 2 ≤ c)
    (hτ : T * h⁻¹ ≤ τ) (hQ : Y ^ (3 * n) * (h * T) ^ c ≤ Q) : 10 * Y ^ n * T ≤ τ * Q := by
  have hT0Impl : 0 < T := by linarith
  have listHeightLog : 0 < h := by linarith
  have inlInProof_57 : 0 ≤ τ := le_trans (by positivity) hτ
  have e1 : Y ^ n ≤ Y ^ (3 * n) := pow_le_pow_right₀ hHahnSeriesIdentity (by omega)
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * T := by nlinarith
  have e2 : (h * T) ^ 2 ≤ (h * T) ^ c := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hc
  have e3Impl : 10 * h ≤ (h * T) ^ 2 := by nlinarith
  have hValueNonneg_58 : 0 < Y ^ n := by positivity
  have key : 10 * h * Y ^ n ≤ Y ^ (3 * n) * (h * T) ^ c := by
    calc 10 * h * Y ^ n ≤ (h * T) ^ c * Y ^ (3 * n) := mul_le_mul (e3Impl.trans e2) e1 hValueNonneg_58.le (by positivity)
      _ = _ := by ring
  calc 10 * Y ^ n * T = (T * h⁻¹) * (10 * h * Y ^ n) := by
        rw [show (T * h⁻¹) * (10 * h * Y ^ n) = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ listHeightLog.ne',
          mul_one]
    _ ≤ τ * (Y ^ (3 * n) * (h * T) ^ c) := mul_le_mul hτ key (by positivity) inlInProof_57
    _ ≤ τ * Q := mul_le_mul_of_nonneg_left hQ inlInProof_57

set_option maxHeartbeats 800000 in
theorem powBoundInProof_374 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → ResidueFamilyEstimates.TendstoNhdsCondition sc → Nonempty σ₀ →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : ∀ a : σ₀, w.AtTopMeasureCondition sc Q₁ ((MatrixInProof.matrixInProof_42 (g a)).of_applyInProof h η))
      (J₀ : ∀ α : σ₀ × Fin (r + 1), w.AtTopMeasureCondition sc Q₀ ((matrixInProof_103 r (g α.1) α.2).of_applyInProof h η)),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      CondSuccCondition (famInProof_3 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (famBox_5 r (FamImpl.productSubmodules fun a => (J a).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
        (FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨k1InProof, hN⟩ := OneAddMulLePowLtCeilTheory.powLeMatrix_28 hH hT
  refine ⟨k1InProof, fun ce hce A => ?_⟩
  obtain ⟨c1, hN⟩ := hN ce hce (A + 1)
  refine ⟨max c1 (⌈729 * (|A| + 3)⌉₊ + 2000), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have hc2Impl : ⌈729 * (|A| + 3)⌉₊ + 2000 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η m r σ₀ _ _ g hSet stepsInProof h1r hrm hmn integralNormalizationInProof hByIdentity hNeInProof Q₁ Q₀ _ _ hQ differentiableOnEqExp inrInProof_38 J J₀ R' hPowEqLeCeil hHRIdentity
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := stepsInProof.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hYInProof_2 : 2000 ≤ c := by omega
  have hPowBound_3 : Θ ^ c ≤ sc.T := stepsInProof.pow_le
  have hLeTransIdentity_52 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneStrictBound_2 (by omega)) hPowBound_3
  have hPowEqLeTrans_32 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hSet.hPowLeH
  have hh1Impl : 100 * sc.T ≤ h := by nlinarith
  have listHeightLog : 0 < h := by linarith
  have hG1Impl : h ≤ sc.G := by
    have hhT : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right listHeightLog.le coefficientNormInProof
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ hhT (by omega)
      _ ≤ sc.G := hSet.hPowBound_5
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with periodPair_41
  have hToNNRealEqCoeToNNReal_9 : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have hValueNeZero_16 : 0 < ϖ := by rw [← NNReal.coe_pos, hToNNRealEqCoeToNNReal_9]; positivity
  have hLe_57 : sc.T ≤ ϖ := by rw [hToNNRealEqCoeToNNReal_9]; nlinarith
  have realInProof_86 : (ϖ : ℝ) ≤ sc.G := by rw [hToNNRealEqCoeToNNReal_9]; nlinarith
  have hENNRealIdentity : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hSpaceMvPolynomial : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [hENNRealIdentity]; nlinarith
  have hCardIdentity_15 : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [hENNRealIdentity]; nlinarith
  have hMBound_10 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := stepsInProof.names
  have hPowBound_104 : (Fintype.card σ₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast hCardIdentity_15) hMBound_10
  have realInProof_61 : (r : ℝ) + 1 ≤ Θ := le_trans (by exact_mod_cast hrM) hMBound_10
  have hTBound_3 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowBound_3
    have e : ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    calc Θ ^ 2 = ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := e.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hMulEqMulLeMulOfNonnegRight_2 : Θ + 3 ≤ Θ ^ 2 := by nlinarith
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hmkImpl : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_zero, add_zero]; linarith
  have hSneImpl : sc.ω.S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun hS => by
    have h1 := sc.ω.expLeAdd
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hSneImpl
  have hPowEqPowLtOne : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.naturalInProof P hP) (sc.existsComputableEffectiveCase P hP).2
  have hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ :=
    powLeMul_60 (by linarith) hTBound_2 hh1Impl (by omega) hSet.hMulBound_3 inrInProof_38
  have hQ' : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 ≤ Q₁ := by
    have : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 = (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
    rw [this]; exact hQ
  have hPowIdentity_958 : (ϖ : ℝ) * sc.G ^ 2 ≤ R' := by rw [hToNNRealEqCoeToNNReal_9]; exact hPowEqLeCeil
  have hB := FullImpl.matrixGt_22 hByIdentity (fun a => (J a).of_applyInProof) (fun a => (J a).le_one) J hmkImpl hnm hQ'
    differentiableOnEqExp hq' hLe_57 realInProof_86 hPowIdentity_958 (le_refl (Fintype.card σ₀ * R'))
  have hρ : ∀ v, FullImpl.artinLSeriesFull 0 v = 0 := by intro v; cases v <;> simp [FullImpl.artinLSeriesFull]
  have hA := injectiveFam hValueNeZero_16 (Fintype.card σ₀ * R')
    (z := fun v => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
      (famBox_5 r (FamImpl.productSubmodules fun a => (J a).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
    (z' := fun v => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => Q₀) v (FullImpl.artinLSeriesFull 0 v)
      (ShiftedCoefficientFamilies.famZMod (Q := fun _ : σ₀ × Fin (r + 1) => Q₁) (FullImpl.artinLSeriesFull 0 v) fun α => J α.1))
    (fun v => by
      dsimp only
      rw [hρ v]
      exact ShiftedCoefficientFamilies.evalIdentity_33 v 0 (ToEmbeddingMeanTheory.famGtMatrix_2 w r J))
  have submoduleZMod_127 : ∀ a, CondSuccCondition (FullImpl.famZMod_6 r 0 (J a) Q₀ ϖ R')
      (FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun β : Unit × Fin (r + 1) => (J₀ (a, β.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (Θ ^ (-(A + 1))) := fun a =>
    hN c hc1 Θ B x w sc h η m r (Fintype.card (σ₀ × Fin (r + 1))) (g a) hSet stepsInProof hrM h1r hrm hmn
      ⟨fun _ k => integralNormalizationInProof.1 a k, fun _ k => integralNormalizationInProof.2 a k⟩ hByIdentity Q₁ Q₀ hQ differentiableOnEqExp inrInProof_38 (J a) (fun l => J₀ (a, l)) R'
      hPowEqLeCeil hHRIdentity
  have hMulDistinct_12 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have hE := famSmul_7 hMulDistinct_12
    (ToEmbeddingMeanTheory.famGt_12 w r h1r (q' := Q₀) fun a l => (J₀ (a, l)).toNeZeroSubmoduleZModDigitsData.toFamImpl)
  set ε : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ 6)) with univErase_21
  have hValueNonneg_40 : ResidueFamilyEstimates.oneInProof sc 6 = ε := rfl
  have hu : (ϖ : ℝ)⁻¹ ≤ ε := by
    have h1 : (ϖ : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hT0Impl hLe_57
    have h2 : sc.T⁻¹ ≤ ε := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith
  have hMulLeOne_6 : ε * 10 ^ 6 ≤ Θ ^ (-A) := by
    have h1 : ε ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hPowBound_3 (by norm_num)
    have h2 : (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) = Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4.le]; ring_nf
    have hCNotMemAdjoin : (729 * (|A| + 3) : ℝ) ≤ c :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈729 * (|A| + 3)⌉₊ ≤ c by omega))
    have h3 : Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) ≤ Θ ^ (-(A + 3)) :=
      Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by have := le_abs_self A; nlinarith)
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 3)) * Θ ^ ((3 : ℕ) : ℝ) := by
      rw [← Real.rpow_add hFrameIdentity_4]; congr 1; push_cast; ring
    rw [Real.rpow_natCast] at hsplit
    have hPowEqLeTrans : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
      calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
        _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hLe_50 3
    have hp : 0 ≤ Θ ^ (-(A + 3)) := (Real.rpow_pos_of_pos hFrameIdentity_4 _).le
    rw [h2] at h1
    nlinarith
  have hxA : Θ ^ (-(A + 1)) * 100 ≤ Θ ^ (-A) := by
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 1)) * Θ ^ ((1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add hFrameIdentity_4]; congr 1; push_cast; ring
    rw [Real.rpow_natCast, pow_one] at hsplit
    have hp : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos hFrameIdentity_4 _).le
    nlinarith
  have hsq : Real.sqrt (∑ _a : σ₀, (Θ ^ (-(A + 1))) ^ 2) = Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Real.rpow_pos_of_pos hFrameIdentity_4 _).le]
  have hD := CondSuccCondition.comapSubmodule (FamilyOperations.uniqueApplySymmApply (ShiftedCoefficientFamilies.boxInProof_5 fun _ : σ₀ × Fin (r + 1) => Q₀))
    (artinLSeries_77 (CondSuccCondition.productSubmodules submoduleZMod_127) (le_of_eq hsq))
  have hSqrtIdentity_32 : Real.sqrt (Fintype.card σ₀) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hCardIdentity_15)
  have hIdealDistinct_2 : 1 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.2 (by exact_mod_cast (le_trans (by omega) hrM))
  have hx0 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos hFrameIdentity_4 _).le
  have hA0Impl : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos hFrameIdentity_4 _).le
  have hε0 : 0 ≤ ε := (Real.rpow_pos_of_pos hT0Impl _).le
  have k1Impl : Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (Θ ^ (-A) / 100) :=
    mul_le_mul hSqrtIdentity_32 (by linarith) hx0 (by positivity)
  have k2Impl : Θ ^ (-A) ≤ Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    le_mul_of_one_le_right hA0Impl hIdealDistinct_2
  have hallImpl := yInProof_5 (yInProof_5 (yInProof_5 hA hB.1) hD) hE
  intro X hX
  refine (hallImpl X hX).trans ?_
  linarith

end ArtinLSeries.RampProfiles.PowLeHqTheory
