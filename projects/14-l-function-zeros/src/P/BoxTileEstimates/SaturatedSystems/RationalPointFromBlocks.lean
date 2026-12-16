module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
public import P.ResidueBoxProfiles.RampProfileBounds.RationalPointFam
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.RationalPointApproximation.FamilyOperations.RationalPointFam

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.FullImpl.SqrtEqRpowInvMulEqDivTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem coeffCondition_82 {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R R' o : ℝ} (h : CoeffCondition_3 y R o) (hR : R ≤ R') :
    CoeffCondition_3 y R' o := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, StepCondition.mono hu hR, hd⟩

theorem finCasesLe_3 (i : Fin 3) : ∀ u : ℤ, artinLSeriesFilter_2 i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [artinLSeriesFilter_2] at hu <;> subst hu <;> norm_num

theorem artinLSeriesFullLe (v : SpecAlgebraicClosureCarrier) : (padicIntDistinct v : ℝ) ≤ 4 := by
  cases v <;> norm_num [padicIntDistinct]

theorem finCasesMap : GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

theorem finCasesLe_2 {a : ℝ} (ha : 2 ≤ a) :
    (∀ v, (|(![0, 1, 2] : Fin 3 → ℤ) v| : ℝ) ≤ a) ∧ (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ a ∧
      (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ a := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · fin_cases v <;> simp <;> linarith
  · simp; linarith
  · simp; linarith

theorem coefficientNormRpowPosOfPosLe {sc : UltrafilterTendstoAtTopRepData} (hT : (3600 : ℝ) ≤ sc.T) : 60 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hs0 : 0 < sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos hT0Impl _
  have e : ResidueFamilyEstimates.oneInProof sc 5 = (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    exact Real.rpow_neg hT0Impl.le _
  have hsr : sc.T ^ ((1 / 3 : ℝ) ^ 5) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have relIndexInProof_2 : 60 ≤ Real.sqrt sc.T := by
    have h : Real.sqrt 3600 = 60 := by
      rw [show (3600 : ℝ) = 60 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h]
    exact Real.sqrt_le_sqrt hT
  have hTT : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hT0Impl.le
  rw [e, div_le_iff₀ hT0Impl, inv_mul_eq_div, le_div_iff₀ hs0]
  nlinarith [mul_le_mul_of_nonneg_right relIndexInProof_2 (Real.sqrt_nonneg sc.T)]

theorem addLeMul_22 {sc : UltrafilterTendstoAtTopRepData} (hT : (3600 : ℝ) ≤ sc.T) :
    3 * (3 * ResidueFamilyEstimates.oneInProof sc 5 + 20 / sc.T) ≤ 10 * ResidueFamilyEstimates.oneInProof sc 5 := by
  have h := coefficientNormRpowPosOfPosLe hT
  have e : 3 * (20 / sc.T) = 60 / sc.T := by ring
  linarith

theorem powLePowRightLe_4 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) : (3600 : ℝ) ≤ sc.T :=
  calc (3600 : ℝ) ≤ 10 ^ 4 := by norm_num
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := hscImpl.1

theorem powBoundInProof_1570 {sc : UltrafilterTendstoAtTopRepData} (hT : (1 : ℝ) ≤ sc.T) (hIndepGt : sc.T ≤ sc.G) (n : ℕ) : sc.G ^ n ≤ sc.G ^ (n + 1) :=
  pow_le_pow_right₀ (hT.trans hIndepGt) (Nat.le_succ n)

theorem logBound_665 (m q : ℕ) :
    Real.log (∏ _α : Unit × Fin (m + 1), (q : ℝ)) ≤ (m + 1) * Real.log q := by
  simp [Finset.prod_const, Real.log_pow]

theorem famSmul_12 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {q q' : Φ × Fin (m + 1) → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) {k : ℝ} (hρ : (ρ₀ : ℝ) ≤ k)
    (Y : FamImpl w (∀ α, ZMod (q α))) {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    distLeAdd (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 q' v ρ₀ Y)) S (8 * (m + k)) 0 := by
  refine hXValueNonneg (smulInProof (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_53 (q' := q') v ρ₀ Y hS)) ?_ (by simp)
  have h4 := artinLSeriesFullLe v
  have h0 : (0 : ℝ) ≤ padicIntDistinct v := NNReal.coe_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have kInProof : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg _
  calc (padicIntDistinct v : ℝ) * (2 * ((m : ℝ) + ρ₀)) ≤ 4 * (2 * ((m : ℝ) + k)) :=
        mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    _ = 8 * (m + k) := by ring

theorem famSmul_11 {Γ : Type} [Fintype Γ] {sc : UltrafilterTendstoAtTopRepData} (hT : (1 : ℝ) ≤ sc.T) {ϖ : ℝ≥0} (hLe_57 : sc.T ≤ ϖ) (R : ℕ)
    {z : Fin 3 → FamImpl w Γ} {S Λ : ℝ} (h : ∀ v, distLeAdd (z v) S Λ 0) :
    distLeAdd (FamImpl.smul 3 (aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R z)) S (3 * Λ) (6 / sc.T) := by
  have hϖ : (0 : ℝ) < ϖ := by linarith
  have valuationAlgebraMap_7 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  refine hXValueNonneg (smulInProof 3 (hXSub injectiveInProof_2 finCasesMap (by norm_num) valuationAlgebraMap_7 R h)) (by norm_num) ?_
  have : (2 : ℝ) / ϖ ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) hLe_57
  have e : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have e6 : 6 / sc.T = 3 * (2 / sc.T) := by ring
  rw [e, e6]
  linarith

end ArtinLSeries.FullImpl.SqrtEqRpowInvMulEqDivTheory

namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem coeffConditionBound {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {m k : ℕ} (hmkImpl : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (hst : MeasurableCondition sc.n a) (ha : ∀ j μ, a j μ ≤ 1) {q q' : ℕ} [NeZero q] [NeZero q']
    (J : w.AtTopMeasureCondition sc q a) (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (differentiableOnEqExp : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (hLe_57 : sc.T ≤ ϖ) (realInProof_86 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (isOfFinAddOrderInProof_5 : (R : ℝ) ≤ sc.G ^ 4) :
    FamilyOperations.RationalPointInProof (famZMod_6 m k J q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * ResidueFamilyEstimates.oneInProof sc 5) ∧
    FamilyOperations.distLeAdd (famZMod_6 m k J q' ϖ R) ((m + 1) * Real.log q) (24 * (m + k)) (6 / sc.T) ∧
    ∀ v : SpecAlgebraicClosureCarrier, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') v (artinLSeriesFull k v)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k v) fun _ => J))) (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 5) := by
  have hT : (3600 : ℝ) ≤ sc.T := SqrtEqRpowInvMulEqDivTheory.powLePowRightLe_4 hscImpl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hLogEqLogNatCastNonneg_5 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have logInProof_150 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have emptyInProof_10 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hValueNeZero_16]
    linarith
  have hlab : ∀ v : SpecAlgebraicClosureCarrier, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      FamilyOperations.RationalPointInProof (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') v (artinLSeriesFull k v)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k v) fun _ => J))) (sc.G ^ 4) (sc.G ^ 20)
        (1 / sc.T) ∧
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') v (artinLSeriesFull k v)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k v) fun _ => J))) (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 5) := by
    intro v hvImpl
    have hρ : (artinLSeriesFull k v : ℝ) ≤ k := by cases v <;> simp [artinLSeriesFull]
    have hc : (padicIntDistinct v : ℝ) + m + artinLSeriesFull k v ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [SqrtEqRpowInvMulEqDivTheory.artinLSeriesFullLe v]
    exact ⟨ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.rationalPointFam hscImpl v hvImpl (padicIntDistinct v) (artinLSeriesFull k v) hc (fun _ => J) (fun _ _ => hQ)
        (fun _ => hq') (fun _ => logInProof_150) hcard,
      SqrtEqRpowInvMulEqDivTheory.coeffCondition_82 (ShiftedCoefficientFamilies.coeffConditionFam hscImpl v hvImpl (artinLSeriesFull k v) (padicIntDistinct v) hc (fun _ => J) (fun _ => hq')
        (fun _ => differentiableOnEqExp) hcard) emptyInProof_10⟩
  refine ⟨?_, ?_, fun v hvImpl => (hlab v hvImpl).2⟩
  · unfold famZMod_6 famInProof_3
    refine rationalPoint (DivLtDivOfPosRightBotUniqueTheory.rationalPointFam_2 (o := ResidueFamilyEstimates.oneInProof sc 5) hscImpl injectiveInProof_2 le_rfl (by push_cast; linarith)
      SqrtEqRpowInvMulEqDivTheory.finCasesMap (SqrtEqRpowInvMulEqDivTheory.finCasesLe_2 (by linarith)) ϖ hLe_57 realInProof_86 R isOfFinAddOrderInProof_5 _
      (fun i => (hlab _ (SqrtEqRpowInvMulEqDivTheory.finCasesLe_3 i)).2) (fun i => (hlab _ (SqrtEqRpowInvMulEqDivTheory.finCasesLe_3 i)).1))
      (SqrtEqRpowInvMulEqDivTheory.powBoundInProof_1570 coefficientNormInProof sc.maxBound 4) (SqrtEqRpowInvMulEqDivTheory.powBoundInProof_1570 coefficientNormInProof sc.maxBound 30) (SqrtEqRpowInvMulEqDivTheory.addLeMul_22 hT)
  · unfold famZMod_6 famInProof_3
    refine hXValueNonneg (SqrtEqRpowInvMulEqDivTheory.famSmul_11 coefficientNormInProof hLe_57 R fun i => SqrtEqRpowInvMulEqDivTheory.famSmul_12 (artinLSeriesFilter_2 i) (artinLSeriesFull k (artinLSeriesFilter_2 i))
      (k := k) (by cases artinLSeriesFilter_2 i <;> simp [artinLSeriesFull]) _ (SqrtEqRpowInvMulEqDivTheory.logBound_665 m q)) (by linarith) le_rfl

theorem rationalPointFromBlocks {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} (hfnImpl : ∀ i, f i ≤ sc.n) {r k m : ℕ}
    (hr : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) {Q q' : ℕ} [NeZero Q] [NeZero q']
    (J₁ : ∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_4 g f r k α)) (fromBlocksInProof : ∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_6 g f r m α))
    (hQ : 3 ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (differentiableOnEqExp : Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (hLe_57 : sc.T ≤ ϖ) (realInProof_86 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (isOfFinAddOrderInProof_5 : (R : ℝ) ≤ sc.G ^ 4) :
    FamilyOperations.RationalPointInProof (famZMod_15 r k m J₁ fromBlocksInProof q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * ResidueFamilyEstimates.oneInProof sc 5) ∧
    FamilyOperations.distLeAdd (famZMod_15 r k m J₁ fromBlocksInProof q' ϖ R) ((r + 1) * Real.log Q) (24 * r) (6 / sc.T) := by
  have hT : (3600 : ℝ) ≤ sc.T := SqrtEqRpowInvMulEqDivTheory.powLePowRightLe_4 hscImpl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by linarith
  have hLogEqLogNatCastNonneg_5 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have hLogLePow_12 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have emptyInProof_10 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hValueNeZero_16]
    linarith
  have hc : ∀ v : SpecAlgebraicClosureCarrier, (padicIntDistinct v : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun v => by
    have := SqrtEqRpowInvMulEqDivTheory.artinLSeriesFullLe v
    push_cast
    linarith
  have hRationalPointGt_2 : FamilyOperations.RationalPointInProof (FamImpl.smul (padicIntDistinct none) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') none 0
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 fromBlocksInProof))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct none) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') none 0
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 fromBlocksInProof))) (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 5) := by
    have hvImpl : ∀ u : ℤ, (none : SpecAlgebraicClosureCarrier) = some u → |u| ≤ 2 := fun u h => by cases h
    exact ⟨ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.rationalPointFam hscImpl none hvImpl (padicIntDistinct none) 0 (hc none) fromBlocksInProof (fun _ _ => hQ)
        (fun _ => hq') (fun _ => hLogLePow_12) hcard,
      SqrtEqRpowInvMulEqDivTheory.coeffCondition_82 (ShiftedCoefficientFamilies.coeffConditionFam hscImpl none hvImpl 0 (padicIntDistinct none) (hc none) fromBlocksInProof (fun _ => hq')
        (fun _ => differentiableOnEqExp) hcard) emptyInProof_10⟩
  have hRationalPointGt : ∀ u : ℤ, |u| ≤ 2 → FamilyOperations.RationalPointInProof (FamImpl.smul (padicIntDistinct (some u)) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q')
        (some u) 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 J₁))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct (some u)) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') (some u) 0
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 J₁))) (R / ϖ) (ResidueFamilyEstimates.oneInProof sc 5) := by
    intro u hu
    have hvImpl : ∀ u' : ℤ, (some u : SpecAlgebraicClosureCarrier) = some u' → |u'| ≤ 2 := fun u' h => by
      cases h
      exact hu
    exact ⟨ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2.rationalPointFam hscImpl (some u) hvImpl (padicIntDistinct (some u)) 0 (hc (some u)) J₁ (fun _ _ => hQ)
        (fun _ => hq') (fun _ => hLogLePow_12) hcard,
      SqrtEqRpowInvMulEqDivTheory.coeffCondition_82 (ShiftedCoefficientFamilies.coeffConditionFam hscImpl (some u) hvImpl 0 (padicIntDistinct (some u)) (hc (some u)) J₁
        (fun _ => hq') (fun _ => differentiableOnEqExp) hcard) emptyInProof_10⟩
  have h2 : |(-2 : ℤ)| ≤ 2 := by norm_num
  have h1 : |(-1 : ℤ)| ≤ 2 := by norm_num
  have hFamGt_4 : distLeAdd (FamImpl.smul (padicIntDistinct none) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') none 0
      (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 fromBlocksInProof))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 :=
    SqrtEqRpowInvMulEqDivTheory.famSmul_12 none 0 (by simp) _ (SqrtEqRpowInvMulEqDivTheory.logBound_665 r Q)
  have hFamGt_2 : ∀ u : ℤ, distLeAdd (FamImpl.smul (padicIntDistinct (some u)) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') (some u) 0
      (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 J₁))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 := fun u =>
    SqrtEqRpowInvMulEqDivTheory.famSmul_12 (some u) 0 (by simp) _ (SqrtEqRpowInvMulEqDivTheory.logBound_665 r Q)
  refine ⟨?_, ?_⟩
  · unfold famZMod_15 famInProof_3
    refine rationalPoint (DivLtDivOfPosRightBotUniqueTheory.rationalPointFam_2 (o := ResidueFamilyEstimates.oneInProof sc 5) hscImpl injectiveInProof_2 le_rfl (by push_cast; linarith)
      SqrtEqRpowInvMulEqDivTheory.finCasesMap (SqrtEqRpowInvMulEqDivTheory.finCasesLe_2 (by linarith)) ϖ hLe_57 realInProof_86 R isOfFinAddOrderInProof_5 _ ?_ ?_)
      (SqrtEqRpowInvMulEqDivTheory.powBoundInProof_1570 coefficientNormInProof sc.maxBound 4) (SqrtEqRpowInvMulEqDivTheory.powBoundInProof_1570 coefficientNormInProof sc.maxBound 30) (SqrtEqRpowInvMulEqDivTheory.addLeMul_22 hT)
    · intro i
      fin_cases i
      exacts [hRationalPointGt_2.2, (hRationalPointGt _ h2).2, (hRationalPointGt _ h1).2]
    · intro i
      fin_cases i
      exacts [hRationalPointGt_2.1, (hRationalPointGt _ h2).1, (hRationalPointGt _ h1).1]
  · unfold famZMod_15 famInProof_3
    refine hXValueNonneg (SqrtEqRpowInvMulEqDivTheory.famSmul_11 (Λ := 8 * ((r : ℝ) + 0)) coefficientNormInProof hLe_57 R ?_) (by linarith) le_rfl
    intro i
    fin_cases i
    exacts [hFamGt_4, hFamGt_2 _, hFamGt_2 _]

end ArtinLSeries.FullImpl
