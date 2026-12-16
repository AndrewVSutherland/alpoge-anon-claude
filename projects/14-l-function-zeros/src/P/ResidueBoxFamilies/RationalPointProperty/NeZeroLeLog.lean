module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.UniformVariables.FoundationsLemmas
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroLog3
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.ResidueBoxFamilies.UniformVariables.PowLeLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.RpowAddOneIooSubsetIccSelfTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem neZeroLeLog_20 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    TendstoNhdsCondition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    0 ≤ lo → lo + (c + 30) * Real.log sc.T ≤ U → ∀ (y : FamImpl w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)) ∧ Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : NeZeroFamZModCellData w sc q' (fun m μ => min (p α m μ) θ), NeZeroSubmoduleZModData ζ) →
    AlgebraMapCondition_2 sc p y lo U δ →
    AlgebraMapCondition_2 sc (fun α m μ => p α m μ - θ) (univCard θ y) lo (U - 10 * Real.log sc.T) (δ + 2 * oneInProof sc 4 + 2 * oneInProof sc 1) := by
  obtain ⟨c₀, hc₀⟩ := existsNeZeroLog_7
  refine ⟨c₀, ?_⟩
  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hLoNonneg_2 hlo y hex hcell h
  intro Q _ hQ hQl J'
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hQ1Impl : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
  have hq1Impl : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (q α)); exact_mod_cast this
  have hmodImpl := fun α => logPos_35 (c₀ := c₀) hT.1 hLoNonneg_2 hlo
    (Nat.pos_of_ne_zero (NeZero.ne (Q α))) (hQl α).2
  choose q' Q₀ hCastPosIdentity_2 hdvd hLeCeilIdentity_2 hMulEqCeilLtAddOne_2 hSubalgebraIdentity_10 hMapSubLeIdentity hcellInProof_3 using hmodImpl
  have hHcell_4 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [hQ1Impl α]) (one_le_pow₀ coefficientNormInProof)) (hMapSubLeIdentity α)
  have hSymbol_4 : ∀ α, (1 : ℝ) ≤ Q₀ α := fun α => (hQ1Impl α).trans (hHcell_4 α)
  haveI : ∀ α, NeZero (q' α) := fun α => ⟨Nat.pos_iff_ne_zero.1 (hCastPosIdentity_2 α)⟩
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨by have := hSymbol_4 α; intro h0; rw [h0] at this; norm_num at this⟩
  set AlgebraicNumbersImpl : σ → ℕ := fun α => ⌈(Q₀ α : ℝ) * sc.T ^ 10⌉₊ with algebraicNumbers_28
  have hQb := fun α => powLeLog_9 (hSymbol_4 α) coefficientNormInProof 10
  have hAlgebraicNumbersIdentity_11 : ∀ α, (1 : ℝ) ≤ AlgebraicNumbersImpl α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (hSymbol_4 α) (one_le_pow₀ coefficientNormInProof)) (hQb α).1
  haveI : ∀ α, NeZero (AlgebraicNumbersImpl α) := fun α => ⟨by have := hAlgebraicNumbersIdentity_11 α; intro h0; rw [h0] at this; norm_num at this⟩
  set valuationSubringInProof_4 : σ → ℕ := fun α => ⌈(AlgebraicNumbersImpl α : ℝ) * sc.T ^ 10⌉₊ with valuationSubringAlgebraicNumbers_2
  have hQ2Impl := fun α => powLeLog_9 (hAlgebraicNumbersIdentity_11 α) coefficientNormInProof 10
  have hPowEqBy_81 : ∀ α, (1 : ℝ) ≤ valuationSubringInProof_4 α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (hAlgebraicNumbersIdentity_11 α) (one_le_pow₀ coefficientNormInProof)) (hQ2Impl α).1
  haveI : ∀ α, NeZero (valuationSubringInProof_4 α) := fun α => ⟨by have := hPowEqBy_81 α; intro h0; rw [h0] at this; norm_num at this⟩
  have hLogLePow_12 : ∀ α, lo ≤ Real.log (Q α) := fun α => (hQl α).1
  have hLogEqLogNonneg_8 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (hLogLePow_12 α).trans (Real.log_le_log (by linarith [hQ1Impl α]) (hHcell_4 α))
  have hHdisj : ∀ α, (Q₀ α : ℝ) ≤ AlgebraicNumbersImpl α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [hSymbol_4 α]) (one_le_pow₀ coefficientNormInProof)) (hQb α).1
  have hAlgebraicNumbersIdentity_12 : ∀ α, (AlgebraicNumbersImpl α : ℝ) ≤ valuationSubringInProof_4 α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [hAlgebraicNumbersIdentity_11 α]) (one_le_pow₀ coefficientNormInProof)) (hQ2Impl α).1
  have hLogIdentity_351 : ∀ α, lo ≤ Real.log (AlgebraicNumbersImpl α) := fun α =>
    (hLogEqLogNonneg_8 α).trans (Real.log_le_log (by linarith [hSymbol_4 α]) (hHdisj α))
  have hLogIdentity_140 : ∀ α, lo ≤ Real.log (valuationSubringInProof_4 α) := fun α =>
    (hLogIdentity_351 α).trans (Real.log_le_log (by linarith [hAlgebraicNumbersIdentity_11 α]) (hAlgebraicNumbersIdentity_12 α))
  have hL1Impl : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hT0Impl]
    refine le_trans (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) (le_trans ?_ hT.1)
    exact le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hLogEqBy_15 : lo + 1 ≤ U + 30 * Real.log sc.T := by
    have := mul_nonneg (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀) hL
    nlinarith
  have hLogIdentity_246 : ∀ α, Real.log (AlgebraicNumbersImpl α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (hQb α).2; have := hcellInProof_3 α; push_cast at *; linarith
  have hLogIdentity_365 : ∀ α, Real.log (valuationSubringInProof_4 α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (hQ2Impl α).2; have := (hQb α).2; have := hcellInProof_3 α; push_cast at *; linarith
  have hqQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := hQ
  have hPowIdentity_753 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hqQ α).trans (hHcell_4 α)
  have hAlgebraicNumbersIdentity_15 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ AlgebraicNumbersImpl α := fun α => (hPowIdentity_753 α).trans (hHdisj α)
  have hRootMultiplicity_2 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ valuationSubringInProof_4 α := fun α => (hAlgebraicNumbersIdentity_15 α).trans (hAlgebraicNumbersIdentity_12 α)
  have e0 := hex Q₀ hPowIdentity_753 (fun α => ⟨hLogEqLogNonneg_8 α, by linarith [hcellInProof_3 α]⟩)
  have evalIdentity := hex AlgebraicNumbersImpl hAlgebraicNumbersIdentity_15 (fun α => ⟨hLogIdentity_351 α, hLogIdentity_246 α⟩)
  have e2 := hex valuationSubringInProof_4 hRootMultiplicity_2 (fun α => ⟨hLogIdentity_140 α, hLogIdentity_365 α⟩)
  have J₀ : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (p α) := fun α => Classical.choice (e0 α).1
  have J₀' : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (fun m μ => p α m μ - θ) := fun α => Classical.choice (e0 α).2.2.1
  have hLogIdentity_216 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hcellInProof_3 α]
  have hCutEqMin : ∀ α, CondSuccCondition (univCard θ (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (J₀' α).toNeZeroSubmoduleZModDigitsData.toFamImpl (oneInProof sc 4) := fun α => by
    obtain ⟨lamInProof_89, -, tmInProof⟩ := existsOneDivInvAnti hT (hLogIdentity_216 α) (Classical.choice (e0 α).2.2.2)
    exact hc₀ hT hθ (hdvd α) (hSubalgebraIdentity_10 α) (by push_cast; exact (hQb α).1) (by linarith [hLogIdentity_246 α])
      (evalIdentity α).1 (evalIdentity α).2.1 (evalIdentity α).2.2.1 (hcell (q' α) (hLeCeilIdentity_2 α) (by linarith [hMulEqCeilLtAddOne_2 α, hLogEqBy_15]) α)
      (Q₂ := valuationSubringInProof_4 α) (by push_cast; exact (hQ2Impl α).1) (by linarith [hLogIdentity_365 α]) (e2 α).1 (e2 α).2.1
      (evalIdentity α).2.2.2 ⟨lamInProof_89, tmInProof⟩ (e0 α).2.1 (J₀ α) (J₀' α)
  have e3Impl : 0 ≤ oneInProof sc 4 := Real.rpow_nonneg (le_of_lt hT0Impl) _
  have h₀ := actInProof_3 (actUnivCard (h Q₀ hPowIdentity_753 (fun α => ⟨hLogEqLogNonneg_8 α, by linarith [hcellInProof_3 α]⟩) J₀) θ)
    (univCardGtCard e3Impl J₀ J₀' hCutEqMin)
  have h₀' : Le zMod_2 (FamImpl.productSubmodules fun α => (J₀' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (univCard θ y)
      ((δ + 2 * oneInProof sc 4) * √(Fintype.card σ)) := actInProof h₀ (le_of_eq (by ring))
  have hq4 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (by linarith [hq1Impl α])) (hqQ α)
  refine actInProof (actInProof_5 hT hσ (univCard θ y) hLogIdentity_216 J₀' h₀' hq4 hMapSubLeIdentity J') (le_of_eq ?_)
  ring

theorem famGt_4 (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (c : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)))
    (h : AlgebraMapCondition_2 sc p y lo U δ) :
    AlgebraMapCondition_2 sc (fun α => c • p α) (FamImpl.smul c y) lo U (c * δ + (1 + c) * oneInProof sc 1) := by
  intro Q _ hQ hQl J'
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have differentiableOnEqExp : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have J : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQ (fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩) α)
  have h1 := actSmul (h Q hQ hQl J) c
  have h2 := actInProof_3 h1 (famGtCard_2 c J J')
  refine actInProof h2 ?_
  have hs := mulBoundInProof_167 hT
  have hc : (0 : ℝ) ≤ c := c.2
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.valuePos) (by linarith))]
  have key : 2 * ((1 + (c : ℝ)) * (10 * √(sc.e * sc.T))) ≤ (1 + c) * oneInProof sc 1 := by nlinarith [Real.sqrt_nonneg (sc.e * sc.T)]
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem aevalIffFam_2 {Θ : Type} [Fintype Θ] (ρ : ℝ≥0) (φ : (∀ α, ZMod (q α)) → Θ)
    (y : FamImpl w (∀ α, ZMod (q α))) (h : AlgebraMapCondition_2 sc p y lo U δ) : AlgebraMapCondition_2 sc p (distDistBound ρ φ y) lo U δ := by
  intro Q _ hQ hQl J
  have h1 := actInProof_6 (h Q hQ hQl J) (distDistBound ρ φ (aevalIff : FamImpl w (∀ α, ZMod (q α))))
  refine ⟨h1.1, fun A X modInProof => ?_⟩
  have h2 := h1.2 A X modInProof
  simpa [FamilyOperations.add, FamImpl.famInProof_4, distDistBound, FamilyOperations.aevalIff, RadialMetricAction.xIdentity] using h2

theorem coefficientNormLeTrans_4 (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} {δ' : ℝ}
    (y y' : FamImpl w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (p' α)))
    (h : AlgebraMapCondition_2 sc p y lo U δ) (h' : AlgebraMapCondition_2 sc p' y' lo U δ') :
    AlgebraMapCondition_2 sc (p + p') (add y y') lo U (δ + δ' + oneInProof sc 1) := by
  intro Q _ hQ hQl labOfApply
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have differentiableOnEqExp : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hMaxIdentity_14 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have J : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ hMaxIdentity_14 α).1
  have J' : ∀ α, w.AtTopMeasureCondition sc (Q α) (p' α) := fun α => Classical.choice (hex Q hQ hMaxIdentity_14 α).2
  have h1 := eNNRealBound (h Q hQ hQl J) (h' Q hQ hQl J')
  have h2 := actInProof_3 h1 (famGtCard_5 J J' labOfApply)
  refine actInProof h2 ?_
  have hs := mulBoundInProof_167 hT
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.valuePos) (by linarith))]
  have key : 2 * (30 * √(sc.e * sc.T)) ≤ oneInProof sc 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem neZeroLeLog_4 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    TendstoNhdsCondition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    lo + (c + 30) * Real.log sc.T ≤ U → ((c : ℝ) + 30) * Real.log sc.T ≤ U → ∀ (y : FamImpl w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)) ∧ Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : NeZeroFamZModCellData w sc q' (fun m μ => min (p α m μ) θ), NeZeroSubmoduleZModData ζ) →
    AlgebraMapCondition_2 sc p y lo U δ →
    AlgebraMapCondition_2 sc (fun α m μ => p α m μ - θ) (univCard θ y) lo (U - 10 * Real.log sc.T) (δ + 3 * oneInProof sc 4) := by
  obtain ⟨c, hc⟩ := neZeroLeLog_20
  refine ⟨c, ?_⟩

  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hlo hcU y hex hcell h
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have hScIdentity_5 : lo ≤ max lo 0 := le_max_left _ _
  have h0 : 0 ≤ max lo 0 := le_max_right _ _
  have hMaxEqBy_37 : max lo 0 + (c + 30) * Real.log sc.T ≤ U := by
    rcases max_cases lo 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hex' : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)) ∧ Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) :=
    fun Q _ hQ hQl => hex Q hQ fun α => ⟨hScIdentity_5.trans (hQl α).1, (hQl α).2⟩
  have hLogBound_84 : ∀ (q' : ℕ) [NeZero q'], max lo 0 ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : NeZeroFamZModCellData w sc q' (fun m μ => min (p α m μ) θ), NeZeroSubmoduleZModData ζ :=
    fun q' _ h1 h2 => hcell q' (hScIdentity_5.trans h1) h2
  have h' : AlgebraMapCondition_2 sc p y (max lo 0) U δ :=
    fun Q _ hQ hQl J => h Q hQ (fun α => ⟨hScIdentity_5.trans (hQl α).1, (hQl α).2⟩) J
  intro Q _ hQ hQl J'
  have hMaxIdentity_14 : ∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => by
    have hQ1Impl : (1 : ℝ) ≤ Q α := by
      have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
    exact ⟨max_le (hQl α).1 (Real.log_nonneg hQ1Impl), (hQl α).2⟩
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have expInProof_148 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hx : (2 : ℝ) ≤ sc.T ^ (26 / 81 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h4 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 < 2 ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt hT0Impl) _) (by norm_num)
    have h5 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 = sc.T ^ (104 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hT0Impl)]; norm_num
    have h6Impl : sc.T ≤ sc.T ^ (104 / 81 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 : ℝ) ≤ 104 / 81 by norm_num)
      simpa using this
    rw [h5] at h4
    linarith
  have depCondition_6 : 2 * oneInProof sc 1 ≤ oneInProof sc 4 := by
    have hsplit : oneInProof sc 4 = oneInProof sc 1 * sc.T ^ (26 / 81 : ℝ) := by
      unfold oneInProof
      rw [← Real.rpow_add hT0Impl]; norm_num
    have he : 0 ≤ oneInProof sc 1 := Real.rpow_nonneg (le_of_lt hT0Impl) _
    rw [hsplit]; nlinarith
  refine actInProof (hc hT hσ hU hθ h0 hMaxEqBy_37 y hex' hLogBound_84 h' Q hQ hMaxIdentity_14 J') ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end ArtinLSeries.ResidueFamilyEstimates
