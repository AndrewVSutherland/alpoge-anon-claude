module
public import P.SmallPlaneModels.ChartEquations.SizeLePow2
public import P.SmallPlaneModels.AdmissibleFamilies.AdmissibleSizeLe
public import P.SmallPlaneModels.AdmissibleFamilies.DenMinpolyCondition
public import P.SmallPlaneModels.AdmissibleFamilies.CNePolynomial
public import P.SmallPlaneModels.AdmissibleFamilies.HeightOneSpectrumMonicPolynomialData

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm

structure DepTauCardDepData.SizePolyCentreClassesData (σ : DepTauCardDepData) (n : ℕ) : Prop where
  genusImpl : σ.g ≤ n
  valuationConditionIff : Nat.card σ.Γ ≤ n
  sections : Nat.card σ.mvPowerSeries_2 ≤ n
  weight : ∀ t, σ.wt t ≤ n

structure DPosEtaTopIrredData.SizePolyCentreClassesData {σ : DepTauCardDepData} (β : DPosEtaTopIrredData σ) (n : ℕ) : Prop where
  values : β.r ≤ n
  degree : β.d ≤ n
  eta : β.m ≤ n
  normIdentity_2 : β.M ≤ n

structure BasisBranchData.SizePolyCentreClassesData (s : BasisBranchData) (n : ℕ) : Prop where
  model : s.σ.SizePolyCentreClassesData n
  branch : s.β.SizePolyCentreClassesData n

structure PivotLineConeClassesData.SizePolyCentreClassesData {s : BasisBranchData} {φ : Type} (c : PivotLineConeClassesData s φ) (n : ℕ) : Prop where
  toAlgebraSubtype : c.A ≤ n
  index : ∀ f l, c.index f l ≤ n

structure PivotSecondPowerLcInvData.SizePolyCentreClassesData {s : BasisBranchData} {ψ φ : Type} (c : PivotSecondPowerLcInvData s ψ φ) (n : ℕ) : Prop where
  toAlgebraSubtype : c.A ≤ n
  power : c.power ≤ n
  raise : ∀ f k l, c.raise f k l ≤ n
  lower : ∀ f k l, c.lower f k l ≤ n

variable {m n : ℕ}

theorem DepTauCardDepData.SizePolyCentreClassesData.mono {σ : DepTauCardDepData} (h : σ.SizePolyCentreClassesData m) (hm : m ≤ n) : σ.SizePolyCentreClassesData n :=
  ⟨h.genusImpl.trans hm, h.valuationConditionIff.trans hm, h.sections.trans hm, fun t => (h.weight t).trans hm⟩

theorem DPosEtaTopIrredData.SizePolyCentreClassesData.mono {σ : DepTauCardDepData} {β : DPosEtaTopIrredData σ} (h : β.SizePolyCentreClassesData m) (hm : m ≤ n) : β.SizePolyCentreClassesData n :=
  ⟨h.values.trans hm, h.degree.trans hm, h.eta.trans hm, h.normIdentity_2.trans hm⟩

theorem BasisBranchData.SizePolyCentreClassesData.mono {s : BasisBranchData} (h : s.SizePolyCentreClassesData m) (hm : m ≤ n) : s.SizePolyCentreClassesData n :=
  ⟨h.model.mono hm, h.branch.mono hm⟩

theorem PivotLineConeClassesData.SizePolyCentreClassesData.mono {s : BasisBranchData} {φ : Type} {c : PivotLineConeClassesData s φ} (h : c.SizePolyCentreClassesData m) (hm : m ≤ n) :
    c.SizePolyCentreClassesData n :=
  ⟨h.toAlgebraSubtype.trans hm, fun f l => (h.index f l).trans hm⟩

theorem PivotSecondPowerLcInvData.SizePolyCentreClassesData.mono {s : BasisBranchData} {ψ φ : Type} {c : PivotSecondPowerLcInvData s ψ φ} (h : c.SizePolyCentreClassesData m) (hm : m ≤ n) :
    c.SizePolyCentreClassesData n :=
  ⟨h.toAlgebraSubtype.trans hm, h.power.trans hm, fun f k l => (h.raise f k l).trans hm, fun f k l => (h.lower f k l).trans hm⟩

private abbrev BranchCarrier_2 (σ : DepTauCardDepData) : Type :=
  (σ.Γ × ArithmeticCarrier_4 σ.irredInProof) ⊕ (σ.Γ × Σ s : σ.mvPowerSeries_2, ArithmeticCarrier_4 (σ.wt s * σ.irredInProof ^ 2)) ⊕
    (σ.Γ × ArithmeticCarrier_4 (σ.irredInProof + 8)) ⊕ (Fin 2 × Fin 3 × Fin 2 × ArithmeticCarrier_4 (3 * σ.irredInProof + 1)) ⊕
    (σ.Γ × (Fin (σ.irredInProof + 1) × Fin (σ.irredInProof - 1)) × ArithmeticCarrier_4 (4 * σ.irredInProof)) ⊕
    (σ.Γ × ArithmeticCarrier_4 (4 * σ.irredInProof ^ 3))

private def eqnInl {σ : DepTauCardDepData} : σ.EqnNumUnitIrredCases → BranchCarrier_2 σ
  | .eqn c q => .inl (c, q)
  | .num c s q => .inr (.inl (c, ⟨s, q⟩))
  | .unit c q => .inr (.inr (.inl (c, q)))
  | .cover b j b' q => .inr (.inr (.inr (.inl (b, j, b', q))))
  | .irred c a q => .inr (.inr (.inr (.inr (.inl (c, a, q)))))
  | .nonzero c q => .inr (.inr (.inr (.inr (.inr (c, q)))))

private theorem injectiveEqnInl {σ : DepTauCardDepData} : Function.Injective (eqnInl (σ := σ)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [eqnInl]

private def coeffInl {σ : DepTauCardDepData} {β : DPosEtaTopIrredData σ} : β.CoeffValueInverseIrredCases → Fin β.d ⊕ Fin β.r ⊕ Fin β.r × Fin β.r
  | .coeff j => .inl j
  | .value k => .inr (.inl k)
  | .inverse k l => .inr (.inr (k, l))

private theorem injectiveCoeffInl {σ : DepTauCardDepData} {β : DPosEtaTopIrredData σ} :
    Function.Injective (coeffInl (β := β)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [coeffInl]

variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
include hG

section Genus
variable {g d k : ℕ} (hg : g ≤ G^[i] b)
include hg

theorem mulLePow_19 : 8 * g - 8 ≤ G^[i + 3] b :=
  hG.coordLeWithZero (hG.mulLeMax (hG.subalgebraBound (i := i) (by norm_num)) (hG.up hg (by omega)))

theorem powBoundInProof_242 : laInProof g ≤ G^[i + 5] b := by
  have hPowEqZeroLe : (8 * g - 8) ^ 4 ≤ G^[i + 4] b :=
    hG.derivIdealSheafIterate_pow_le (mulLePow_19 hG hg) (hG.subalgebraBound (i := i + 1) (by norm_num))
  show 8 * (8 * g - 8) ^ 4 ≤ G^[i + 5] b
  exact hG.mulLeMax (hG.subalgebraBound (i := i + 2) (by norm_num)) hPowEqZeroLe

theorem powBoundInProof_1409 (hd : d ≤ G^[i] b) : corollariesLogCotangent g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.succLeCastSucc hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.mulLeMax (hG.subalgebraBound (i := i) (by norm_num)) (hG.coordLeWithZero (hG.up hg (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.mulLeMax h₁ h₇

theorem cardLePow_29 (hd : d ≤ G^[i] b) : Nat.card (TendstoFinsetSumCondition g d) ≤ G^[i + 8] b := by
  have hF : Nat.card (Fin (corollariesLogCotangent g d)) ≤ G^[i + 6] b :=
    hG.cardLePow_4 (hG.up (powBoundInProof_1409 hG hg hd) (by omega))
  have hS : Nat.card (Fin (laInProof g + 1)) ≤ G^[i + 6] b := hG.cardLePow_4 (hG.succLeCastSucc (powBoundInProof_242 hG hg))
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 7] b := hG.cardLePow_4 (hG.subalgebraBound (i := i + 5) (by norm_num))
  exact hG.powBoundInProof_262 h₃ (hG.powBoundInProof_262 hF hS)

theorem powBoundInProof_100 (hk : k ≤ G^[i] b) : branchInProof g k ≤ G^[i + 4] b := by
  have h₂ : 2 * k ≤ G^[i + 3] b := hG.mulLeMax (hG.subalgebraBound (i := i) (by norm_num)) (hG.up hk (by omega))
  show (2 * k - 1) * (g - 1) ≤ G^[i + 4] b
  exact hG.mulLeMax (hG.coordLeWithZero h₂) (hG.coordLeWithZero (hG.up hg (by omega)))

private theorem addLePow_213 : 8 * (8 * g - 8) + 2 ≤ G^[i + 5] b :=
  hG.add_memInProof (hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) (mulLePow_19 hG hg))
    (hG.subalgebraBound (i := i + 2) (by norm_num))

theorem finsuppBound (k : ValuationSubringNeZeroUnitGermData g) : k.1 ≤ G^[i + 5] b :=
  (Finset.mem_Icc.1 k.2).2.trans (addLePow_213 hG hg)

theorem cardLePow_52 : Nat.card (ValuationSubringNeZeroUnitGermData g) ≤ G^[i + 6] b := by
  rw [Nat.card_eq_finsetCard, Nat.card_Icc]
  exact (Nat.sub_le _ _).trans (hG.succLeCastSucc (addLePow_213 hG hg))

theorem cardLePow_34 : Nat.card (BranchCarrier g) ≤ G^[i + 10] b :=
  hG.cardLePow_37 (hG.up (cardLePow_52 hG hg) (by omega)) fun k =>
    hG.cardLePow_4 (powBoundInProof_100 hG (i := i + 5) (hG.up hg (by omega)) (finsuppBound hG hg k))

theorem cardLePow_12 : Nat.card (BranchCarrierCarrier g) ≤ G^[i + 11] b :=
  hG.cardLePow_16 (cardLePow_34 hG hg) (hG.cardLePow_38 (i := i + 9))

end Genus

namespace DepTauCardDepData.SizePolyCentreClassesData
variable {σ : DepTauCardDepData} (h : σ.SizePolyCentreClassesData (G^[i] b))
include h

theorem powBoundInProof_39 : σ.irredInProof ≤ G^[i + 3] b := mulLePow_19 hG h.genusImpl

theorem powBoundInProof_933 (t : σ.mvPowerSeries_2) : σ.wt t * σ.irredInProof ^ 2 ≤ G^[i + 5] b :=
  hG.mulLeMax (hG.up (h.weight t) (by omega)) (hG.derivIdealSheafIterate_pow_le (h.powBoundInProof_39 hG) (hG.subalgebraBound (i := i + 1) (by norm_num)))

theorem cardLePow_64 : Nat.card σ.EqnNumUnitIrredCases ≤ G^[i + 16] b := by
  have hp := h.powBoundInProof_39 hG
  have hΓ : Nat.card σ.Γ ≤ G^[i + 10] b := hG.up h.valuationConditionIff (by omega)
  have hT : ∀ {d j : ℕ}, d ≤ G^[j] b → j + 2 ≤ i + 10 → Nat.card (ArithmeticCarrier_4 d) ≤ G^[i + 10] b :=
    fun hd hj => hG.up (hG.cardLePow_21 hd) hj
  have hA : Nat.card (σ.Γ × ArithmeticCarrier_4 σ.irredInProof) ≤ G^[i + 11] b := hG.cardBound_20 hΓ (hT hp (by omega))
  have midInProof_2 : Nat.card σ.mvPowerSeries_2 ≤ G^[i + 9] b := hG.up h.sections (by omega)
  have hB : Nat.card (σ.Γ × Σ s : σ.mvPowerSeries_2, ArithmeticCarrier_4 (σ.wt s * σ.irredInProof ^ 2)) ≤ G^[i + 11] b :=
    hG.cardBound_20 hΓ (hG.cardLePow_37 midInProof_2 fun t => hG.up (hG.cardLePow_21 (h.powBoundInProof_933 hG t)) (by omega))
  have hC : Nat.card (σ.Γ × ArithmeticCarrier_4 (σ.irredInProof + 8)) ≤ G^[i + 11] b :=
    hG.cardBound_20 hΓ (hT (hG.add_memInProof hp (hG.subalgebraBound (i := i + 1) (by norm_num))) (by omega))
  have hD : Nat.card (Fin 2 × Fin 3 × Fin 2 × ArithmeticCarrier_4 (3 * σ.irredInProof + 1)) ≤ G^[i + 11] b := by
    have h3 : 3 * σ.irredInProof + 1 ≤ G^[i + 5] b :=
      hG.succLeCastSucc (hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) hp)
    have hn : ∀ {n : ℕ}, n ≤ 3 → Nat.card (Fin n) ≤ G^[i + 8] b :=
      fun hn => hG.cardLePow_4 (hG.subalgebraBound (i := i + 6) (by omega))
    have coefficientNormMvPolynomial : Nat.card (ArithmeticCarrier_4 (3 * σ.irredInProof + 1)) ≤ G^[i + 8] b := hG.up (hG.cardLePow_21 h3) (by omega)
    have h₁ : Nat.card (Fin 2 × ArithmeticCarrier_4 (3 * σ.irredInProof + 1)) ≤ G^[i + 9] b := hG.cardBound_20 (hn (by norm_num)) coefficientNormMvPolynomial
    have h₂ : Nat.card (Fin 3 × Fin 2 × ArithmeticCarrier_4 (3 * σ.irredInProof + 1)) ≤ G^[i + 10] b :=
      hG.cardBound_20 (hG.up (hn (n := 3) le_rfl) (by omega)) h₁
    exact hG.cardBound_20 (hG.up (hn (n := 2) (by norm_num)) (by omega)) h₂
  have hE : Nat.card (σ.Γ × (Fin (σ.irredInProof + 1) × Fin (σ.irredInProof - 1)) × ArithmeticCarrier_4 (4 * σ.irredInProof)) ≤
      G^[i + 11] b := by
    have h4 : 4 * σ.irredInProof ≤ G^[i + 4] b := hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) hp
    have hp₁ : Nat.card (Fin (σ.irredInProof + 1)) ≤ G^[i + 4] b := hG.cardLePow_4 (hG.succLeCastSucc hp)
    have hp₂ : Nat.card (Fin (σ.irredInProof - 1)) ≤ G^[i + 4] b := hG.cardLePow_4 (hG.up (hG.coordLeWithZero hp) (by omega))
    have prodMulDistribHprod : Nat.card (Fin (σ.irredInProof + 1) × Fin (σ.irredInProof - 1)) ≤ G^[i + 9] b :=
      hG.up (hG.cardBound_20 hp₁ hp₂) (by omega)
    have hcoordEach_2 : Nat.card (ArithmeticCarrier_4 (4 * σ.irredInProof)) ≤ G^[i + 9] b := hG.up (hG.cardLePow_21 h4) (by omega)
    have h₁ : Nat.card ((Fin (σ.irredInProof + 1) × Fin (σ.irredInProof - 1)) × ArithmeticCarrier_4 (4 * σ.irredInProof)) ≤ G^[i + 10] b :=
      hG.cardBound_20 prodMulDistribHprod hcoordEach_2
    exact hG.cardBound_20 hΓ h₁
  have hF : Nat.card (σ.Γ × ArithmeticCarrier_4 (4 * σ.irredInProof ^ 3)) ≤ G^[i + 11] b := by
    have idealInProof_69 : 4 * σ.irredInProof ^ 3 ≤ G^[i + 5] b :=
      hG.mulLeMax (hG.subalgebraBound (i := i + 2) (by norm_num)) (hG.derivIdealSheafIterate_pow_le hp (hG.subalgebraBound (i := i + 1) (by norm_num)))
    exact hG.cardBound_20 hΓ (hT idealInProof_69 (by omega))
  have hsum : Nat.card (BranchCarrier_2 σ) ≤ G^[i + 16] b :=
    hG.cardLePow_16 (hG.up hA (by omega)) (hG.cardLePow_16 (hG.up hB (by omega)) (hG.cardLePow_16 (hG.up hC (by omega))
      (hG.cardLePow_16 (hG.up hD (by omega)) (hG.cardLePow_16 hE hF))))
  exact hG.cardLePow_27 injectiveEqnInl hsum

end DepTauCardDepData.SizePolyCentreClassesData

theorem DPosEtaTopIrredData.SizePolyCentreClassesData.cardLePow_61 {σ : DepTauCardDepData} {β : DPosEtaTopIrredData σ} (h : β.SizePolyCentreClassesData (G^[i] b)) :
    Nat.card β.CoeffValueInverseIrredCases ≤ G^[i + 3] b := by
  have hd : Nat.card (Fin β.d) ≤ G^[i + 2] b := hG.cardLePow_4 (hG.up h.degree (by omega))
  have hr : Nat.card (Fin β.r) ≤ G^[i] b := hG.cardLePow_4 h.values
  have hrrImpl : Nat.card (Fin β.r ⊕ Fin β.r × Fin β.r) ≤ G^[i + 2] b :=
    hG.cardLePow_16 (hG.up hr (by omega)) (hG.cardBound_20 hr hr)
  exact hG.cardLePow_27 injectiveCoeffInl (hG.cardLePow_16 hd hrrImpl)

namespace BasisBranchData.SizePolyCentreClassesData
variable {s : BasisBranchData} (h : s.SizePolyCentreClassesData (G^[i] b))
include h

theorem powBoundInProof_240 : s.branchInProof_2 ≤ G^[i + 5] b :=
  hG.succLeCastSucc (hG.mulLeMax (h.model.powBoundInProof_39 hG) (hG.up h.branch.degree (by omega)))

theorem powBoundInProof_134 (η : s.ArithmeticCarrierCarrier) : s.elimInProof_23 η ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact hG.logBound_2
  | inr v => exact hG.up h.branch.degree (by omega)

theorem powBoundInProof_576 (c : BranchCarrierCarrier s.σ.g) : s.elimInProof_83 c ≤ G^[i + 5] b := by
  cases c with
  | inl k => exact finsuppBound hG h.model.genusImpl k.1
  | inr _ => exact Nat.zero_le _

theorem cardLePow_70 : Nat.card (ArithmeticCarrier_5 (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.cardLePow_4 h.branch.values
  exact hG.up (hG.cardLePow_19 _ (hG.cardBound_20 (hG.cardLePow_54 hr) (hG.cardBound_20 hr hr)))
    (by omega)

theorem cardLePow_35 : Nat.card (arithmeticAbelianHeights_3 (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.cardLePow_4 h.branch.values
  exact hG.cardBound_20 (hG.up hr (by omega)) (hG.cardBound_20 (hG.up hr (by omega)) (hG.cardBound_20 hr hr))

theorem cardLePow_15 : Nat.card s.ArithmeticCarrierCarrier ≤ G^[i + 4] b :=
  hG.cardLePow_16 (hG.up h.model.valuationConditionIff (by omega)) (h.cardLePow_70 hG)

theorem powBoundInProof_443 : Nat.card (BranchCarrierCarrier s.σ.g → Fin s.branchInProof_2) ≤ G^[i + 12] b :=
  hG.powBoundInProof_262 (cardLePow_12 hG h.model.genusImpl) (hG.cardLePow_4 (hG.up (h.powBoundInProof_240 hG) (by omega)))

theorem powBoundInProof_485 : s.reductionInProof ≤ G^[i + 5] b :=
  hG.mulLeMax (hG.subalgebraBound (i := i + 2) (by norm_num))
    (hG.derivIdealSheafIterate_pow_le (h.model.powBoundInProof_39 hG) (hG.subalgebraBound (i := i + 1) (by norm_num)))

private theorem powBoundInProof_1332 : s.irredInProof_3 ≤ G^[i + 5] b :=
  hG.add_memInProof (hG.derivIdealSheafIterate_pow_le (h.model.powBoundInProof_39 hG) (hG.subalgebraBound (i := i + 1) (by norm_num)))
    (hG.up h.branch.values (by omega))

theorem powBoundInProof_711 : s.irredInProof_3 ≤ G^[i + 12] b := hG.up (h.powBoundInProof_1332 hG) (by omega)

theorem logLePow_30 : s.logInProof_14 ≤ G^[i + 20] b := by
  have hF : Fintype.card (BranchCarrierCarrier s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact cardLePow_12 hG h.model.genusImpl
  have hT : s.branchInProof_2 ≤ G^[i + 11] b := hG.up (h.powBoundInProof_240 hG) (by omega)
  have h8Impl : 8 * s.σ.irredInProof + 2 ≤ G^[i + 5] b :=
    hG.add_memInProof (hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) (h.model.powBoundInProof_39 hG))
      (hG.subalgebraBound (i := i + 2) (by norm_num))
  have hP : (8 * s.σ.irredInProof + 2) * s.irredInProof_3 ≤ G^[i + 12] b :=
    hG.up (hG.mulLeMax h8Impl (h.powBoundInProof_1332 hG)) (by omega)
  unfold BasisBranchData.logInProof_14
  exact hG.up (hG.mulLeMax (hG.mulLeMax hF hT) hP) (by omega)

end BasisBranchData.SizePolyCentreClassesData

end Arithmetic.CurveReduction
