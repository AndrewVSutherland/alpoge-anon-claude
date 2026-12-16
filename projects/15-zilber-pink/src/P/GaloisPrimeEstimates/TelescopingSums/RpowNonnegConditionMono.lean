module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairMemDomUpperData

theorem RpowNonnegCondition.mono (w : PairMemDomUpperData L) {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (h : w.RpowNonnegCondition c' sc g) :
    w.RpowNonnegCondition c sc g := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  exact ⟨ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono hcc h.1, AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w h.2 coefficientNormInProof hcc⟩

theorem RpowNonnegCondition.unfoldInProof (w : PairMemDomUpperData L) {c : ℕ} {sc sc₁ : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (h : w.RpowNonnegCondition c sc g)
    (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) : w.RpowNonnegCondition c sc₁ g := by
  unfold PairMemDomUpperData.RpowNonnegCondition PairMemDomUpperData.AlgebraMapCondition_4 ParWidthFactorialBoundTestData SubringOrderExponentTestData at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem AtTopMeasureCondition.existsSc (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) (h : a = b) : ∃ J' : w.AtTopMeasureCondition sc β q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

end PairMemDomUpperData

theorem GenusTailGtCondition.valueNonneg_3 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)} {R D ε : ℝ}
    (h : w.GenusTailGtCondition J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := finsuppIdentity (∀ α, expIdentity w.D (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (Ext.heightNonneg _ hy.fin) hy.ht

theorem GenusTailGtCondition.spanUniv_17 (w : PairMemDomUpperData L) {sc sc' : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)}
    {J' : ∀ α, w.AtTopMeasureCondition sc' β (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.GenusTailGtCondition J R D ε) :
    w.GenusTailGtCondition J' R D ε := by
  intro X hX
  have e : w.spanUniv_2 J' X = w.spanUniv_2 J X := by
    simp only [PairMemDomUpperData.spanUniv_2, h]
  rw [e]
  exact hP X hX

end ZeroFreeHalfPlane.Field.QuantitativeImpl
