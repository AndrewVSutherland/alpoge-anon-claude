module
public import P.ResidueGeometry.ResidueFamilies.IncLift
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsAdmissibleWindow
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.AddMonoidAlgebraCondition

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
theorem _root_.Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_2 : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, AddMonoidAlgebraCondition s.subringMembership s.lam := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.evalEqDep 3 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.cLeLam 0 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine subInProof (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
theorem _root_.Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_5 : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, s.t⁻¹ / 2 ≤ √(windowMass s.subringMembership) ∧ √(windowMass s.subringMembership) ≤ s.t⁻¹ := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_2,
    Arithmetic.AbsoluteValueCastCondition.evalEqDep 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.subringMembership = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBound_2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith
theorem _root_.Arithmetic.AbsoluteValueCastCondition.lamNonneg : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, 0 ≤ (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership ∧
    (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership ≤ s.lam := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_2,
    Arithmetic.AbsoluteValueCastCondition.evalEqDep 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.cLeLam 0 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.subringMembership s.lam := by linarith [h.mulBoundInProof_2]
  have h₄ : 0 ≤ windowMass s.subringMembership := by linarith [h.hLe_7, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.subringMembership s.lam * windowMass s.subringMembership ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.expBound_2, h.small]
    _ = s.lam := by ring
section ValuationMvPolynomialCondition
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstantsImpl W n lam η)
end ValuationMvPolynomialCondition
end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
