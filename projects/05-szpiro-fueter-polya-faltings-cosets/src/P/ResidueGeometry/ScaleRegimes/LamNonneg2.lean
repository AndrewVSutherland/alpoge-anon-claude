module
public import P.ResidueGeometry.ResidueFamilies.IncLift
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsAdmissibleWindow
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.ResidueFamilies.IncLam
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.AddMonoidAlgebraCondition

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
theorem _root_.Arithmetic.ScaleRegime.arithmeticSubIff_2 : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, AddMonoidAlgebraCondition (Arithmetic.ScaleRegime.subringMembership s) s.lam := by
  filter_upwards [Arithmetic.ScaleRegime.evalEqDep 3 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s ht hl
  have h : (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ := by positivity
  refine subInProof (by change 0 < (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 2; positivity) ?_ hl
  change (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 2 < _
  nlinarith
theorem _root_.Arithmetic.ScaleRegime.arithmeticSubIff_5 : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ / 2 ≤ √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) ∧ √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) ≤ (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ := by
  filter_upwards [Arithmetic.ScaleRegime.arithmeticSubIff_2,
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s h ht
  have h0 : 0 < (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ := by positivity
  have e : (Arithmetic.ScaleRegime.subringMembership s) = (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBound_2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith
theorem _root_.Arithmetic.ScaleRegime.lamNonneg : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, 0 ≤ (1 + 3 / √(Arithmetic.ScaleRegime.sumIffAeval s)) * lo (Arithmetic.ScaleRegime.subringMembership s) s.lam * windowMass (Arithmetic.ScaleRegime.subringMembership s) ∧
    (1 + 3 / √(Arithmetic.ScaleRegime.sumIffAeval s)) * lo (Arithmetic.ScaleRegime.subringMembership s) s.lam * windowMass (Arithmetic.ScaleRegime.subringMembership s) ≤ s.lam := by
  filter_upwards [Arithmetic.ScaleRegime.arithmeticSubIff_2,
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √(Arithmetic.ScaleRegime.sumIffAeval s) := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √(Arithmetic.ScaleRegime.sumIffAeval s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (Arithmetic.ScaleRegime.subringMembership s) s.lam := by linarith [h.mulBoundInProof_2]
  have h₄ : 0 ≤ windowMass (Arithmetic.ScaleRegime.subringMembership s) := by linarith [h.hLe_7, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √(Arithmetic.ScaleRegime.sumIffAeval s)) * lo (Arithmetic.ScaleRegime.subringMembership s) s.lam * windowMass (Arithmetic.ScaleRegime.subringMembership s) ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.expBound_2, h.small]
    _ = s.lam := by ring
section ValuationMvPolynomialCondition
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstantsImpl W n lam η)
end ValuationMvPolynomialCondition
end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
