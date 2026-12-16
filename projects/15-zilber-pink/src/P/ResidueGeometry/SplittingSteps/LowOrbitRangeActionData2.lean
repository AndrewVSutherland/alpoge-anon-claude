module

public import P.ResidueGeometry.SplittingSteps.Split4
public import P.ResidueGeometry.SplittingSteps.FinitePlaceEqFinrank

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

theorem distBound_51 {X : Type} [MetricSpace X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] (g : mixedRenamingGroup)
    (x y : X) : dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : GaussianGeometry K} {ι Δ : Type} [Fintype ι]

def LowOrbitRangeActionData (L : SubBoundedLatticeHomData W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : MixedSampleSpace → Δ) (z : ι → W.M.F)
    (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : MixedSampleSpace → Γ) (x pointSubmodule : ι → W.M.F) (x₀ : W.M.F) (χ : L2Filtration L.S) (g : mixedRenamingGroup)
    (δ : ℝ), IsUniformLocal E → Indep E Z →
    (∀ i, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer E (x i) ∧ StepCondition (pointSubmodule i) R ∧ dist (pointSubmodule i) (x i) ≤ τ) → IsPolarToInvariants x₀ →
    IsFixedByStabilizer E x₀ → StepCondition χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalIdentity_14 (ν i) χ) (x i) ≤ 3) → dist (L.evalIdentity_14 0 χ) x₀ ≤ 3 →
    (∀ i, dist (g • (pointSubmodule i ⊞₂ z i)) (pointSubmodule i ⊞₂ z i) ≤ δ) → dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem lamPos_2 :
    ∀ᶠ s : Sc in subIff_2, 0 < s.tiImpl 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.tiImpl 16 := by
  filter_upwards [cLeLam 1, lamBound 4 21] with s hl hJImpl
  refine ⟨by unfold Sc.tiImpl; positivity, by linarith, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.tiImpl 16 := by rw [Sc.tiImpl, inv_pow]; field_simp; ring

theorem arithmeticSubIff_11 : ∀ᶠ s : Sc in subIff_2, ∀ {K : Type} [Field K] [Infinite K] (W : GaussianGeometry K)
    [W.IsDense] (L : SubBoundedLatticeHomData W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ)
    (Z : MixedSampleSpace → Δ) (z : ι → W.M.F) (mvPolynomialInProof_1018 : L2Filtration L.S), UnivFilterCondition ν s.J⁻¹ →
    (∀ i, IsFixedByStabilizer Z (z i) ∧ StepCondition (z i) (s.lam ^ 5) ∧ radius (z i) ≤ m) →
    L.StepSubSubalgebraEndCondition ν (s.tiImpl 16) z mvPolynomialInProof_1018 → StepCondition mvPolynomialInProof_1018 (s.lam ^ 5) →
    LowOrbitRangeActionData L ν (s.tiImpl 16) (s.lam ^ 5) (s.tiImpl 17) (20 * √(m + 1)) Z z (L.evalIdentity_14 0 mvPolynomialInProof_1018) := by
  filter_upwards [_root_.ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.split 16, lamPos_2, cLeLam 1] with s sp ⟨pos, hAlgebraMapNeZero, cardInl⟩ hl
    K _ _ W _ L ι Δ _ _ ν m Z z mvPolynomialInProof_1018 hν hz h₀ r₀
  intro Γ _ E x pointSubmodule x₀ χ g δ hE hi hx n₀ f₀ hχ fin stepSub_4 isOpenMemTarget distLeMul_2 hg
  have hm : 0 ≤ m := (valueNonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have lab : ∀ i, StepCondition (pointSubmodule i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => by
    simpa [two_mul] using (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, hξ, subsetInsert⟩ := L.existsMatrixIsUnit hν pos (by positivity) cardInl _ lab
  have sq := sp W L ν (s.tiImpl 16) (s.lam ^ 5) m E Z x pointSubmodule z x₀ 0 χ mvPolynomialInProof_1018 ξ hν le_rfl
    (pow_le_pow_right₀ hl (by norm_num)) hm hE hi hx n₀ f₀ hz hχ fin stepSub_4 isOpenMemTarget distLeMul_2 h₀ r₀ hξ subsetInsert
  have liftBound := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (sq.trans
    (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num : _ ≤ (10 * √(m + 1)) ^ 2))
  have move := distBound_69 L pos.le g hξ hξ hg ⟨_, _, hν, pos, by positivity, cardInl, lab⟩ 0
  linarith [distBound_51 g (x₀ ⊞₂ L.evalIdentity_14 0 mvPolynomialInProof_1018) (L.evalIdentity_14 0 ξ), dist_comm (L.evalIdentity_14 0 ξ) (x₀ ⊞₂ L.evalIdentity_14 0 mvPolynomialInProof_1018)]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
