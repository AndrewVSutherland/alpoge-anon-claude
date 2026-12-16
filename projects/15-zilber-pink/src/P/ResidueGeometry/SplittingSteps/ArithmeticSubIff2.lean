module
public import P.ResidueGeometry.SplittingSteps.Split
public import P.ResidueGeometry.SplittingSteps.FinitePlaceEqFinrank
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.SplittingSteps.Split2
public import P.ResidueGeometry.SplittingSteps.LowOrbitRangeActionData

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
section
variable {K : Type} [Field K] [Infinite K] {W : GaussianGeometry K} {ι Δ : Type} [Fintype ι]
end
theorem _root_.Arithmetic.AbsoluteValueCastCondition.lamPos_2 : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, 0 < s.tiImpl 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.tiImpl 16 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.cLeLam 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.lamBound 4 21 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))] with s hl hJImpl
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.tiImpl; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.tiImpl 16 := by rw [Sc.tiImpl, inv_pow]; field_simp; ring
theorem _root_.Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_11 : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ {K : Type} [Field K] [Infinite K] (W : GaussianGeometry K) [W.IsDense]
    (L : SubBoundedLatticeHomData W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : MixedSampleSpace → Δ)
    (z : ι → W.M.F) (mvPolynomialInProof_1018 : L2Filtration L.S), UnivFilterCondition ν s.J⁻¹ → (∀ i, IsFixedByStabilizer Z (z i) ∧ StepCondition (z i) (s.lam ^ 5) ∧ radius (z i) ≤ m) →
    L.StepSubSubalgebraEndCondition ν (s.tiImpl 16) z mvPolynomialInProof_1018 → StepCondition mvPolynomialInProof_1018 (s.lam ^ 5) →
    LowOrbitRangeActionData L ν (s.tiImpl 16) (s.lam ^ 5) (s.tiImpl 17) (20 * √(m + 1)) Z z (L.evalIdentity_14 0 mvPolynomialInProof_1018) := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.split 16 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamPos_2,
    Arithmetic.AbsoluteValueCastCondition.cLeLam 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s hs ⟨hValuePos_4, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z mvPolynomialInProof_1018 hν hz h₀ r₀
    Γ _ E x pointSubmodule x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg isOpenMemTarget distLeMul_2 hg
  have hm : 0 ≤ m := (valueNonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, StepCondition (pointSubmodule i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.existsMatrixIsUnit hν hValuePos_4 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x pointSubmodule z x₀ 0 χ mvPolynomialInProof_1018 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg isOpenMemTarget distLeMul_2 h₀ r₀ h r
  have close' : dist (L.evalIdentity_14 0 ξ) (x₀ ⊞₂ L.evalIdentity_14 0 mvPolynomialInProof_1018) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := distBound_69 L hValuePos_4.le g h h hg ⟨_, _, hν, hValuePos_4, by positivity, hπ, range⟩ 0
  linarith [distBound_51 g (x₀ ⊞₂ L.evalIdentity_14 0 mvPolynomialInProof_1018) (L.evalIdentity_14 0 ξ), dist_comm (L.evalIdentity_14 0 ξ) (x₀ ⊞₂ L.evalIdentity_14 0 mvPolynomialInProof_1018)]
end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
