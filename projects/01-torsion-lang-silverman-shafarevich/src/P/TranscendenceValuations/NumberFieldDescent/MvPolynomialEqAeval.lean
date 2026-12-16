import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.LogHeightLogHeightSwap
import P.TranscendenceValuations.DescentDegreeBounds.DPosBind
set_option autoImplicit false

attribute [local irreducible] EffectiveElimination.iteratedTower

namespace SmallPointsDescent.IrreducibleLocalTheory
end SmallPointsDescent.IrreducibleLocalTheory
namespace SmallPointsDescentNumberField.IrreducibleLocalTheory
open SmallPointsDescent SmallPointsDescent.IrreducibleLocalTheory
variable [matrixInProof_40]
open MvPolynomial Height Matrix
open FunctionFieldHeights (AlgebraicClosureCarrier)
noncomputable section

theorem mvPolynomialIdentity_2 {M : ℕ} (I : Ideal (MvPolynomial (Fin (M + 1)) AlgebraicClosureCarrier)) (hI : ValuationHeightToolkit.Hom I)
    (x : Fin (M + 1) → AlgebraicClosureCarrier) (t : AlgebraicClosureCarrier) (h : I ≤ ValuationHeightToolkit.colLeSpan AlgebraicClosureCarrier x) : I ≤ ValuationHeightToolkit.colLeSpan AlgebraicClosureCarrier (t • x) := by
  intro P hP
  have key : ∀ m, aeval (t • x) (homogeneousComponent m P) = 0 := fun m => by
    rw [FunctionFieldHeights.mvPolynomialIdentity_14 (homogeneousComponent_isHomogeneous m P)]
    have := h (hI P hP m)
    simp only [ValuationHeightToolkit.colLeSpan, RingHom.mem_ker] at this
    rw [this, mul_zero]
  simp only [ValuationHeightToolkit.colLeSpan, RingHom.mem_ker]
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun m _ => key m

theorem logHeightDivEqLogHeightGt {M : ℕ} (r : Fin (M + 1) → NumberFieldFinrankCarrier) (j : Fin (M + 1)) :
    SmallPointsDescentNumberField.M.idealMvPolynomial_2 (ProjectiveDynamics.varLocalHeight r) (fun i => r i / r j) := fun i => hdivImpl r i j

theorem castDiv {ι : Type} {U V : ℝ} {q : ι → NumberFieldFinrankCarrier} (h : SmallPointsDescentNumberField.M.idealMvPolynomial_2 U q) (hUV : U ≤ V) : SmallPointsDescentNumberField.M.idealMvPolynomial_2 V q := by
  intro i
  exact (h i).trans hUV

theorem mvPolynomialEqAeval : SmallPointsDescentNumberField.M.SubmoduleCondition_6 := by
  intro M κ δ D k G hok coverInProof_2 U hlowImpl H hH
  have := hok.le
  have := D.two
  obtain ⟨x, hxP, hxH⟩ := hok.dense H hH
  obtain ⟨-, e, -, he⟩ := hH
  obtain ⟨c, hcP⟩ := hok.next (l := 1) (D.normLeSingle (by omega) hxP)
  have hxU := hlowImpl x (D.normLeSingle (by omega) hxP)
  have hyU := hlowImpl _ hcP
  rw [Matrix.one_mulVec] at hxU hyU
  obtain ⟨hx0, hxI, hxq, -⟩ := hxP
  obtain ⟨hy0, -, hyqImpl, -⟩ := hcP
  choose q hq using hxq
  choose q' hq' using hyqImpl
  have ex : x = algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier ∘ q := funext hq
  have eyImpl : c • UniformBoundedness.eNNRealIdentity D.F x = algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier ∘ q' := funext hq'
  rw [ex, EffectiveElimination.C.ImpHidingTheory.affineHeightEqLogHeight_2] at hxU
  rw [eyImpl, EffectiveElimination.C.ImpHidingTheory.affineHeightEqLogHeight_2] at hyU
  obtain ⟨m, hm⟩ : ∃ m, q m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext fun i => (hq i).trans (by simp [h i]))
  obtain ⟨m', hm'⟩ : ∃ m, q' m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext fun i => (hq' i).trans (by simp [h i]))
  have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
  have hm0 : ((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) ≠ 0 := valueNeZero_48 hm
  have hCastNeZeroDistinct : ((q' m' : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) ≠ 0 := valueNeZero_48 hm'
  have ht0Impl : ((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ ≠ 0 := inv_ne_zero hm0
  have ez : (fun i => ((q i / q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) = ((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hq i, mapDivAlgebraMapEq, div_eq_inv_mul]
  refine ⟨fun i => ((q i / q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨by rw [ez]; exact mvPolynomialIdentity_2 D.I D.hom x _ hxI, fun i => q i / q m, fun i => q' i / q' m',
      c * (((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ ^ δ)⁻¹ * ((q' m' : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹,
      castDiv (logHeightDivEqLogHeightGt q m) hxU, castDiv (logHeightDivEqLogHeightGt q' m') hyU,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ ht0Impl))) (inv_ne_zero hCastNeZeroDistinct), rfl, ?_⟩
    funext j
    dsimp only
    have happ : UniformBoundedness.eNNRealIdentity D.F (((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ • x) j =
        ((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ ^ δ * UniformBoundedness.eNNRealIdentity D.F x j := FunctionFieldHeights.mvPolynomialIdentity_14 (D.isHomogeneousInProof j) _ x
    have hyjImpl : c * UniformBoundedness.eNNRealIdentity D.F x j = ((q' j : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) := hq' j
    have htd : ((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ ^ δ ≠ 0 := pow_ne_zero _ ht0Impl
    rw [ez, Pi.smul_apply, smul_eq_mul, happ, mapDivAlgebraMapEq, div_eq_mul_inv, ← hyjImpl]
    rw [show c * (((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ ^ δ)⁻¹ * ((q' m' : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ *
        (((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ ^ δ * UniformBoundedness.eNNRealIdentity D.F x j) = c * UniformBoundedness.eNNRealIdentity D.F x j * ((q' m' : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ *
        ((((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ ^ δ) * (((q m : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)⁻¹ ^ δ)⁻¹) by ring,
      mul_inv_cancel₀ htd, mul_one]
  · rw [ez, ProjectiveDynamics.mvPolynomialIdentity_13 he]
    exact mul_ne_zero (pow_ne_zero _ ht0Impl) hxH

end
end SmallPointsDescentNumberField.IrreducibleLocalTheory

