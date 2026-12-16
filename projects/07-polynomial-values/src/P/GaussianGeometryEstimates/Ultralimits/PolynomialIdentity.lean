module

public import P.GaussianGeometryEstimates.Ultralimits.DepthRanges

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R}

theorem sumBound_40 {n X m tendstoGtCoeff k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * tendstoGtCoeff * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * tendstoGtCoeff * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]

theorem subLeDist_28 {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ModelCondition) (x z z' : S.X) :
    v.limUnderAtTop x (v.ν z) - v.limUnderAtTop x (v.ν z') ≤ idealEqLog x * dist z z' := by
  have zero : ∀ p, v.limUnderAtTop 0 p = 0 := fun p => by simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using h.natAbsEqMul 0 x p
  have := h.subLeDist_3 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.hDistBound z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem polynomialIdentity_2 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (hNeInProof : α ≠ γ) (hZImpl : R.LocMeasureCondition_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R)
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePoint, R.MeasureUniformOnCondition (𝔭.natDegreeIdentity (Z α) (Z γ)) lowOnePoint)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlConditionLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w) ≤ tendstoGtCoeff + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (idealEqLog z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * tendstoGtCoeff * idealEqLog z₀) ≤
        𝔭.depth R * (S.surjectiveIffValuation 𝔭).limUnderAtTop x ((S.surjectiveIffValuation 𝔭).ν z₀) := by
  intro z₀ tendstoGtCoeff m
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeInProof hz w (injectiveGtZMod_2 k) a
  rw [evalIdentity_11] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, isOpenMemTarget⟩ := S.distInlCondition hn F hZImpl hNeInProof k.succ_pos (injectiveGtZMod_2 k) hw 𝔭.finInf (den 𝔭)
    (finInfDen hWeightedHomogeneousComponent).1 (finInfDen hWeightedHomogeneousComponent).2 (denNeIsCoprime hWeightedHomogeneousComponent k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendstoGtLog hWeightedHomogeneousComponent).2
  have bGt := S.bGt hWeightedHomogeneousComponent
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast isOpenMemTarget, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (depthBound_3 F hWeightedHomogeneousComponent hy e) pos.le
  have distBound_4 := mul_le_mul_of_nonneg_left (sumBound_40 k.cast_nonneg lower) depth
  have move : (S.surjectiveIffValuation 𝔭).limUnderAtTop x ((S.surjectiveIffValuation 𝔭).ν (S.inlConditionLeDist a z₀)) / (k + 1) ≤
      (S.surjectiveIffValuation 𝔭).limUnderAtTop x ((S.surjectiveIffValuation 𝔭).ν z₀) / (k + 1) + tendstoGtCoeff * idealEqLog z₀ := by
    have evalBoundInProof := subLeDist_28 bGt x (S.inlConditionLeDist a z₀) z₀
    rw [dist_comm] at evalBoundInProof
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ tendstoGtCoeff)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have moveEqStep := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog z₀ * idealEqLog x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((idealEqLog x ^ 2 - k * (idealEqLog z₀ * idealEqLog x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.natAbsEqMul_2, bGt.natAbsEqMul]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith

end ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
