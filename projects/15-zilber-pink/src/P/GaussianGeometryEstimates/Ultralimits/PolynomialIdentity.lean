module
public import P.GaussianGeometryEstimates.Ultralimits.DepthRanges

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R}

theorem sumBound_40 {n X m tendstoGtCoeff k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * tendstoGtCoeff * n ≤ X *
    n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have hK : 0 < k + 1 := by linarith
  rw [le_div_iff₀ hK, sub_mul, sub_mul, add_mul, div_mul_cancel₀ m hK.ne']
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ k + 2), sq_nonneg ((k + 1) * n -
      X)]

theorem subLeDist_28 {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ModelCondition) (x z z' : S.X) :
    v.limUnderAtTop x (v.ν z) - v.limUnderAtTop x (v.ν z') ≤ idealEqLog x * dist z z' := by
  have zero : ∀ p, v.limUnderAtTop 0 p = 0 := fun p => by
    simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using h.natAbsEqMul 0 x p
  have evalBoundInProof := h.subLeDist_3 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at evalBoundInProof
  exact evalBoundInProof.trans (mul_le_mul_of_nonneg_left (h.hDistBound z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ →
    ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem polynomialIdentity_2 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (hNeInProof : α ≠ γ) (hZImpl : R.LocMeasureCondition_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R)
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePoint,
        R.MeasureUniformOnCondition (𝔭.natDegreeIdentity (Z α) (Z γ)) lowOnePoint)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlConditionLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w) ≤ tendstoGtCoeff + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (idealEqLog z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * tendstoGtCoeff *
          idealEqLog z₀) ≤
        𝔭.depth R * (S.surjectiveIffValuation 𝔭).limUnderAtTop x ((S.surjectiveIffValuation 𝔭).ν z₀) := by
  dsimp only
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeInProof hz w (injectiveGtZMod_2 k) a
  have hL' : ∃ lowOnePoint, R.MeasureUniformOnCondition (den 𝔭 • Z α + 𝔭.finInf • Z γ) lowOnePoint := by simpa only [evalIdentity_11] using hL
  obtain ⟨x, y, rep, fibre, lower, upper, isOpenMemTarget⟩ :=
      S.distInlCondition hn F hZImpl hNeInProof k.succ_pos (injectiveGtZMod_2 k) hw
    𝔭.finInf (den 𝔭) (finInfDen hWeightedHomogeneousComponent).1 (finInfDen hWeightedHomogeneousComponent).2 (denNeIsCoprime hWeightedHomogeneousComponent k) hL'
  have node := depthBound_3 F hWeightedHomogeneousComponent rep fibre
  have evalBoundInProof := subLeDist_28 (S.bGt hWeightedHomogeneousComponent) x (S.inlConditionLeDist a (S.K Z w)) (S.K Z w)
  rw [dist_comm] at evalBoundInProof
  have hd : 0 ≤ 𝔭.depth R := (tendstoGtLog hWeightedHomogeneousComponent).2
  push_cast at lower upper
  have distBound_4 := mul_le_mul_of_nonneg_left (sumBound_40 (Nat.cast_nonneg k) lower) hd
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by rw [evalIdentity_11]; simpa only [Nat.cast_add,
      Nat.cast_one] using isOpenMemTarget, ?_⟩
  rw [S.natAbsEqMul_2, (S.bGt hWeightedHomogeneousComponent).natAbsEqMul]
  push_cast
  simp only [div_eq_mul_inv] at distBound_4 ⊢
  have hLtOfLtOfLeIdentity_26 : (0 : ℝ) < k + 1 := by positivity
  set c : ℝ := ((k : ℝ) + 1)⁻¹
  have c0 : 0 ≤ c := inv_nonneg.2 hLtOfLtOfLeIdentity_26.le
  have one : ∀ t : ℝ, c * ((k + 1) * t) = t := fun t => by
    rw [← mul_assoc, inv_mul_cancel₀ hLtOfLtOfLeIdentity_26.ne', one_mul]
  have short : c * (idealEqLog x * dist (S.K Z w) (S.inlConditionLeDist a (S.K Z w))) ≤ idealEqLog (S.K Z w) *
      dist (S.K Z w) (S.inlConditionLeDist a (S.K Z w)) := by
    calc _ ≤ c * ((k + 1) * (idealEqLog (S.K Z w) * dist (S.K Z w) (S.inlConditionLeDist a (S.K Z w)))) := by
          exact mul_le_mul_of_nonneg_left
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right upper dist_nonneg) c0
      _ = _ := one _
  have e := one (S.D (S.K Z w))
  linarith [mul_le_mul_of_nonneg_left node c0, mul_le_mul_of_nonneg_left evalBoundInProof (mul_nonneg hd c0),
    mul_le_mul_of_nonneg_left short hd]

end ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
