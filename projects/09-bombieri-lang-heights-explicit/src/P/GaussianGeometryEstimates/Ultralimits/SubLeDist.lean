module

public import P.GaussianGeometryEstimates.Ultralimits.ProjectiveVarietiesRealConditionData
import P.GaussianGeometryEstimates.Ultralimits.PolynomialIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
theorem distGt (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) z (α γ : σ) w (𝔭 : valuationSubringInProof), α ≠ γ →
    R.LocMeasureCondition_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SubringLamCondition R →
    SubMembershipCondition (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePoint, R.MeasureUniformOnCondition (𝔭.natDegreeIdentity (Z α) (Z γ)) lowOnePoint) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (idealEqLog (S.K Z w) ^ 2 - (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.valuationLePow_3.limUnderAtTop 𝔭 x (S.valuationLePow_3.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 hNeInProof hZImpl hz hWeightedHomogeneousComponent hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1] with i hi hJImpl
    linarith [Real.log_nonneg hJImpl]
  set m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.inlConditionLeDist a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.tendstoGtAtTop_11 (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * idealEqLog (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, isOpenMemTarget, elimBound_4⟩ := IsCoprimeOneLeftIsCoprimeOneRightTheory.polynomialIdentity_2 (S := S) hn hNeInProof hZImpl hz' hWeightedHomogeneousComponent hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) elimBound_4⟩

private theorem existsFinCasesExacts {x y z : S.A.M.F} (hx : ∃ ρ, BinaryForms.IsIntegerStepWithin x ρ) (hy : ∃ ρ, BinaryForms.IsIntegerStepWithin y ρ)
    (hz : ∃ ρ, BinaryForms.IsIntegerStepWithin z ρ) (v : Fin 3) : ∃ ρ, BinaryForms.IsIntegerStepWithin (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]

private theorem InlCondition.lab {x : S.filterInProof_6} {y} (h : S.InlCondition y x) (i : ℕ) : ∃ ρ, BinaryForms.IsIntegerStepWithin (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩

variable {S} in
private theorem triLeDist {x y z u v w : S.filterInProof_6} {x' y' z' u' v' w'} (hx : S.InlCondition x' x) (hy : S.InlCondition y' y)
    (hz : S.InlCondition z' z) (hu : S.InlCondition u' u) (hvImpl : S.InlCondition v' v) (hw : S.InlCondition w' w) (i : ℕ) :
    RadialMetricAction.radius (S.triImpl (x' i) (y' i) (z' i)) / S.lam i - RadialMetricAction.radius (S.triImpl (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    RadialMetricAction.radius (S.triImpl (x' i) (y' i) (z' i)) / S.lam i ≤
      RadialMetricAction.radius (x' i) / S.lam i + RadialMetricAction.radius (y' i) / S.lam i + RadialMetricAction.radius (z' i) / S.lam i := by
  have evalBoundInProof := distBound_75 S.A.mass injectiveOnePoint (S.existsFinCasesExacts (InlCondition.lab S hx i) (InlCondition.lab S hy i) (InlCondition.lab S hz i))
    (S.existsFinCasesExacts (InlCondition.lab S hu i) (InlCondition.lab S hvImpl i) (InlCondition.lab S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at evalBoundInProof
  have triImpl := dist_triangle (S.triImpl (x' i) (y' i) (z' i)) (S.triImpl (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 triImpl).trans evalBoundInProof.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right evalBoundInProof.2 (Nat.cast_nonneg _)⟩

variable {S} in
private theorem tendstoGtTri_2 {x y z : S.filterInProof_6} {x' y' z'} (hx : S.InlCondition x' x) (hy : S.InlCondition y' y) (hz : S.InlCondition z' z) :
    Tendsto (fun i => RadialMetricAction.radius (S.triImpl (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => RadialMetricAction.radius (S.triImpl (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((InlCondition.tendstoGtLam hx).1.add (InlCondition.tendstoGtLam hy).1).add (InlCondition.tendstoGtLam hz).1
  refine tendstoTendstoGt R.U (C := RadialMetricAction.radius x + RadialMetricAction.radius y + RadialMetricAction.radius z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (RadialMetricAction.valueNonneg _) (Nat.cast_nonneg _))]
  exact (triLeDist hx hy hz hx hy hz i).2.trans hi

variable {S} in
private theorem triLeDist_3 {x y z u v w : S.filterInProof_6} {x' y' z' u' v' w'} (hx : S.InlCondition x' x) (hy : S.InlCondition y' y)
    (hz : S.InlCondition z' z) (hu : S.InlCondition u' u) (hvImpl : S.InlCondition v' v) (hw : S.InlCondition w' w) :
    (ultralimit R.U fun i => RadialMetricAction.radius (S.triImpl (x' i) (y' i) (z' i)) / S.lam i) -
      (ultralimit R.U fun i => RadialMetricAction.radius (S.triImpl (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendstoGtTri_2 hx hy hz).sub (tendstoGtTri_2 hu hvImpl hw))
    (((InlCondition.tendstoGtDist hx hu).add (InlCondition.tendstoGtDist hy hvImpl)).add (InlCondition.tendstoGtDist hz hw))
    fun i => (triLeDist hx hy hz hu hvImpl hw i).1

theorem tendstoGtTri {x y z : S.X} {x' y' z'} (hx : S.InlCondition x' x.1) (hy : S.InlCondition y' y.1) (hz : S.InlCondition z' z.1) :
    Tendsto (fun i => RadialMetricAction.radius (S.triImpl (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.SSImpl x y z)) := by
  have le := triLeDist_3 hx hy hz (S.inlConditionRep x) (S.inlConditionRep y) (S.inlConditionRep z)
  have ge := triLeDist_3 (S.inlConditionRep x) (S.inlConditionRep y) (S.inlConditionRep z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [SSImpl, le_antisymm ge le]
  exact tendstoGtTri_2 hx hy hz
theorem subLeDist_26 (x y z x' y' z' : S.X) : S.SSImpl x y z - S.SSImpl x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  triLeDist_3 (S.inlConditionRep x) (S.inlConditionRep y) (S.inlConditionRep z) (S.inlConditionRep x') (S.inlConditionRep y') (S.inlConditionRep z')
end IndepCondition

end ArithmeticProofFramework.Ultralimits
