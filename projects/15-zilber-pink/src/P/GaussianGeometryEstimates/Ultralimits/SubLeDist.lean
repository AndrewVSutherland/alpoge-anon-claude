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
      𝔭.depth R * (idealEqLog (S.K Z w) ^ 2 - (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) -
          eNNRealLeMetric R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.valuationLePow_3.limUnderAtTop 𝔭 x (S.valuationLePow_3.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 hNeInProof hZImpl hz hWeightedHomogeneousComponent hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1] with i hi hJImpl
    linarith [Real.log_nonneg hJImpl]
  have e2 : (0 : ℝ) < ε / 2 := half_pos hε
  have inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
  have sq : Tendsto (fun k : ℕ => √(2 * (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) -
      eNNRealLeMetric R.n S.κ fun j => w (γ, j))
      / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (2 * (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) -
      eNNRealLeMetric R.n S.κ fun j => w (γ, j)))).sqrt
  have zilberPinkConjectureEqToL : Tendsto (fun k : ℕ => 𝔭.depth R * ((eNNRealLeMetric R.n S.κ (fun j => w (α, j)) -
      eNNRealLeMetric R.n S.κ fun j => w (γ, j)) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) -
      eNNRealLeMetric R.n S.κ fun j => w (γ, j))).const_mul (𝔭.depth R)
  obtain ⟨k, hk₁, hk₂⟩ := ((sq.eventually (gt_mem_nhds e2)).and (zilberPinkConjectureEqToL.eventually (gt_mem_nhds
      e2))).exists
  have tendstoGtCoeff : Tendsto (fun a => dist (S.K Z w) (S.inlConditionLeDist a (S.K Z w))) atTop (𝓝 0) := by
    simpa [dist_comm] using (S.tendstoGtAtTop_11 (S.K Z w)).dist (tendsto_const_nhds (x := S.K Z w))
  have tl' : Tendsto (fun a => 𝔭.depth R * (((k : ℝ) + 3) * dist (S.K Z w) (S.inlConditionLeDist a (S.K Z w)) *
      idealEqLog (S.K Z w))) atTop (𝓝 0) := by
    simpa using ((tendstoGtCoeff.const_mul ((k : ℝ) + 3)).mul_const (idealEqLog (S.K Z w))).const_mul (𝔭.depth R)
  obtain ⟨a, ha₁, ha₂⟩ := ((tendstoGtCoeff.eventually (gt_mem_nhds e2)).and (tl'.eventually (gt_mem_nhds
      e2))).exists
  obtain ⟨x, hx, hb⟩ := IsCoprimeOneLeftIsCoprimeOneRightTheory.polynomialIdentity_2 (S := S) hn hNeInProof hZImpl hz' hWeightedHomogeneousComponent hw hL k a
  refine ⟨x, by linarith, ?_⟩
  show _ ≤ 𝔭.depth R * (S.surjectiveIffValuation 𝔭).limUnderAtTop x ((S.surjectiveIffValuation 𝔭).ν (S.K Z w))
  nlinarith [hb, hk₂, ha₂]

private theorem existsSupportMonomial {x : S.filterInProof_6} {y : ℕ → S.A.M.F} (h : S.InlCondition y x) (i : ℕ) : ∃ ρ,
    BinaryForms.IsIntegerStepWithin (y i) ρ :=
  let ⟨ρ, hρ, _⟩ := h.1.range
  ⟨ρ i, hρ i⟩

private theorem triLeDist_2 {a b c a' b' c' : S.A.M.F} (ha : ∃ ρ, BinaryForms.IsIntegerStepWithin a ρ) (hb : ∃ ρ,
    BinaryForms.IsIntegerStepWithin b ρ)
    (hc : ∃ ρ, BinaryForms.IsIntegerStepWithin c ρ) (ha' : ∃ ρ, BinaryForms.IsIntegerStepWithin a' ρ) (hb' : ∃ ρ, BinaryForms.IsIntegerStepWithin b' ρ)
    (hc' : ∃ ρ, BinaryForms.IsIntegerStepWithin c' ρ) {l : ℝ} (hl : 0 ≤ l) :
    RadialMetricAction.radius (S.triImpl a b c) / l - RadialMetricAction.radius (S.triImpl a' b' c') / l ≤ dist a a' / l + dist b b' / l +
        dist c c' / l ∧
    RadialMetricAction.radius (S.triImpl a b c) / l ≤ RadialMetricAction.radius a / l + RadialMetricAction.radius b / l + RadialMetricAction.radius c / l := by
  have hLabBound : ∀ {u v t : S.A.M.F}, (∃ ρ, BinaryForms.IsIntegerStepWithin u ρ) → (∃ ρ, BinaryForms.IsIntegerStepWithin v ρ) → (∃ ρ,
      BinaryForms.IsIntegerStepWithin t ρ) →
      ∀ e : Fin 3, ∃ ρ, BinaryForms.IsIntegerStepWithin (![u, v, t] e) ρ := fun hu hvImpl ht e => by
    fin_cases e
    exacts [hu, hvImpl, ht]
  have s0 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  obtain ⟨h₁, h₂⟩ := distBound_75 S.A.mass injectiveOnePoint (hLabBound ha hb hc) (hLabBound ha' hb' hc') s0
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h₁ h₂
  rw [← sub_div, ← add_div, ← add_div, ← add_div, ← add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ hl, div_le_div_of_nonneg_right h₂ hl⟩
  have triImpl := dist_triangle (supportMonomialData_3 S.A.mass (onePoint_2 ℚ) ![a, b, c] (0, 1)) (supportMonomialData_3 S.A.mass (onePoint_2 ℚ) ![a', b',
      c'] (0, 1)) 0
  simp only [RadialMetricAction.radius, IndepCondition.triImpl]
  linarith

theorem tendstoGtTri {x y z : S.X} {x' y' z'} (hx : S.InlCondition x' x.1) (hy : S.InlCondition y' y.1) (hz : S.InlCondition z'
    z.1) :
    Tendsto (fun i => RadialMetricAction.radius (S.triImpl (x' i) (y' i) (z' i)) /
        S.lam i) (R.U : Filter ℕ) (𝓝 (S.SSImpl x y z)) := by
  set f := fun i => RadialMetricAction.radius (S.triImpl (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
  have valueNeZero_21 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have mulMemToSubmodule := fun (u : S.X) i => S.existsSupportMonomial (S.inlConditionRep u) i
  have factorialBound : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ (RadialMetricAction.radius x.1 + 1) + (RadialMetricAction.radius y.1 + 1) +
      (RadialMetricAction.radius z.1 + 1) := by
    filter_upwards [(InlCondition.tendstoGtLam (S.inlConditionRep x)).1.eventually_le_const (lt_add_one _),
      (InlCondition.tendstoGtLam (S.inlConditionRep y)).1.eventually_le_const (lt_add_one _),
      (InlCondition.tendstoGtLam (S.inlConditionRep z)).1.eventually_le_const (lt_add_one _)] with i h₁ h₂ h₃
    rw [abs_of_nonneg (div_nonneg (valueNonneg _) (valueNeZero_21 i))]
    have := (S.triLeDist_2 (mulMemToSubmodule x i) (mulMemToSubmodule y i) (mulMemToSubmodule z i) (mulMemToSubmodule x i) (mulMemToSubmodule y i) (mulMemToSubmodule z i) (valueNeZero_21 i)).2
    linarith
  have lim : Tendsto f (R.U : Filter ℕ) (𝓝 (S.SSImpl x y z)) := tendstoTendstoGt R.U factorialBound
  have completionIdentity : Tendsto (fun i => dist (x' i) (S.rep x i) / S.lam i + dist (y' i) (S.rep y i) /
      S.lam i +
      dist (z' i) (S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using ((InlCondition.tendstoGtDist hx (S.inlConditionRep x)).add (InlCondition.tendstoGtDist hy (S.inlConditionRep y))).add
      (InlCondition.tendstoGtDist hz (S.inlConditionRep z))
  have isOpenMemTarget : Tendsto (fun i => RadialMetricAction.radius (S.triImpl (x' i) (y' i) (z' i)) / S.lam i -
      f i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) completionIdentity
    have up := (S.triLeDist_2 (S.existsSupportMonomial hx i) (S.existsSupportMonomial hy i) (S.existsSupportMonomial hz i) (mulMemToSubmodule x i) (mulMemToSubmodule y
        i) (mulMemToSubmodule z i)
      (valueNeZero_21 i)).1
    have down := (S.triLeDist_2 (mulMemToSubmodule x i) (mulMemToSubmodule y i) (mulMemToSubmodule z i) (S.existsSupportMonomial hx i) (S.existsSupportMonomial hy i)
        (S.existsSupportMonomial hz i)
      (valueNeZero_21 i)).1
    rw [dist_comm (S.rep x i), dist_comm (S.rep y i), dist_comm (S.rep z i)] at down
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨up, by linarith⟩
  simpa using isOpenMemTarget.add lim
theorem subLeDist_26 (x y z x' y' z' : S.X) : S.SSImpl x y z - S.SSImpl x' y' z' ≤ dist x x' + dist y y' +
    dist z z' := by
  have valueNeZero_21 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have mulMemToSubmodule := fun (u : S.X) i => S.existsSupportMonomial (S.inlConditionRep u) i
  have completionIdentity := ((InlCondition.tendstoGtDist (S.inlConditionRep x) (S.inlConditionRep x')).add (InlCondition.tendstoGtDist (S.inlConditionRep y)
    (S.inlConditionRep y'))).add (InlCondition.tendstoGtDist (S.inlConditionRep z) (S.inlConditionRep z'))
  exact le_of_tendsto_of_tendsto' ((S.tendstoGtTri (S.inlConditionRep x) (S.inlConditionRep y) (S.inlConditionRep z)).sub
    (S.tendstoGtTri (S.inlConditionRep x') (S.inlConditionRep y') (S.inlConditionRep z'))) completionIdentity fun i =>
    (S.triLeDist_2 (mulMemToSubmodule x i) (mulMemToSubmodule y i) (mulMemToSubmodule z i) (mulMemToSubmodule x' i) (mulMemToSubmodule y' i) (mulMemToSubmodule z' i) (valueNeZero_21 i)).1
end IndepCondition

end ArithmeticProofFramework.Ultralimits
