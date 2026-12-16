module
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixEqInl
public import P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction FromColsISupSumTheory
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem stepGt_3 (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) :
    IsL2Filtration fun b => columnSpan v fun i => (y i).step (b - β i) := by
  simpa only [L2Filtration.natAbsEqStep] using
    L2Filtration.stepGt_4 (monotoneInProof_11 (M := M) v) (topIdentityImp hvImpl) (leBotIffSBound v)
    (fun U V h => subLeSum_2 v U V h) fun i => (y i).shift (β i)

def subInProof_98 (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) : L2Filtration (M.Sub ρ) :=
  L2Filtration.ofIsL2Filtration (fun b => columnSpan v fun i => (y i).step (b - β i)) (stepGt_3 hvImpl y β)

theorem stepIdentity_14 (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (subInProof_98 hvImpl y β).step b = columnSpan v fun i => (y i).step (b - β i) := rfl

theorem stepIffSubmoduleSystem (hvImpl : GaussianRealCondition v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (subInProof_98 hvImpl y β).step b ≤ S ↔ ∀ i, SubmoduleSystem.Sub.columnImage (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S := by
  rw [stepIdentity_14]
  exact ⟨fun h i => (scalarColumnImageBound_5 v _ i).trans h, sBound_10⟩

omit [DecidableEq ρ] in
theorem subEqCard_3 (hm : M.mass = 1) : totalRank (M.Sub ρ) = Fintype.card ρ := by
  classical
  have top : columnSpan (1 : Matrix ρ ρ ℤ) (fun _ => (⊤ : M.Sub Unit)) = ⊤ :=
    topIdentity_27 fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩
  change FiniteMassSubmoduleSystem.rank (⊤ : M.Sub ρ) = _
  rw [← top, matrixEqSum_8, show FiniteMassSubmoduleSystem.rank (⊤ : M.Sub Unit) = 1 from hm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem stepIdentity_12 (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) :
    stepCard v y β = fun b => val ((subInProof_98 hvImpl y β).step b) - if b < 0 then totalRank (M.Sub ρ) else 0 := by
  funext b
  rw [stepCard, stepIdentity_14, subEqCard_3 hm]
  rfl

theorem stepIdentityEq_2 (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) :
    jd v y β = (subInProof_98 hvImpl y β).firstMoment := by
  rw [jd, L2Filtration.stepIdentity_7, stepIdentity_12 hm hvImpl]

theorem addEqNatAbs (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    subInProof_98 hvImpl y (fun i => β i + c) = (subInProof_98 hvImpl y β).shift c := by
  refine L2Filtration.ext (funext fun b => ?_)
  rw [L2Filtration.natAbsEqStep, stepIdentity_14, stepIdentity_14]
  congr 1
  funext i
  rw [sub_add_eq_sub_sub, sub_right_comm]

theorem mulIdentity_310 (hvImpl : GaussianRealCondition v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    subInProof_98 hvImpl (fun i => ξ • y i) (fun i => ξ * β i) = ξ • subInProof_98 hvImpl y β := by
  refine L2Filtration.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [RadialMetricAction.valueEqZero_3, stepIdentity_14, L2Filtration.stepEqBot, NNReal.coe_zero, zero_mul, sub_zero]
    split_ifs
    · exact topIdentityImp (M := M) hvImpl
    · exact leBotIffSBound (M := M) v
  · rw [L2Filtration.stepBoundInProof hξ, stepIdentity_14, stepIdentity_14]
    congr 1
    funext i
    rw [L2Filtration.stepBoundInProof hξ]
    congr 1
    field_simp

theorem stepBoundInProof_20 (hvImpl : GaussianRealCondition v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (subInProof_98 hvImpl y fun i => s * β i + t * β' i).step c ≤
      (s • subInProof_98 hvImpl y β ⊞₂ t • subInProof_98 hvImpl y β').step c := by
  rw [L2Filtration.stepEqIcc]
  refine le_iInf₂ fun c' hc' =>
    ((subInProof_98 hvImpl y _).anti (le_of_lt hc')).trans ((stepIffSubmoduleSystem hvImpl).2 fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have col : ∀ (γ : κ → ℝ) (b : ℝ), b - γ i = w →
      SubmoduleSystem.Sub.columnImage (fun j => (v j i : K)) ((y i).step w) ≤ (subInProof_98 hvImpl y γ).step b :=
    fun γ b e => e ▸ (stepIffSubmoduleSystem hvImpl).1 le_rfl i
  have e : c' - s * (w + β i) = t * (w + β' i) := by linear_combination -hw - w * hst
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · rw [L2Filtration.stepBoundInProof hs, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hs)]
    exact col β _ (add_sub_cancel_right w _)
  · rw [L2Filtration.stepBoundInProof ht, e, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]
    exact col β' _ (add_sub_cancel_right w _)

end ArithmeticProofFramework
