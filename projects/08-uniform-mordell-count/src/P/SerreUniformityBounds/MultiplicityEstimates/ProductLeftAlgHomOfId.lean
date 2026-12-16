module
public import P.SerreUniformityBounds.MultiplicityEstimates.PartialDerivFun

@[expose] public section

noncomputable section

namespace Corollaries.EllipticTranscendence

namespace ArithmeticSmoothCurveCondition_4

open TensorProduct

variable (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ)

def mvPowerSeries_21 (N : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | WittVectorMvPolynomialCondition Λ η N u}
  zero_mem' := ⟨differentiable_const 0, fun _ _ _ => by simp⟩
  add_mem' := fun {u v} hu hvImpl => ⟨hu.1.add hvImpl.1, fun ω hω z => by
    simp only [Pi.add_apply, hu.2 ω hω z, hvImpl.2 ω hω z, mul_add]⟩
  smul_mem' := fun c u hu => ⟨hu.1.const_smul c, fun ω hω z => by
    simp only [Pi.smul_apply, smul_eq_mul, hu.2 ω hω z]; ring⟩

def foldrInProof_3 (N : ℕ) : mvPowerSeries_21 Λ η N →ₗ[ℂ] Fin (2 * N + 1) → ℂ where
  toFun u k := iteratedDeriv k (u : ℂ → ℂ) 0
  map_add' u v := by
    ext k
    exact iteratedDeriv_add (u.2.1.contDiff.contDiffAt) (v.2.1.contDiff.contDiffAt)
  map_smul' c u := by
    ext k
    exact iteratedDeriv_const_smul_field c _

theorem injectiveInProof_186 (hz : PeriodPairLatticeCondition_14) {θ : ℂ → ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (N : ℕ) :
    Function.Injective (foldrInProof_3 Λ η N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 : ∀ k < 2 * N + 1, iteratedDeriv k (u : ℂ → ℂ) 0 = 0 := fun k hk =>
    congrFun hu ⟨k, hk⟩
  rcases hz Λ η θ hθ N (2 * N + 1) u Unit (fun _ => 0) u.2 (fun _ _ _ => rfl)
    (fun _ k hk => h0 k hk) with h | h
  · exact Subtype.ext h
  · simp at h

theorem rankLeAdd (hz : PeriodPairLatticeCondition_14) {θ : ℂ → ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (N : ℕ) :
    Module.rank ℂ (mvPowerSeries_21 Λ η N) ≤ (2 * N + 1 : ℕ) := by
  simpa using (foldrInProof_3 Λ η N).rank_le_of_injective (injectiveInProof_186 Λ η hz hθ N)


def inlMemInr (u v : ℂ → ℂ) (z : Fin 2 → ℂ) : ℂ := u (z 0) * v (z 1)

theorem analyticAtAnalyticAtMem_2 {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (hvImpl : Differentiable ℂ v) :
    inlMemInr u v ∈ polynomialEqEval_2 := fun z _ => by
  have h0 : AnalyticAt ℂ (u ∘ fun w : Fin 2 → ℂ => w 0) z :=
    (hu.analyticAt _).comp ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  have h1 : AnalyticAt ℂ (v ∘ fun w : Fin 2 → ℂ => w 1) z :=
    (hvImpl.analyticAt _).comp ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  exact h0.mul h1

theorem powAddMulMulMulComm {N N' : ℕ} {u v : ℂ → ℂ} (hu : WittVectorMvPolynomialCondition Λ η N u) (hvImpl : WittVectorMvPolynomialCondition Λ η N' v) :
    WittVectorMvPolynomialCondition Λ η (N + N') (u * v) := ⟨hu.1.mul hvImpl.1, fun ω hω z => by
  simp only [Pi.mul_apply, hu.2 ω hω z, hvImpl.2 ω hω z, Nat.cast_add, add_mul, Complex.exp_add]; ring⟩

theorem evalGt_18 {N : ℕ} {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ specialisesLeLogHeight Λ η N) (z : Fin 2 → ℂ)
    (i : Fin 2) : WittVectorMvPolynomialCondition Λ η N fun t => f (Function.update z i t) := by
  change (fun t => f (Function.update z i t)) ∈ mvPowerSeries_21 Λ η N
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, v, hu, hvImpl, rfl⟩ := hf
    fin_cases i
    · convert (mvPowerSeries_21 Λ η N).smul_mem (v (z 1)) hu using 1
      ext t
      simp [mul_comm]
    · convert (mvPowerSeries_21 Λ η N).smul_mem (u (z 0)) hvImpl using 1
      ext t
      simp
  | zero => exact (mvPowerSeries_21 Λ η N).zero_mem
  | add f g _ _ hf hg => exact (mvPowerSeries_21 Λ η N).add_mem hf hg
  | smul c f _ hf => exact (mvPowerSeries_21 Λ η N).smul_mem c hf

theorem subalgebraBound_23 (N : ℕ) : specialisesLeLogHeight Λ η N ≤ Subalgebra.toSubmodule polynomialEqEval_2 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, hvImpl, rfl⟩
  exact analyticAtAnalyticAtMem_2 hu.1 hvImpl.1

theorem mulLeAdd_52 (N N' : ℕ) : specialisesLeLogHeight Λ η N * specialisesLeLogHeight Λ η N' ≤ specialisesLeLogHeight Λ η (N + N') := by
  rw [specialisesLeLogHeight, specialisesLeLogHeight, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨u, v, hu, hvImpl, rfl⟩, _, ⟨u', v', hu', hv', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨u * u', v * v', powAddMulMulMulComm Λ η hu hu', powAddMulMulMulComm Λ η hvImpl hv', ?_⟩
  ext z
  simp only [Pi.mul_apply]
  ring

def productLeftAlgHomOfId (N : ℕ) : mvPowerSeries_21 Λ η N →ₗ[ℂ] mvPowerSeries_21 Λ η N →ₗ[ℂ] (Fin 2 → ℂ) → ℂ :=
  LinearMap.mk₂ ℂ (fun u v => inlMemInr u v) (fun u u' v => by ext z; simp [inlMemInr, add_mul])
    (fun c u v => by ext z; simp [inlMemInr, mul_assoc]) (fun u v v' => by ext z; simp [inlMemInr, mul_add])
    (fun c u v => by ext z; simp [inlMemInr]; ring)

theorem linearMapBound_5 (N : ℕ) :
    specialisesLeLogHeight Λ η N ≤ LinearMap.range (TensorProduct.lift (productLeftAlgHomOfId Λ η N)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, hvImpl, rfl⟩
  exact ⟨(⟨u, hu⟩ : mvPowerSeries_21 Λ η N) ⊗ₜ (⟨v, hvImpl⟩ : mvPowerSeries_21 Λ η N), by simp [productLeftAlgHomOfId]; rfl⟩

theorem rankLePow_2 (hz : PeriodPairLatticeCondition_14) {θ : ℂ → ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) (N : ℕ) :
    Module.rank ℂ (specialisesLeLogHeight Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ) := by
  have h := rankLeAdd Λ η hz hθ N
  calc Module.rank ℂ (specialisesLeLogHeight Λ η N)
      ≤ Module.rank ℂ (LinearMap.range (TensorProduct.lift (productLeftAlgHomOfId Λ η N))) :=
        Submodule.rank_mono (linearMapBound_5 Λ η N)
    _ ≤ Module.rank ℂ (mvPowerSeries_21 Λ η N ⊗[ℂ] mvPowerSeries_21 Λ η N) := rank_range_le _
    _ = Module.rank ℂ (mvPowerSeries_21 Λ η N) * Module.rank ℂ (mvPowerSeries_21 Λ η N) := rank_tensorProduct'
    _ ≤ ((2 * N + 1 : ℕ) : Cardinal) * ((2 * N + 1 : ℕ) : Cardinal) := mul_le_mul' h h
    _ = ((2 * N + 1) ^ 2 : ℕ) := by push_cast; ring

end ArithmeticSmoothCurveCondition_4

theorem subalgebraBoundEvalGt : ArithmeticSmoothCurveCondition_4 := by
  intro hz Λ η θ hθ N
  exact ⟨fun f hf => ⟨ArithmeticSmoothCurveCondition_4.subalgebraBound_23 Λ η N hf, ArithmeticSmoothCurveCondition_4.evalGt_18 Λ η hf⟩,
    ArithmeticSmoothCurveCondition_4.mulLeAdd_52 Λ η N, ArithmeticSmoothCurveCondition_4.rankLePow_2 Λ η hz hθ N⟩

end Corollaries.EllipticTranscendence
