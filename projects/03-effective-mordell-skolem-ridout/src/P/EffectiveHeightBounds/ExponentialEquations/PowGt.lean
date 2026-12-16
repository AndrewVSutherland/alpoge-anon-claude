module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

section finProdFinEquivInProof_12

variable {K : Type} [Field K] {k : ℕ}

private lemma expIdentity_318 (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    expInProof_13 (γ * δ) n = expInProof_13 γ n * expInProof_13 δ n := by
  simp only [expInProof_13, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private lemma expEqPow_13 (i : Fin k) (μ : Kˣ) (n : Fin k → ℤ) :
    expInProof_13 (Pi.mulSingle i μ) n = μ ^ n i := by
  unfold expInProof_13
  rw [Fintype.prod_eq_single i fun l hl => by simp [Pi.mulSingle_eq_of_ne hl]]
  simp

private lemma oneIdentity_441 (n : Fin k → ℤ) : expInProof_13 (1 : Fin k → Kˣ) n = 1 := by
  simp [expInProof_13]

private lemma oneIdentityGt (c : K) : ExpCondition_18 (fun _ : Fin k → ℤ => c) :=
  ⟨1, fun _ => c, fun _ => 1, fun n => by simp [expInProof_30, oneIdentity_441]⟩

private lemma powGt_72 (i : Fin k) (μ : Kˣ) :
    ExpCondition_18 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K)) :=
  ⟨1, fun _ => 1, fun _ => Pi.mulSingle i μ, fun n => by simp [expInProof_30, expEqPow_13]⟩

private lemma appendSumUnivAdd_2 {f g : (Fin k → ℤ) → K} (hf : ExpCondition_18 f)
    (hg : ExpCondition_18 g) : ExpCondition_18 (f + g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ + r₂, Fin.append a₁ a₂, Fin.append β₁ β₂, fun n => ?_⟩
  simp [expInProof_30, Fin.sum_univ_add, h₁ n, h₂ n]

private lemma finProdFinEquivMulApply {f g : (Fin k → ℤ) → K} (hf : ExpCondition_18 f)
    (hg : ExpCondition_18 g) : ExpCondition_18 (f * g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ * r₂, fun j => a₁ (finProdFinEquiv.symm j).1 * a₂ (finProdFinEquiv.symm j).2,
    fun j => β₁ (finProdFinEquiv.symm j).1 * β₂ (finProdFinEquiv.symm j).2, fun n => ?_⟩
  rw [Pi.mul_apply, h₁ n, h₂ n]
  unfold expInProof_30
  rw [← finProdFinEquiv.sum_comp, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [Equiv.symm_apply_apply, expIdentity_318, Units.val_mul]
  ring

theorem powGt_67 : ExpConditionCondition_6 := fun _ _ _ =>
  ⟨oneIdentityGt, powGt_72, fun _ _ => appendSumUnivAdd_2,
    fun _ _ => finProdFinEquivMulApply⟩

end finProdFinEquivInProof_12

end Arithmetic.Roth.Subspace
