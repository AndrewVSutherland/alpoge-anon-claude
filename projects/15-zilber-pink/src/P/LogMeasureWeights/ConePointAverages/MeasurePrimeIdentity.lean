module
public import P.LogMeasureWeights.ConePointAverages.CardGam

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.ConeOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules

variable {p : ℕ} [Fact p.Prime]

theorem measurePrimeIdentity_2 (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by
  unfold weightInner
  congr 1
  funext μ
  ring

theorem measurePrimeIdentity_9 (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : weightInner p δ (t • γ) = t * weightInner p δ γ := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem measurePrimeEqZero (δ : ℝ → ℝ≥0) : weightInner p δ 0 = 0 := by
  unfold weightInner
  simp

theorem sumMembership_2 {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, IsBoundedWeight p (f q)) :
    IsBoundedWeight p (∑ q ∈ t, f q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact IsBoundedWeight.const (p := p) 0
  | insert q t hq ih =>
    rw [Finset.sum_insert hq]
    exact (hf q (Finset.mem_insert_self q t)).add (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

theorem measurePrimeIdentity_18 {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, IsBoundedWeight p (f q))
    {δ : ℝ → ℝ≥0} (hδ : IsBoundedWeight p δ) :
    weightInner p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * weightInner p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using measurePrimeEqZero (p := p) δ
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq' := hf q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, IsBoundedWeight p (f r) := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [measurePrimeIdentity (hq'.smul (w q)) (sumMembership_2 t _ fun r hr => (ht r hr).smul (w r)) hδ, measurePrimeIdentity_9,
      ih ht]

end ZeroFreeHalfPlane.Cone.ConeOnePointTheory
