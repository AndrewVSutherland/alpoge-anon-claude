module
public import P.EffectiveVojtaInequality.HeightBounds.ValuationConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.PderivCondition
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V.valuationInProof Arithmetic.V.EffectiveForm

namespace SystemHleadTheory

private theorem oneBound_270 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 1 ≤ G b :=
  (Nat.one_le_pow _ _ (by omega)).trans (hG.2 b)

end SystemHleadTheory

open SystemHleadTheory in
theorem systemHomogeneous_2 : ValuationConditionCondition_40 := by
  intro spanCondition_9 G d hG hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ hd x v h0 hdetImpl hvImpl shiftInProof_7
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : Arithmetic.V.PderivCondition.NumberFieldFinrankCondition_5 S d (1 / (n + 1)) (G (n + d)) (G (n + d)) :=
    spanCondition_9 S d _ _ _ (by positivity) (oneBound_270 hG _) (Nat.cast_nonneg _)
      fun lead hlead => hN S lead n d hlead hn hρ
  exact hB F hd x v ⟨h0, hdetImpl, hvImpl, shiftInProof_7⟩

end Arithmetic.Variants.ExplicitInequalities.PderivCondition
