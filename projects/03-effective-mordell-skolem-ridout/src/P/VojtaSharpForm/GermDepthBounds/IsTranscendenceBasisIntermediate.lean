module
public import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm

namespace GermConditionCondition_2

variable {K : Type} [Field K] [CharZero K]

theorem valueEqZero_1071 (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem sumIdentity_9 {ι : Type} (s : Finset ι) (g : ι → K) (D : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, g i • D i) x = ∑ i ∈ s, g i * D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

end GermConditionCondition_2

open GermConditionCondition_2 in
theorem isTranscendenceBasisIntermediate_5 : GermConditionCondition_2 := by
  intro sumElimInProof_5 F _ 𝒢 d
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ 𝒢.K) 𝒢.T :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis
  refine sub_eq_zero.1 (sumElimInProof_5 𝒢.K ⊥ 𝒢.K (Fin 𝒢.s) 𝒢.T hbot _ (fun x hx => ?_) (fun j => ?_))
  · rw [Derivation.sub_apply, sumIdentity_9, valueEqZero_1071 d hx]
    simp [valueEqZero_1071 _ hx]
  · rw [Derivation.sub_apply, sumIdentity_9]
    simp [𝒢.dual]

end Arithmetic.V.SharpForm
