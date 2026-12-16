import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights
open NumberField Height MvPolynomial Module IsWeightedHomogeneousLogHeightTheory

namespace UnivCondition_4

theorem matrixIdentity_1070 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : matrixInProof_80 (∅ : Set ι) x v I J = (Matrix.of fun s t => v s (I t)).det := by
  simp [matrixInProof_80]

theorem emptyEqZero_8 {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (x : ι → F) :
    finitePlaceLog β (∅ : Set ι) x = 0 := by
  simp [finitePlaceLog]

end UnivCondition_4

open UnivCondition_4 in
theorem univCondition : UnivCondition_4 := by
  intro e C h n σ ν L _ _ _ _ _ _ β ρ Λ hΛ hcard finsuppSingle_53 F _ _ x v _ _ hzeroImpl hdetImpl hvImpl hSpanGtWithLp
  obtain rfl : Λ = ∅ := hΛ.resolve_left id
  rcases h n σ ν L β ρ hcard finsuppSingle_53 F x v hzeroImpl hdetImpl hvImpl hSpanGtWithLp with hH | hle
  · exact Or.inl hH
  · right
    simp only [matrixIdentity_1070, emptyEqZero_8]
    refine le_trans (logHeight_comp_le
      (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
        (⟨p.1.1, p.2.1⟩ : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl}))
      (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det)) ?_
    have hC : (C n (finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
        C n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F) := by ring
    linarith

end Arithmetic.TangentFormHeights
