import P.AbcRelativeForms.TowerExponentBounds.TowerFactorialCondition
import P.AbcRelativeForms.TowerExponentBounds.MatrixVariants
import P.AbcRelativeForms.TowerExponentBounds.BoundedDegreeEqAeval

namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps PderivCInrInjectiveTheory

theorem totalDegreeCard : NumberFieldMatrixCondition_6 := by
  intro k _ _ d g e N 𝓛 c a v ξ he equivFinInProof_5 hg hS hvImpl hξ ha
  have hr : 𝓛.s + uNeFinrank 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (UnivCarrier 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (AevalCarrier a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [uNeFinrank, VariantsImpl, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (supportMatrix 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (supportMatrix 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨uNeFinrank 𝓛 a ξ, supportMatrix 𝓛 a ξ, c, valuationIdentity_4 𝓛 a ξ, tangentImpl 𝓛 a ξ v, tangentImpl 𝓛 a ξ v,
    fun z => .inr ((cardOnePoint_2 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, hr, rfl,
    supportMatrix_2 𝓛 a ξ hg equivFinInProof_5 hξ, rfl, ?_, rfl, fun z => ⟨by simp [valuationIdentity_4, variantsInProof_2], fun j => by
      simp [tangentImpl, variantsInProof]⟩, boundedDegreeEqAeval_2 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := valuationIdentityNeZero ξ ha
      zero := fun i => derivationEqZero_3 ξ c hS (cardOnePoint_2 𝓛 a ξ i)
      hAevalNeZero := aevalNeZero_13 ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => derivationPderivEqZero ξ c hvImpl i (cardOnePoint_2 𝓛 a ξ m)
      existsSubmoduleSpan := fun i j => rfl
      cInProof := fun i => ⟨fun m => derivationPderivEqZero ξ c hvImpl i (cardOnePoint_2 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }

end Arithmetic.RelativeForm
