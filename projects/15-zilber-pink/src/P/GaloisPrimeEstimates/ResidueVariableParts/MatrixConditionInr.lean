module
public import P.GaloisPrimeEstimates.ResidueVariableParts.PartGram
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv2
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem matrixConditionInr {sc : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0)
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (hc : w.algebraMapInProof ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal X) :
    IsPolarToInvariants (w.spanUniv_11 inrInProof_2 J γ X) := by
  have hC := w.toSubmoduleMaskElimMaskData.toExt.isClosedMatrixCondition
  have h0 : IsPolarToInvariants (0 : w.W.M.F) := fun p _ => by simp
  have key : ∀ l : List w.W.M.F, (∀ x ∈ l, IsPolarToInvariants x) → IsPolarToInvariants (l.foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons y l ih =>
      intro hl
      simp only [List.foldr_cons]
      exact hC.2.1 _ _ (hl y List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  unfold PairMemDomUpperData.spanUniv_11 boxSum
  refine key _ fun x hx => ?_
  obtain ⟨τ', -, rfl⟩ := List.mem_map.1 hx
  split
  next h => exact (J ⟨(γ, τ'), h⟩).topInProof_2 X hX
  next => exact h0

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory
