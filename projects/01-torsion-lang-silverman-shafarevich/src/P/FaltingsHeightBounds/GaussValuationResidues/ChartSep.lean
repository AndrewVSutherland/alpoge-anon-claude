module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0}

private theorem detLeOne_5 {a : Matrix (Fin g) (Fin g) F} (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine v.map_sum_le fun σ _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_one' ?_ (Finset.prod_le_one' fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

private theorem spanMatrixLe (hB : CharZeroMatrixCondition) {T f : Fin g → F} {ψ φ : F} (hT : OrthonormalCondition v T) (hf : ∀ i, v (f i) ≤ 1)
    (e : natDegreeIdentity AlgebraicClosureCarrier ψ T = natDegreeIdentity AlgebraicClosureCarrier φ f) : v ψ ≤ v φ := by
  choose a ha hd using fun i => hT.span (f i) (hf i)
  obtain ⟨h₁, -, h₃⟩ := hB AlgebraicClosureCarrier F g T
  rw [h₁ φ f (Matrix.of a) hd] at e
  rw [((h₃ hT.basis).1 _).unique rfl e, map_mul]
  exact mul_le_of_le_one_right' (detLeOne_5 ha)

public theorem chartSep : ConeConditionCondition_2 := by
  intro hB hC hG hE hF hS hX F _ _ s v g
  have chartImpl (T : Fin g → F) (hvImpl : ArithmeticCondition_4 s v) (hT : BijectiveOfRealCondition AlgebraicClosureCarrier T) (hg : ContinuousOnPtsCondition s.v v T) :
      ∃ T' : Fin g → F, ValuationPlaceFrameData s v T' := by
    obtain ⟨T', b, g', sep⟩ := hS F s v g T hT hg
    obtain ⟨y, hy⟩ := hX F s v g T' hvImpl b sep
    let E := adjoin AlgebraicClosureCarrier (Set.range T')
    let t : Fin g → E := fun i => ⟨T' i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have top : adjoin AlgebraicClosureCarrier (Set.range t) = ⊤ := by
      apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    have algebraicIndependentIdentity : ContinuousOnPtsCondition s.v (v.comap (algebraMap E F)) t := fun P => by
      rw [← g' P, Valuation.comap_apply]
      exact congrArg v (MvPolynomial.aeval_algebraMap_apply F t P).symm
    exact ⟨T', hvImpl, hE.1 E F s v y g t (hG AlgebraicClosureCarrier E g t s s.v _ (hC s).1 top algebraicIndependentIdentity).1 hy (hE.2 E s _ g t top algebraicIndependentIdentity), g',
      sep, y, hy⟩
  refine ⟨chartImpl, ?_⟩
  rintro _ _ ⟨hvImpl, T, ψ, hT, rfl, rfl⟩
  refine ⟨?_, fun f φ hf e => spanMatrixLe hB hT hf e⟩
  obtain ⟨T', h⟩ := chartImpl T hvImpl hT.basis (hF F s v g T hvImpl hT)
  obtain ⟨ψ', e, -⟩ := ((hB AlgebraicClosureCarrier F g T').2.2 h.frame.basis).1 (natDegreeIdentity AlgebraicClosureCarrier ψ T)
  exact ⟨T', ψ', h, e, le_antisymm (spanMatrixLe hB h.frame hT.mem e.symm) (spanMatrixLe hB hT h.frame.mem e)⟩

end Arithmetic.AbelianHeights.Dual
