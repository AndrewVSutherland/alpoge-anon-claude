module
public import P.EllipticGaloisImages.LargeImageFrames.AlgebraicClosureZMod

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

private noncomputable def toAffinePoint_7 {F : Type} [Field F] {W : WeierstrassCurve F} :
    AlgebraMapCarrier W → AlgebraicClosure F
  | .zero => 0
  | .some x _ _ => x

private noncomputable def toAffinePoint_20 {F : Type} [Field F] {W : WeierstrassCurve F} :
    AlgebraMapCarrier W → AlgebraicClosure F
  | .zero => 0
  | .some _ y _ => y

private theorem pIdentity_50 {F : Type} [Field F] {W : WeierstrassCurve F}
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W)
    (hx : σ (toAffinePoint_7 P) = toAffinePoint_7 P) (hy : σ (toAffinePoint_20 P) = toAffinePoint_20 P) : pointsAlgebraicClosure W σ P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [toAffinePoint_7, toAffinePoint_20] at hx hy
    simp only [pointsAlgebraicClosure, WeierstrassCurve.Affine.Point.map_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx, hy⟩

theorem finiteDimensionalLeKer {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W} (he : InjectiveRangeCondition W p e) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      E.fixingSubgroup ≤ (algebraicClosureZMod_2 he).ker := by
  set S : Set (AlgebraicClosure F) :=
    Set.range (fun v => toAffinePoint_7 (e v)) ∪ Set.range (fun v => toAffinePoint_20 (e v))
  have hS : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  refine ⟨IntermediateField.adjoin F S,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
  intro σ hσ
  have hfix : ∀ x ∈ S, σ x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x (IntermediateField.subset_adjoin F S hx)
  have hptImpl : ∀ v, pointsAlgebraicClosure W σ (e v) = e v := fun v =>
    pIdentity_50 σ (e v) (hfix _ (Or.inl ⟨v, rfl⟩)) (hfix _ (Or.inr ⟨v, rfl⟩))
  have h1 : algebraicClosureZMod_2 he σ = 1 := gIdentity_19 he fun v => by simpa using hptImpl v
  exact h1

end Corollaries.LargeModPImage
