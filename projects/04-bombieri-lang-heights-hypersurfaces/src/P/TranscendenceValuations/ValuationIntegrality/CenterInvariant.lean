import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.EffectiveIdealMembership.UniformPoints
import P.TranscendenceValuations.ValuationIntegrality.ComputableENat
set_option autoImplicit false

noncomputable section
namespace UniformPoints.ComputableAdjoinTheory
open IntermediateField GT Set MvPolynomial
theorem centerInvariant (le : UniformPoints.SubringSubCondition) : ∃ c : ℕ → ℕ, Computable c ∧ (∀ σ, σ ≤ c σ) ∧ ∀ (σ N : ℕ), N ≤ σ → ∀ {k L W : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Field W] [Algebra k L] [Algebra k W]
    (ξ : Fin N → L) (j : W →ₐ[k] L), (∀ w, j w ∈ adjoin k (range ξ)) → GeneralType k W → GenElimCondition (c σ) k W := by
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨fun n => n + m n, coeffEqConstantCoeff cm, fun _ => Nat.le_add_right _ _, ?_⟩
  intro σ N l k L W _ _ _ _ _ _ _ ξ j h gt
  obtain ⟨n, z, D, a, g, h1, h2, h3, h4, h5⟩ := UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory.subMembership (hm σ).1 ((hm σ).2 k W UniformBounds.AdjoinLeIffRestrictTotalDegreeTheory.aMemIntermediateField ((trdegLeN j h).trans (Nat.cast_le.2 l)) gt)
  exact ⟨n, z, D, a, g, h1, h2, h3, h4.trans (Nat.le_add_left _ _), h5⟩
theorem aevalEqRange {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : UniformBounds.GeneralPosition.CutOutInWeight δ X) : UniformBounds.GeneralPosition.CutOutInWeight δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
end UniformPoints.ComputableAdjoinTheory
