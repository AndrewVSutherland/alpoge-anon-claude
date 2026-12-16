import P.PointedCurveHeights.FamilyHeightBounds.RestrictAtlas

noncomputable section
namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open CategoryTheory AlgebraicGeometry IntermediateField NodalFamilyLemmas

open MvPolynomial in
theorem existsIsTranscendenceBasisSuperset_3 : SpecConditionCondition_10 := fun _ K _ _ _ k α h => by
  obtain ⟨s, hs, hvImpl⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {α})
    ((algebraicIndependent_singleton_iff (⟨α, rfl⟩ : ({α} : Set K))).2 h)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hvImpl
  let τ (i : ℕ) : MvPolynomial s k ≃ₐ[k] MvPolynomial s k := .ofAlgHom (aeval fun j => .X j + i)
    (aeval fun j => .X j - i) (algHom_ext fun j => by simp) (algHom_ext fun j => by simp)
  let σ (i) := IsAlgClosure.equivOfEquiv K K ((hvImpl.1.aevalEquiv.symm.trans (τ i)).trans hvImpl.1.aevalEquiv).toRingEquiv
  have e (i p) : σ i (aeval (↑) p) = aeval (↑) (τ i p) := by
    rw [← hvImpl.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← hvImpl.1.algebraMap_aevalEquiv]
    simp
  have e' (i) : σ i α = α + i := by simpa [τ] using e i (.X ⟨α, hs rfl⟩)
  exact ⟨σ, fun i l c => by simpa [e'] using c, fun i a ha =>
    show σ i (algebraMap k K ⟨a, ha⟩) = algebraMap k K ⟨a, ha⟩ by simpa [τ] using e i (C ⟨a, ha⟩)⟩

end Arithmetic.SmoothCurve.FamilyHeightBounds
