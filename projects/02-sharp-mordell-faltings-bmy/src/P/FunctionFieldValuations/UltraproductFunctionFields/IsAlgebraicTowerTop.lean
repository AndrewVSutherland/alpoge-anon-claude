import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

namespace JpOfRightTheory

theorem xEqY_14 {K : Type} [Field K] {C : SmoothCurve K} {x y : C.Point} (h : x.valuationLtOne_4 = y.valuationLtOne_4) : x = y := by
  obtain ⟨e, he⟩ := locInProof_2.mkHu_2 K C
  refine e.injective (Subtype.ext (ValuationSubring.toSubring_injective ?_))
  rw [he, he, h]

theorem rangeConditionImage {X : Scheme.{0}} [IsIntegral X] {E K : Type} [Field E] [Field K] (σ : E →+* K) {n : ℕ}
    {q : Spec (.of E) ⟶ X} {s : Fin n → X.functionField} {a : Fin n → E} (h : IsImage q s a) :
    IsImage (spec σ ≫ q) s (σ ∘ a) := by
  obtain ⟨a0, u, hu⟩ := h
  refine ⟨fun e => a0 (funext fun i => σ.injective ((congrFun e i).trans (map_zero σ).symm)), u, fun i => ?_⟩
  exact (((locInProof_2.restrictInProof X E q).2.2 K σ).2 _ _).2 ⟨_, hu i, rfl⟩

end JpOfRightTheory
open JpOfRightTheory

theorem isAlgebraicTowerTop (_h : BoundedDegreeValuationData) : ComputableSizedCondition := by
  intro Φ m F K _ _ _ _ _ _ P w C p x ⟨E, _, _, _, σ, t, i, a, b, hi, hZImpl, ha, hb, hw⟩ hp hx
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have e : spec (algebraMap F K) = spec (algebraMap E K) ≫ spec (algebraMap F E) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ψ.comp_algebraMap.symm
  have hp' : IsPullback p C.hom P.C.hom (spec (algebraMap E K) ≫ spec (algebraMap F E)) := e ▸ hp
  obtain ⟨j, hj, jp⟩ : ∃ j : C.X ⟶ σ.C.X, IsPullback j C.hom σ.C.hom (spec (algebraMap E K)) ∧ j ≫ σ.p = p :=
    ⟨_, hp'.of_right' σ.change, IsPullback.lift_fst _ _ _ _⟩
  have jp' : ∀ z, σ.p (j z) = p z := fun z => by rw [← jp, Scheme.Hom.comp_apply]
  obtain ⟨-, c, hc, -⟩ := (locInProof_2.arithmeticSmoothCurve F K P.C).2 C p hp
  have one : ∀ y : C.Point, p y.valuationLtOne_4 = P.x.valuationLtOne_4 → y = c P.x := fun y hy =>
    xEqY_14 (show y.valuationLtOne_4 ∈ ({(c P.x).valuationLtOne_4} : Set C.X) from hc P.x ▸ hy)
  have ex : x = perfectFieldIsAlgebraic.pointInProof_6 hj σ.x := (one x hx).trans (one _ (by
    rw [← jp', perfectFieldIsAlgebraic.pointIdentity_3 hj, σ.point])).symm
  have xj : x.1 ≫ j ≫ i = spec (algebraMap E K) ≫ σ.x.1 ≫ i := by
    rw [← Category.assoc, ← Category.assoc, ex]
    congr 1
    exact hj.lift_fst _ _ _
  refine ⟨_, j ≫ i, hj.paste_horiz hi, ?_, E, inferInstance, inferInstance, algebraMap E K, a, b, ?_, ?_, hw⟩
  · ext z
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, hZImpl, Set.mem_preimage, jp', Set.mem_preimage]
  · exact xj ▸ rangeConditionImage _ ha
  · exact xj ▸ rangeConditionImage _ hb

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
