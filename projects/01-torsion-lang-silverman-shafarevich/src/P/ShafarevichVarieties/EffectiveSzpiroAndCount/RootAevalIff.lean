import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.MonomialAddSingleDegreeEqZeroIff

set_option autoImplicit false
namespace SmoothHypersurfaces.EffectiveFormImpl
open MvPolynomial

theorem rootAevalIff : IsHomogeneousIsSmoothFormCondition_3 := by
  intro n d N A _
  refine ⟨fun y => ⟨xMemCard.hom _, fun h k _ φ x _ hx => _root_.funext fun i => xMemCard.aevalIff φ x (h i) hx, fun B _ φ => ?_⟩, fun F G hF hG => ?_⟩
  · have e1 : submoduleSubfieldZMod_3 (φ ∘ y) = map φ (submoduleSubfieldZMod_3 y) := by
      simp only [submoduleSubfieldZMod_3, map_sum, map_mul, map_prod, map_C, map_X, Function.comp_apply]
    have e2 : ∀ i j, mvPolynomialInProof_501 (φ ∘ y) i j = map φ (mvPolynomialInProof_501 y i j) := fun i j => by
      simp only [mvPolynomialInProof_501, map_sum, map_mul, map_prod, map_C, xMemCard.opt, Function.comp_apply]
    have e3Impl : ∀ i, (X i ^ N = ∑ j, mvPolynomialInProof_501 (φ ∘ y) i j * pderiv j (submoduleSubfieldZMod_3 (φ ∘ y))) ↔
        map φ (X i ^ N) = map φ (∑ j, mvPolynomialInProof_501 y i j * pderiv j (submoduleSubfieldZMod_3 y)) := fun i => by
      simp only [e1, e2, map_sum, map_mul, map_pow, map_X, pderiv_map]
    exact ⟨e1, fun h i => (e3Impl i).2 (congrArg _ (h i)), fun hφ h i => map_injective φ hφ ((e3Impl i).1 (h i))⟩
  · obtain ⟨a, ha⟩ := xMemCard.natDegreeIdentity hF
    choose b hb using fun i j => xMemCard.starRingEndEqPadicAlgCl (hG i j)
    exact ⟨Sum.elim a fun q => b q.1.1 q.1.2 q.2, ha, _root_.funext fun i => _root_.funext fun j => hb i j⟩

end SmoothHypersurfaces.EffectiveFormImpl
