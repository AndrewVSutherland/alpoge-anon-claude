module
public import P.ThetaNullHeights.SizedThetaPresentations.Specialise

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open MvPolynomial

private theorem specialiseEqMapAlgHom (c : Type) {ι B : Type} [CommRing B] (w : ι → B) :
    specialiseImpl c w =
      ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom : _ →ₐ[ℤ] MvPolynomial c B) := by
  refine MvPolynomial.ringHom_ext (fun n => by simp) ?_
  rintro (i | i) <;> simp [specialiseImpl]

theorem ringHomKer_17 : RingHomKerCondition_3 := by
  intro c ι B _ w
  rw [specialiseEqMapAlgHom]
  change RingHom.ker ((mapAlgHom (aeval w)).comp (sumAlgEquiv ℤ c ι).toAlgHom) = _
  rw [← AlgHom.comap_ker, MvPolynomial.ker_mapAlgHom]
  change Ideal.comap _ (Ideal.map (IsScalarTower.toAlgHom ℤ (MvPolynomial ι ℤ) _) _) = _
  rw [← sumAlgEquiv_comp_rename_inr, ← Ideal.map_mapₐ, Ideal.comap_map_of_bijective]
  simpa using AlgEquiv.bijective (sumAlgEquiv ℤ c ι)

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
