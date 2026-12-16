module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition
public import P.VarietiesOverNumberFields.ProjBasicOpens.ProjMemBasicOpen

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry

section

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

private theorem isRegularRingAffineOpens (b : Fin 2)
    (e : Γ(schemeInProof_2, opensInProof_2 b) ≃+* Polynomial ℚ) :
    IsRegularRing Γ(schemeInProof_2, (affineOpensInProof b).1) :=
  IsRegularRing.of_ringEquiv e.symm

private theorem isRegularLocalRingPresheaf (U : schemeInProof_2.affineOpens)
    [IsRegularRing Γ(schemeInProof_2, U.1)] (y : schemeInProof_2) (hy : y ∈ U.1) :
    IsRegularLocalRing (schemeInProof_2.presheaf.stalk y) := by
  let p := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
  let := schemeInProof_2.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (schemeInProof_2.presheaf.stalk (⟨y, hy⟩ : U.1))).toRingEquiv

theorem affineOpensInProof_2 : ArithmeticSchemeSettingCondition_6 := by
  intro h y
  obtain hy | hy := projMemBasicOpen y
  · obtain ⟨e, -⟩ := h 0
    have := isRegularRingAffineOpens 0 e
    exact isRegularLocalRingPresheaf (affineOpensInProof 0) y hy
  · obtain ⟨e, -⟩ := h 1
    have := isRegularRingAffineOpens 1 e
    exact isRegularLocalRingPresheaf (affineOpensInProof 1) y hy

end

end Arithmetic.V.SchemeSetting
