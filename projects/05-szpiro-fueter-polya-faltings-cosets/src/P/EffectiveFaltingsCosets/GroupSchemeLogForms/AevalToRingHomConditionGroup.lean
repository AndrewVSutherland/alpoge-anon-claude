module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.RelativeInequalityAt
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.RelativeInequalityAtIffTop

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AevalToRingHomCondition
variable (F : AevalToRingHomCondition ρ)

theorem relativeInequalityAtIff_4 {T : MvPolynomialGroupMapIdDualNumberData ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.Pt R}
    {c : Fin (F.r₁ + 1)} : (∃ z, F.RelativeInequalityAt T P c z) ↔ ∃ x, T.RelativeInequalityAt P (F.chartImpl c) x ∧ IsUnit (aeval x (F.Φ c)) := by
  constructor
  · rintro ⟨z, hc, x, u, hx, hz⟩
    exact ⟨x, hx, IsUnit.of_mul_eq_one u (by rw [mul_comm, ← hz c, hc])⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨fun d => ↑hu.unit⁻¹ * aeval x (F.Φ d), hu.val_inv_mul, x, _, hx, fun d => rfl⟩

def group (hρ : Homogeneous ρ) (T : MvPolynomialGroupMapIdDualNumberData ρ) (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) : MvPolynomialGroupMapIdDualNumberData F.valueEqZero_46 where
  Pt := T.Pt
  group := T.group
  map := T.map
  map_id := T.map_id
  map_map := T.map_map
  CommGroupTopologicalSpaceOpenData _ := True
  RelativeInequalityAt P c z := F.RelativeInequalityAt T P c z
  relativeInequalityAtIff h := ⟨h.1, F.aevalEqZero_91 hρ h⟩
  rangeInProof _ := trivial
  existsRelativeInequalityAt _ hc hz := F.existsRelativeInequalityAt hT hc hz
  ext := by
    rintro R _ _ P Q c z ⟨hc, x, u, hx, hz⟩ ⟨-, y, v, hy, hz'⟩
    rw [F.xEqAeval hx hc hz] at hx
    rw [F.xEqAeval hy hc hz'] at hy
    exact T.ext hx hy
  hXIdentity := by
    rintro R _ _ P i j z y ⟨-, x, u, hx, hz⟩ ⟨hyi, x', v, hx', hy⟩
    have hxx := T.hXIdentity hx hx'
    have hvImpl : v * aeval x' (F.Φ i) = 1 := by rw [← hy i, hyi]
    funext d
    rw [Pi.smul_apply, smul_eq_mul, hz d, hz i, hy d, hxx, aevalEqAlgebraMap_2 (F.isHomogeneousInProof_52 d),
      aevalEqAlgebraMap_2 (F.isHomogeneousInProof_52 i)]
    linear_combination (-(u * x (F.chartImpl i) ^ F.D * aeval x' (F.Φ d))) * hvImpl
  smul := by
    rintro R _ _ P i j z w - ⟨-, x, u, hx, hz⟩ hw
    have hAevalEqChart : aeval x (F.Φ i) = x (F.chartImpl i) * aeval x (F.polynomialMvPolynomial_7 i) := by rw [F.eq_mul, map_mul, aeval_X]
    have hvImpl : (w * u * aeval x (F.polynomialMvPolynomial_7 i)) * x (F.chartImpl i) = 1 := by rw [← hw, hz i, hAevalEqChart]; ring
    have hP := T.smul (hT (F.chartImpl i)) hx hvImpl
    have h1 : (x (F.chartImpl i) * (w * u * aeval x (F.polynomialMvPolynomial_7 i))) ^ F.D = 1 := by rw [mul_comm, hvImpl, one_pow]
    refine ⟨by rw [Pi.smul_apply, smul_eq_mul, hw], _, w * u * x (F.chartImpl i) ^ F.D, hP, fun d => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hz d, aevalEqAlgebraMap_2 (F.isHomogeneousInProof_52 d)]
    linear_combination (-(w * u * aeval x (F.Φ d))) * h1
  relativeInequalityAtIff_2 := by
    rintro R S _ _ _ _ f P c z ⟨hc, x, u, hx, hz⟩
    refine ⟨by show f (z c) = 1; rw [hc, map_one], fun l => f (x l), f u, T.relativeInequalityAtIff_2 f hx, fun d => ?_⟩
    show f (z d) = _
    rw [hz d, map_mul, ← AlgHom.comp_apply, comp_aeval]
  cover := by
    intro L _ _ P
    obtain ⟨j, x, hx⟩ := T.cover P
    obtain ⟨hxj, aevalInProof_83⟩ := T.relativeInequalityAtIff hx
    obtain ⟨d, rfl, hNeInProof⟩ := F.cover L j x hxj aevalInProof_83
    exact ⟨d, fun e => (aeval x (F.Φ d))⁻¹ * aeval x (F.Φ e), inv_mul_cancel₀ hNeInProof, x, _, hx, fun e => rfl⟩
  isOpen := by
    intro R _ _ P c
    obtain ⟨I, hI⟩ := T.relativeInequalityAtIffTop P (F.chartImpl c) (F.Φ c)
    exact ⟨I, fun S _ _ f => F.relativeInequalityAtIff_4.trans (hI S f)⟩

end AevalToRingHomCondition
end Corollaries.LogCotangent
