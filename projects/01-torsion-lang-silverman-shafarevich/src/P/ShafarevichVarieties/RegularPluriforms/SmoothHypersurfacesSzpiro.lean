import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap4
import P.ShafarevichVarieties.RegularPluriforms.AckBound
set_option autoImplicit false
namespace ProjectiveVarieties.B
open MvPolynomial
theorem smoothHypersurfacesSzpiro : RingsProductRootAdaptData → NumberFieldFinrankCondition_154 → NumberFieldFinrankCondition_166 → BirationalCase.SzpiroImpl := by
  intro o aMemIntermediateField existsCastSubmatrix N n d r
  obtain ⟨a, D, existsCastSubmatrix⟩ := existsCastSubmatrix N n d r
  obtain ⟨c, aMemIntermediateField⟩ := aMemIntermediateField N n D a r
  refine ⟨c + c * (3 * (c * (a + 1))), fun K _ _ e S I valuationLtOne => ?_⟩
  obtain ⟨g, t, G, t0, l, s, gt, off⟩ := existsCastSubmatrix K e S I valuationLtOne
  obtain ⟨L, R, _, _, _, _, _, x, u, χ, f, integrableGt, top, n0, z, dg, sz⟩ := aMemIntermediateField K e _ G (Nat.mul_pos t0 (Finset.prod_pos fun w _ => hDataConditionGt_3.aIdentity w)) gt off
  have rangeIdentity_3 : BirationalCase.IsFunctionField (inrBound (gen (toAffinePoint (algebraMap K L) G))) x := ⟨integrableGt.1.2, integrableGt.2⟩
  rw [((o.gen N K _ G).2.2.2 L _).1, (o.field N K L _).2.1, s, (o.move N K I g).2.2.2.2.2.1] at rangeIdentity_3
  exact ⟨L, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, u, χ, f.trans (Nat.le_add_right _ _), PrimesSubCondition.valuationStrictBound o.move rangeIdentity_3, top, n0, z, dg.trans (Nat.le_add_right _ _),
    fun α => (hDataConditionGt_3.logHeightLeFinrank_2 o.smoothHypersurfaces_3 (sz α)).trans (hDataConditionGt_3.ackBound S t0 Module.finrank_pos f l)⟩
end ProjectiveVarieties.B
