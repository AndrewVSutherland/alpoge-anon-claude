module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ShiftConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

namespace IrreducibleCondition

theorem isUnitInProof_80 {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)
    (hf : Function.Injective f) (hu : ∀ r, IsUnit (f r) → IsUnit r) (p : R[X]) (h : IsUnit (p.map f)) :
    IsUnit p := by
  obtain ⟨s, hs, hps⟩ := Polynomial.isUnit_iff.mp h
  have hdegImpl : p.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hf p, ← hps, natDegree_C]
  rw [eq_C_of_natDegree_eq_zero hdegImpl, isUnit_C]
  apply hu
  have hcoeff := congrArg (coeff · 0) hps
  simp only [coeff_C_zero, coeff_map] at hcoeff
  rwa [← hcoeff]

theorem isUnitInProof_89 (r : ℚ) (h : IsUnit (algebraMap ℚ ℂ r)) : IsUnit r :=
  isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at h

theorem isLocalHomMapRingHom : IsLocalHom (mapRingHom (mapRingHom (algebraMap ℚ ℂ))) where
  map_nonunit p h := isUnitInProof_80 _ (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
    (isUnitInProof_80 _ (algebraMap ℚ ℂ).injective isUnitInProof_89) p h

end IrreducibleCondition

theorem irreducibleOfMap : IrreducibleCondition := fun G hG => by
  have := IrreducibleCondition.isLocalHomMapRingHom
  exact Irreducible.of_map (f := mapRingHom (mapRingHom (algebraMap ℚ ℂ))) hG

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
