module

public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

private lemma mvPolynomialEqMul_22 {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (mvPolynomialInProof_163.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [mvPolynomialInProof_163]

private lemma functionFieldInProof_7 :
    aevalCoord 0 = coordInProof_5 * (coordInProof_5 - 1) := by
  refine (mvPolynomialEqMul_22 (A := toBaseDim.K)
    (fun i => functionFieldInProof_5 i / functionFieldInProof_5 0)).trans ?_
  change (1 : toBaseDim.K) / 1 * (coordInProof_5 / 1) * (coordInProof_5 / 1 - 1 / 1) = _
  ring

private lemma residueEqZero_6 (hEqImpl : IdealIdealCondition)
    (y : schemeInProof_2) (hy : y ∈ idealSheafData_2.support)
    (s : schemeInProof_2.presheaf.stalk y)
    (hs : algebraMap (schemeInProof_2.presheaf.stalk y) schemeInProof_2.functionField s =
      functionFieldInProof_2) :
    (schemeInProof_2.residue y).hom s * ((schemeInProof_2.residue y).hom s - 1) = 0 := by
  have hchart : y ∈ opensInProof_2 0 := (algebraMapPresheaf y).1.2 ⟨s, hs⟩
  obtain ⟨h, hspanImpl, hgerm⟩ := hEqImpl 0
  have hh : h ∈ idealSheafData_2.ideal (affineOpensInProof 0) := by
    rw [hspanImpl]
    exact Ideal.subset_span rfl
  have hzeroImpl := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (U := affineOpensInProof 0) hchart).1 hy
  have hnuImpl : ¬ IsUnit (schemeInProof_2.presheaf.germ (opensInProof_2 0) y hchart h) :=
    fun hu => (Scheme.mem_zeroLocus_iff _ _ _).1 hzeroImpl h hh
      ((Scheme.mem_basicOpen schemeInProof_2 h y hchart).2 hu)
  have hg : schemeInProof_2.presheaf.germ (opensInProof_2 0) y hchart h = s * (s - 1) := by
    apply IsFractionRing.injective (schemeInProof_2.presheaf.stalk y)
      schemeInProof_2.functionField
    rw [hgerm, functionFieldInProof_7, map_mul, map_sub, map_one, hs]
    rfl
  rw [← map_one (schemeInProof_2.residue y).hom, ← map_sub, ← map_mul, ← hg]
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hnuImpl)

theorem residueIso : PointPresheafCondition := by
  intro hEqImpl F _ _ P s x hs hx hx0 hx1 hmem
  have hres : (toBaseDim.X.residue P.pt).hom s *
      ((toBaseDim.X.residue P.pt).hom s - 1) = 0 :=
    residueEqZero_6 hEqImpl P.pt hmem s hs
  have hvalImpl := congrArg P.iso hres
  rw [map_mul, map_sub, map_one, hx, map_zero] at hvalImpl
  rcases mul_eq_zero.1 hvalImpl with h0 | h1
  · exact hx0 h0
  · exact hx1 (sub_eq_zero.1 h1)

end Arithmetic.V.SchemeSetting
