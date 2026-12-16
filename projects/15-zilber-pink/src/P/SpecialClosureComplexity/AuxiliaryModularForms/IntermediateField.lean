import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Polynomial NumberField

def intermediateFieldInProof_85 (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance instIsSplittingFieldIntermediate (P : ℚ[X]) : IsSplittingField ℚ (intermediateFieldInProof_85 P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance instFiniteDimensionalIntermediate_2 (P : ℚ[X]) : FiniteDimensional ℚ (intermediateFieldInProof_85 P) :=
  IsSplittingField.finiteDimensional _ P

instance instNormalIntermediateField (P : ℚ[X]) : Normal ℚ (intermediateFieldInProof_85 P) := Normal.of_isSplittingField P

instance instIsGaloisIntermediateField (P : ℚ[X]) : IsGalois ℚ (intermediateFieldInProof_85 P) :=
  isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance instNumberFieldIntermediateField (P : ℚ[X]) : NumberField (intermediateFieldInProof_85 P) := {}

theorem lLeIntermediateField (L : E.snocLast) [FiniteDimensional ℚ L] :
    ∃ P : ℚ[X], L ≤ intermediateFieldInProof_85 P := by
  let b := Module.finBasis ℚ L
  have hint : ∀ i, IsIntegral ℚ ((b i : L) : ℂ) := fun i =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map (IsScalarTower.toAlgHom ℚ L ℂ))
  let P : ℚ[X] := ∏ i, minpoly ℚ ((b i : L) : ℂ)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (hint i)
  refine ⟨P, ?_⟩
  have hb : ∀ i, ((b i : L) : ℂ) ∈ intermediateFieldInProof_85 P := by
    intro i
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval ℚ _)
  intro a ha
  have h1 := congrArg (fun y : L => (y : ℂ)) (b.sum_repr ⟨a, ha⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h1
  rw [← h1]
  exact IntermediateField.sum_mem _ fun i _ => IntermediateField.smul_mem _ (hb i)

theorem intermediateFieldAlgEquiv : SubalgebraExpSymCondition_2 := by
  intro hCLeH_2 fixedFieldInProof L σ r hfd hr
  obtain ⟨c, hc⟩ := hCLeH_2
  obtain ⟨P, hle⟩ := lLeIntermediateField L
  set L' := intermediateFieldInProof_85 P
  let σ' : L' ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)).restrictNormal L'
  have hσ' : ∀ a : L', ((σ' a : L') : ℂ) = σ a := fun a =>
    AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)) L' a
  set rr := r * (discr L').natAbs
  have hrrImpl : 0 < rr := Nat.mul_pos hr (Int.natAbs_pos.2 (discr_ne_zero L'))
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, isIntegralInProof_184, -⟩ := hc ℚ L' σ' rr hrrImpl
  have hdisc : ¬ (p : ℤ) ∣ discr L' := by
    intro h
    apply hpr
    have h2 := Int.natAbs_dvd_natAbs.2 h
    rw [Int.natAbs_natCast] at h2
    exact Dvd.dvd.mul_left h2 r
  obtain ⟨v, hvImpl, hShapeEqMulPow, -⟩ := fixedFieldInProof ℚ L' (algebraMap L' ℂ) σ' p Q hp hdisc hQ hnorm isIntegralInProof_184
  refine ⟨p, v, hvImpl, fun h => hpr (Dvd.dvd.mul_right h _), fun a ha => ?_⟩
  have h1 := hShapeEqMulPow ⟨a, hle ha⟩
  rw [IntermediateField.algebraMap_apply] at h1
  rw [h1, IntermediateField.algebraMap_apply, hσ']

end PureShimura.E7
