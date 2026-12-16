import P.PointedCurveHeights.FunctionFieldModels.MinpolyMembership
import P.PointedCurveHeights.FunctionFieldModels.ClearMaximalIdeal
import P.PointedCurveHeights.FunctionFieldModels.AdjoinIntegralClosure

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : NumberFieldFinrankCondition F K g)

theorem NumberFieldFinrankCondition.isIntegralIffAddSubgroup (f : K) :
    IsIntegral (Algebra.adjoin D.O {D.φ.1}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {D.φ.1}) f := by
  have le : Algebra.adjoin D.O {D.φ.1} ≤ (Algebra.adjoin F {D.φ.1}).restrictScalars D.O :=
    Algebra.adjoin_le Algebra.subset_adjoin
  refine ⟨fun h => ⟨D.xMemO_2 h, h.map_of_comp_eq
    ((Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict (Algebra.adjoin F {D.φ.1}) fun x => le x.2)
    (RingHom.id K) (RingHom.ext fun _ => rfl)⟩, fun ⟨hV, h⟩ => ?_⟩
  have := D.transcendentalFiniteDimensional_2.2
  obtain ⟨p, hp, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (Algebra.adjoin D.O {D.φ.1}) K) (p := (minpoly F⟮D.φ.1⟯ f).map (algebraMap _ K))
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, D.xMemAdjoin
      (minpolyMemAdjoin D.transcendentalFiniteDimensional_2.1 h i) (D.minpolyMembership_2 hV i)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩)
    ((minpoly.monic (Algebra.IsIntegral.isIntegral f)).map _)
  exact ⟨p, hm, by rw [← Polynomial.eval_map, hp, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩

theorem NumberFieldFinrankCondition.adjoinIntegralClosure_2 :
    Module.Finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) :=
  have := D.transcendentalFiniteDimensional_2.2
  have := isDiscreteValuationRingInProof_2 fun a => (D.mem a).1
  have := isFractionRingInProof fun a => (D.mem a).1
  adjoinIntegralClosure_4 D.transcendentalFiniteDimensional_2.1 D.O

theorem secInProof_2 : RegularImpl := by
  intro F K _ _ _ _ g D
  obtain ⟨τ, hτ, -⟩ := D.bNeMvPolynomial
  refine ⟨clearMaximalIdeal (fun a => (D.mem a).1) τ hτ, D.valuationIff_12, D.valuationIdentity_23, ?_⟩
  rintro ψ (rfl | rfl)
  exacts [⟨D.adjoinIntegralClosure_2, D.isIntegralIffAddSubgroup⟩, ⟨D.swap.adjoinIntegralClosure_2, D.swap.isIntegralIffAddSubgroup⟩]

end Arithmetic.MilnorWood.Field
