import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.Shift
import P.TranscendenceValuations.TrdegIntermediateFields.StarIdentity
set_option autoImplicit false

namespace UniformPoints.EssFiniteTypeIffFgTopIffTheory_2.C
open UniformPoints.C
theorem mulIdentity_190 (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.C.CardConditionSubringCondition := by
  intro n B h k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity _ μ l algebraMapIdentity_5 _ cd p singleMembership lw
  obtain ⟨F, _, _, _, _, _, _, f1, f2, ge, tb, comapInProof⟩ := coeffEqSupport DynamicalSetting.AlgebraicClosureCarrier algebraMapIdentity_5 fg (GT.PolynomialAevalOfTranscendentalTheory.essFiniteTypeIffIntermediateField le_top fg)
  obtain ⟨D', hUniformBoundsEqBy, -⟩ := (vEqZero F K f2 σ z ((tb _ z).1 isHomogeneousIdentity.tb)).1
  obtain ⟨c, c0, hc⟩ := (uniformPoints_9 k K fg σ z D isHomogeneousIdentity).2.2 F σ z D' hUniformBoundsEqBy
  have e : ∀ m g, g * c ^ m ∈ submoduleInProof_30 D' μ m ↔ g ∈ submoduleInProof_30 D μ m := fun m g => (((uniformPoints_9 F K f2 σ z D' hUniformBoundsEqBy).1 μ m).1 _).trans (Iff.trans (forall_congr' fun O =>
    (imp_congr_left (comapInProof O).symm).trans (imp_congr_right fun d => forall₂_congr fun π _ => by
      rw [mul_right_comm]
      exact hc O ((comapInProof O).1 d) _ _ _)) (((uniformPoints_9 k K fg σ z D isHomogeneousIdentity).1 μ m).1 g).symm)
  have w : ∀ m, Lw D' μ m ↔ Lw D μ m := fun m => and_congr_right fun _ => ⟨fun ⟨y, g, a, b, d⟩ => ⟨y, g / c ^ m, (tb _ y).2 a, div_ne_zero b (pow_ne_zero _ c0), fun x u => (e m _).1 (by
    rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ c0)]
    exact d x u)⟩, fun ⟨y, g, a, b, d⟩ => ⟨y, g * c ^ m, (tb _ y).1 a, mul_ne_zero b (pow_ne_zero _ c0), fun x u => by
      rw [mul_right_comm]
      exact (e m _).2 (d x u)⟩⟩
  exact (h F K f2 σ z D' hUniformBoundsEqBy μ l f1 (fun _ => ge) cd p (singleMembership.imp fun _ t O d => t O ((comapInProof O).2 d)) ((w l).2 lw)).imp fun m a => ⟨a.1, (w m).1 a.2⟩
end UniformPoints.EssFiniteTypeIffFgTopIffTheory_2.C
