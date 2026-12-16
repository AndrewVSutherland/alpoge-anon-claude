import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
import P.EffectiveAbelianVarieties.ComputableUniformBounds.LeftNeZeroOfMulRightNeZeroOfMul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.RootInfinitePlace
import P.EffectiveAbelianVarieties.ComputableUniformBounds.KeyEval
import P.EffectiveAbelianVarieties.TraceHeightBounds.AEqAdd

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace DvdOfMulRightDvdDependentTheory

open MvPolynomial

theorem dependent [Algebra AlgebraicNumbers ℂ] {G M : ℕ} {L : snocLast} [NumberField L] (z : MatrixRootIntermediateFieldData G M L) (hz : z.i = algebraMapIdentity L)
    (M₀ : M ≠ 0) (hM : 4 * (denseInProof G 4).factorial ∣ M) : InrInlCarrier (valuationIdentity_24 z.Ω) G := by
  intro e
  set d := denseInProof G 4
  have hN : Even 4 := by decide
  obtain ⟨Q, LatticeSubmoduleCondition, hQ, hvImpl⟩ := ModelTranscendentalCondition.isHomogeneousIffClosure z.pNeEval hN four_ne_zero e
  obtain ⟨ρ, rfl⟩ := ModelTranscendentalCondition.finsuppMemSupport d Q hQ
  obtain ⟨y, hy⟩ : ∃ y, eval y (∑ m, C (ρ m) * ∏ j, X (m j) : MvPolynomial _ ℂ) ≠ 0 := by
    by_contra! h
    exact LatticeSubmoduleCondition (MvPolynomial.funext fun y => by simpa using h y)
  choose x hx hh using rootInfinitePlace G 4 M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  have value : ∀ (w : (Fin d → Option (Option (Fin G))) → ℂ) l,
      ∑ m, w m * ∏ j, valuationIdentity_4 4 z.Ω (nNeValuation M l) (e (m j)) = 0 ↔
        ∑ m, w m * z.i (∏ j, x l (e (m j))) = 0 := fun w l => by
    obtain ⟨c, c0, hc⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * z.i _), Finset.mul_sum, hc]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  obtain ⟨v, v1, v2, -, -⟩ := ModelTranscendentalCondition.sumNeLogHeight z.i (fun l (m : Fin d → _) => ∏ j, x l (e (m j)))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (ModelTranscendentalCondition.logHeightGt fun _ => x l ∘ e).trans (by
      simpa using mul_le_mul_of_nonneg_left ((logHeight_comp_le _ _).trans (hh l)) d.cast_nonneg))
    (fun m => ∏ j, y (m j)) ρ (fun l => (value ρ l).1 (by simpa using hvImpl (nNeValuation M l))) (by simpa using hy)
  refine ⟨∑ m, C (algebraMap L AlgebraicNumbers (v m)) * ∏ j, X (m j), d, fun hP => v2 ?_, ?_, fun b => ?_⟩
  · have := congrArg (aeval y) hP
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, map_zero] at this
    simpa [hz, algebraMapIdentity] using this
  · exact IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X AlgebraicNumbers (m j)) _
  · have := ModelTranscendentalCondition.valuationIdentityEqZero_4 keyEval z.pNeEval hN M₀ hM e (fun m => z.i (v m))
      (fun l => (value _ l).2 (by simpa using congrArg z.i (v1 l))) ((4 : ℝ) • b)
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, Function.comp_apply]
    simpa [hz, algebraMapIdentity, valuationIdentity_24, valuationIdentity_18] using this

end DvdOfMulRightDvdDependentTheory

theorem dependentValuationIdentity : ValuationIdentityCondition_2 := by
  intro _ G M L _ z hz M₀ hM
  refine ⟨?_, DvdOfMulRightDvdDependentTheory.dependent z hz M₀ hM⟩
  exact ModelTranscendentalCondition.qEqZero (p := valuationIdentity_4 4 z.Ω) (fieldIdentity 4 z.Ω) (ModelTranscendentalCondition.ofFiniteSecGt z.pNeEval (by decide) id)
    (fun n Q => leftNeZeroOfMulRightNeZeroOfMul G 4 n z.Ω Q z.pNeEval)
    fun a => Function.ne_iff.1 (fieldIdentityDet four_ne_zero (by decide) z.Ω z.pNeEval a)

end ExplicitAbelianVarieties.RelativeFormImpl
