import P.FaltingsHeightBounds.GaussValuationExtensions.DistribSMulToAddMonoidHomApply
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap

namespace Arithmetic.AbelianHeights.Dual

open ExplicitAbelianVarieties Matrix

namespace BijectiveConditionDenseRange

variable {g : ℕ}

private def inlInr_145 (g : ℕ) (q : Fin g ⊕ Fin g → ℚ) : ThetaCharacteristics.K.V (Fin g) :=
  (fun i => (q (.inl i) : ℝ), fun i => (q (.inr i) : ℝ))

private theorem matrixIdentity_381 (τ : Matrix (Fin g) (Fin g) ℂ) : mapsToIdentity τ = ThetaCharacteristics.K.mapsToIdentity τ ∘ inlInr_145 g := by
  funext q
  have hc : ∀ v : Fin g → ℚ, (ThetaCharacteristics.K.ofRealIdentity fun i => (v i : ℝ)) = fun i => (v i : ℂ) := fun v => by
    funext i
    simp [ThetaCharacteristics.K.ofRealIdentity]
  simp [Function.comp_def, ThetaCharacteristics.K.mapsToIdentity, inlInr_145, hc, mapsToIdentity, fromCols_mulVec]

private theorem injectiveInlInr_4 : Function.Injective (inlInr_145 g) := by
  intro q q' h
  funext j
  cases j with
  | inl i =>
    have e : ((q (.inl i) : ℚ) : ℝ) = q' (.inl i) := congrFun (congrArg Prod.fst h) i
    exact_mod_cast e
  | inr i =>
    have e : ((q (.inr i) : ℚ) : ℝ) = q' (.inr i) := congrFun (congrArg Prod.snd h) i
    exact_mod_cast e

private theorem denseRangeInlInr : DenseRange (inlInr_145 g) := by
  have e : inlInr_145 g = Homeomorph.sumArrowHomeomorphProdArrow ∘ fun (q : Fin g ⊕ Fin g → ℚ) j => (q j : ℝ) := rfl
  rw [e]
  exact Homeomorph.sumArrowHomeomorphProdArrow.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) Homeomorph.sumArrowHomeomorphProdArrow.continuous

end BijectiveConditionDenseRange

open BijectiveConditionDenseRange in
theorem torInlInr : FilterConditionCondition_27 := by
  intro _ g M hM τ hE hτ
  have T := tor hM hE hτ
  have s : ThetaCharacteristics.K.subringMvPolynomial τ := hτ.1
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  have hper : mapsToIdentity τ = P ∘ inlInr_145 g := by rw [matrixIdentity_381, ← hP]
  refine ⟨T.ne, fun z w => (T.inj z w).trans (addSubgroupIff_10 _), fun σ z => ?_, ?_, ?_, fun c =>
    ⟨differentiableGt s c, lamBoundAlgebraMap g M τ hτ.1 c⟩⟩
  · have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap AlgebraicClosureCarrier ℂ) = algebraMap AlgebraicClosureCarrier ℂ := RingHom.ext fun a => σ.commutes a
    obtain ⟨w, c, hc⟩ := T.nontrivialTensorProduct (y := fun i => σ (expInProof_2 M τ z i)) (fun h => T.ne z (funext fun i =>
      (map_eq_zero_iff σ σ.injective).1 (congrFun h i))) fun p d _ hp => by
        have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap AlgebraicClosureCarrier ℂ) (expInProof_2 M τ z) p
        rw [hcomp, hp z, map_zero] at e
        exact e.symm
    exact ⟨w, c, hc⟩
  · rw [hper]
    exact P.surjective.denseRange.comp denseRangeInlInr P.continuous
  · rw [hper]
    exact P.injective.comp injectiveInlInr_4

end Arithmetic.AbelianHeights.Dual
