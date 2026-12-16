import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.FieldOfModuli.Derivation
import P.CurvesOverFunctionFields.FieldOfModuli.Transcendental

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open Arithmetic.FunctionFieldCurves CoeRingHomHyperfilterTheory IntermediateField

theorem algebraMapIsAlgebraicAlgebraMap_2 : ArithmeticSubringConditionCondition_8 := by
  intro L Ω F _ _ _ _ hC hg σ hσ
  choose τ hτ using hσ
  obtain ⟨x, hx, -⟩ := hC.heightOneSpectrumEqAsIdeal
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.frameCondition Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have : FiniteDimensional Ω (X.R 3 0) := L.ratFunc_5 Ω F _
  let b := Module.finBasis Ω (X.R 3 0)
  have hrep : ∀ v ∈ X.R 3 0, ∃ c : Fin (Module.finrank Ω (X.R 3 0)) → Ω,
      v = ∑ k, algebraMap Ω F (c k) * (b k : F) := by
    intro v hvImpl
    refine ⟨b.repr ⟨v, hvImpl⟩, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨v, hvImpl⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def] at this
    exact this.symm
  have hτi : ∀ n c, (τ n).symm (algebraMap Ω F c) = algebraMap Ω F ((σ n).symm c) := fun n c => by
    apply (τ n).injective
    simp [hτ]
  have triImpl := fun n => powDistinct_11 L X (σ n).toRingEquiv (τ n) (hτ n)
  have mulIdentityCard := fun n => powDistinct_11 L X (σ n).toRingEquiv.symm (τ n).symm (hτi n)
  have infinitePlaceInProof_41 : ∀ (ρ : F ≃+* F) (d q q' : F), d ≠ 0 → q' ≠ 0 →
      ρ (q / q') = (ρ q * d ^ 3) / (ρ q' * d ^ 3) := fun ρ d q q' hd hq' => by
    rw [map_div₀, mul_div_mul_right _ _ (pow_ne_zero 3 hd)]
  have hT := L.ratFunc_37 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  let ρ : GermHyperfilterCarrier Ω →+* GermHyperfilterCarrier F := toFunGerm fun _ => algebraMap Ω F
  let : Algebra (GermHyperfilterCarrier Ω) (AlgebraicClosure (GermHyperfilterCarrier F)) :=
    ((algebraMap (GermHyperfilterCarrier F) (AlgebraicClosure (GermHyperfilterCarrier F))).comp ρ).toAlgebra
  let lift : AlgebraicClosure (GermHyperfilterCarrier Ω) →ₐ[GermHyperfilterCarrier Ω] AlgebraicClosure (GermHyperfilterCarrier F) := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (GermHyperfilterCarrier Ω)) (AlgebraicClosure (GermHyperfilterCarrier F)) := lift.toRingHom.toAlgebra
  have : IsScalarTower (GermHyperfilterCarrier Ω) (AlgebraicClosure (GermHyperfilterCarrier Ω)) (AlgebraicClosure (GermHyperfilterCarrier F)) :=
    IsScalarTower.of_algebraMap_eq fun a => (lift.commutes a).symm
  let κ : GermHyperfilterCarrier Ω →+* AlgebraicClosure (GermHyperfilterCarrier Ω) := algebraMap _ _
  let G : GermHyperfilterCarrier F →+* AlgebraicClosure (GermHyperfilterCarrier F) := algebraMap _ _
  have hG : ∀ w, G (toFunGerm (fun _ => algebraMap Ω F) w) =
      algebraMap (AlgebraicClosure (GermHyperfilterCarrier Ω)) (AlgebraicClosure (GermHyperfilterCarrier F)) (κ w) :=
    fun w => (lift.commutes w).symm
  let castRingHomIdentity_4 : F →+* AlgebraicClosure (GermHyperfilterCarrier F) := G.comp (wittVector_3 F)
  let algebraicClosureToRingHom : F →+* AlgebraicClosure (GermHyperfilterCarrier F) := G.comp ((toFunGerm fun n => (τ n).toRingHom).comp (wittVector_3 F))
  have hJLeK : ∀ f, castRingHomIdentity_4 f = G ((fun _ => f : ℕ → F) : GermHyperfilterCarrier F) := fun f => rfl
  have hAlgebraicClosure_3 : ∀ f, algebraicClosureToRingHom f = G ((fun n => τ n f : ℕ → F) : GermHyperfilterCarrier F) := fun f => rfl
  set S := adjoin (AlgebraicClosure (GermHyperfilterCarrier Ω)) (Set.range castRingHomIdentity_4) with hS
  set S' := adjoin (AlgebraicClosure (GermHyperfilterCarrier Ω)) (Set.range algebraicClosureToRingHom) with hS'
  have hByIdentity_369 : ∀ f, algebraicClosureToRingHom f ∈ S := by
    refine mMembership_3 _ hT algebraicClosureToRingHom S (fun c => ?_) ?_
    · rw [hAlgebraicClosure_3]
      have e1 : (fun n => τ n (algebraMap Ω F c) : ℕ → F) =
          fun n => algebraMap Ω F (σ n c) := funext fun n => hτ n c
      rw [e1, ← arithmeticSubringConditionGt, hG]
      exact S.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', hCastPosIdentity_2, rfl⟩
      have e1 : (fun n => τ n (q / q') : ℕ → F) = fun n =>
          (τ n q * X.D (τ n X.x) ^ 3) / (τ n q' * X.D (τ n X.x) ^ 3) :=
        funext fun n => infinitePlaceInProof_41 (τ n) _ q q' (triImpl n).1 hCastPosIdentity_2
      rw [hAlgebraicClosure_3, e1, arithmeticSubringConditionGt_2, map_div₀]
      have hb : ∀ k, G ((fun _ => RingHom.id F (b k : F)) : ℕ → F) ∈ S :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S.div_mem
        (presheafMemIsLocalRing (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((triImpl n).2 q hq))
        (presheafMemIsLocalRing (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((triImpl n).2 q' hq'))
  have hByIdentity_551 : ∀ f, castRingHomIdentity_4 f ∈ S' := by
    refine mMembership_3 _ hT castRingHomIdentity_4 S' (fun c => ?_) ?_
    · have h1 := hG ((fun _ => c : ℕ → Ω) : GermHyperfilterCarrier Ω)
      rw [arithmeticSubringConditionGt] at h1
      rw [hJLeK, h1]
      exact S'.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', hCastPosIdentity_2, rfl⟩
      have e1 : (fun _ => q / q' : ℕ → F) = fun n =>
          τ n ((τ n).symm q * X.D ((τ n).symm X.x) ^ 3) /
            τ n ((τ n).symm q' * X.D ((τ n).symm X.x) ^ 3) := by
        funext n
        rw [← map_div₀, ← infinitePlaceInProof_41 (τ n).symm _ q q' (mulIdentityCard n).1 hCastPosIdentity_2, RingEquiv.apply_symm_apply]
      rw [hJLeK, e1, arithmeticSubringConditionGt_2, map_div₀]
      have hb : ∀ k, G ((fun n => (τ n).toRingHom (b k : F)) : ℕ → F) ∈ S' :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S'.div_mem
        (presheafMemIsLocalRing (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((mulIdentityCard n).2 q hq))
        (presheafMemIsLocalRing (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((mulIdentityCard n).2 q' hq'))
  have extInProof_4 : S' = S := le_antisymm
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact hByIdentity_369 f))
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact hByIdentity_551 f))
  let j : F →+* S := castRingHomIdentity_4.codRestrict S fun f => subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* S := algebraicClosureToRingHom.codRestrict S hByIdentity_369
  let algebraMapIdentity_147 : Algebra ℂ (AlgebraicClosure (GermHyperfilterCarrier Ω)) :=
    (κ.comp ((wittVector_3 Ω).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] AlgebraicClosure (GermHyperfilterCarrier Ω) :=
    { toRingHom := κ.comp (wittVector_3 Ω), commutes' := fun c => rfl }
  let e : Ω →ₐ[ℂ] AlgebraicClosure (GermHyperfilterCarrier Ω) :=
    { toRingHom := κ.comp ((toFunGerm fun n => (σ n).toRingEquiv.toRingHom).comp (wittVector_3 Ω))
      commutes' := fun c => by
        show κ ((fun n => σ n (algebraMap ℂ Ω c) : ℕ → Ω) : GermHyperfilterCarrier Ω) =
          κ ((fun _ => algebraMap ℂ Ω c : ℕ → Ω) : GermHyperfilterCarrier Ω)
        simp only [AlgEquiv.commutes] }
  have htrImpl : ∀ t : ℕ → F, (∀ n, Transcendental Ω (t n)) →
      Transcendental (AlgebraicClosure (GermHyperfilterCarrier Ω)) (G (t : GermHyperfilterCarrier F)) := fun t ht =>
    (Algebra.IsAlgebraic.transcendental_iff (GermHyperfilterCarrier Ω) (AlgebraicClosure (GermHyperfilterCarrier Ω))).mp
      (transcendentalInProof_23 G rfl t ht)
  refine ⟨AlgebraicClosure (GermHyperfilterCarrier Ω), S, inferInstance, inferInstance, algebraMapIdentity_147, inferInstance,
    inferInstance, i, e, j, j', ⟨fun a => Subtype.ext (hG (wittVector_3 Ω a)), intermediateFieldEqTop_6 S j rfl,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp (htrImpl _ fun _ => hx)⟩⟩,
    ⟨fun a => Subtype.ext ?_, intermediateFieldEqTop_6 S j' extInProof_4,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp
        (htrImpl _ fun n => transcendentalInProof_17 (σ n).toRingEquiv (τ n) (hτ n) hx)⟩⟩, ?_⟩
  · show algebraicClosureToRingHom (algebraMap Ω F a) = _
    rw [hAlgebraicClosure_3, show (fun n => τ n (algebraMap Ω F a) : ℕ → F) = fun n => algebraMap Ω F (σ n a)
      from funext fun n => hτ n a]
    exact hG ((fun n => σ n a : ℕ → Ω) : GermHyperfilterCarrier Ω)
  · intro μ μ' h
    exact infiniteIdentity (a := fun n => σ n μ) (b := fun _ => μ') (κ.injective h)

end Arithmetic.FunctionFieldCurves.FieldOfModuli
