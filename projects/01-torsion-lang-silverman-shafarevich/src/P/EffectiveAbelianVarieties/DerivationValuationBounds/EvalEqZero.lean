module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.DualEqOfEqOnOfFieldClosureEqTopTheory
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces

private theorem bEqC_4 {K L F Ω : Type} [Field K] [Field L] [Algebra K L] [Field F] [Field Ω] [Algebra AlgebraicClosureCarrier F]
    [Algebra AlgebraicClosureCarrier Ω] {a : K →+* AlgebraicClosureCarrier} {ψ : L →+* F} (h : IsCompositumAlgebraMapCondition a ψ) {b c : F →ₐ[AlgebraicClosureCarrier] Ω}
    (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

attribute [local irreducible] AdditiveToMulCondition AbelianVariety.pointsInProof in
theorem evalEqZero (k : DualDualConditionExpansionData) {K : GroundImpl} [NumberField K] {A : AbelianVariety K} {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F]
    {ψ : A.functionField →+* F} {g : ℕ} {φ : F} {x : Fin g → F} (hψ : IsCompositumAlgebraMapCondition (algebraMap K AlgebraicClosureCarrier) ψ)
    (r : RelIndexCondition φ x) (h : PointsAlgebraMapCondition A (algebraMap K AlgebraicClosureCarrier) ψ g) :
    ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra AlgebraicClosureCarrier Φ) (i₁ i₂ μ : F →ₐ[AlgebraicClosureCarrier] Φ)
      (P Q : A.points ((algebraMap AlgebraicClosureCarrier Φ).comp (algebraMap K AlgebraicClosureCarrier))), IsCompositumAlgebraMapCondition_2 i₁ i₂ ∧
      AdditiveToMulCondition P ((i₁ : F →+* Φ).comp ψ) ∧ AdditiveToMulCondition Q ((i₂ : F →+* Φ).comp ψ) ∧
      AdditiveToMulCondition (P + Q) ((μ : F →+* Φ).comp ψ) ∧
      (arithmeticAbelianHeights_29 μ i₂ φ x = arithmeticAbelianHeights_29 i₁ i₂ φ x ∨ arithmeticAbelianHeights_29 μ i₂ φ x = -arithmeticAbelianHeights_29 i₁ i₂ φ x) := by
  obtain ⟨⟨Φ, _, _, i₁, i₂, μ, P, Q, φ', x', p, d, h₁, h₂, h₃, hEqInProof_40⟩, ι, R, r₁, r₂⟩ := h
  have up : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (b : F →ₐ[AlgebraicClosureCarrier] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap AlgebraicClosureCarrier Ω).comp (algebraMap K AlgebraicClosureCarrier) := fun b => by
    rw [RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] (l : Ω →ₐ[AlgebraicClosureCarrier] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap AlgebraicClosureCarrier Ω).comp (algebraMap K AlgebraicClosureCarrier)) =
        (algebraMap AlgebraicClosureCarrier Ω').comp (algebraMap K AlgebraicClosureCarrier) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt hptImpl uniq using fun (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (b : F →ₐ[AlgebraicClosureCarrier] Ω) =>
    (k.freeRingFilterCondition K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] (l : Ω →ₐ[AlgebraicClosureCarrier] Ω')
      (b : F →ₐ[AlgebraicClosureCarrier] Ω), A.pointsInProof (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((k.freeRingFilterCondition K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (hptImpl _ b))
  let G : PointsImpl F := ⟨fun Ω _ _ => .of (A.points ((algebraMap AlgebraicClosureCarrier Ω).comp (algebraMap K AlgebraicClosureCarrier))),
    fun l => A.pointsInProof _ (base l), fun b => pt _ b,
    fun b c e => bEqC_4 hψ (((k.freeRingFilterCondition K _ A _).2.1 _ _ (hptImpl _ c)).2 _ (by have := hptImpl _ b; rwa [e] at this)),
    map, fun {Ω} _ _ b c uniqInProof_6 => by
      obtain ⟨l, rfl, rfl⟩ := ((k.hcoeffHderivFreeRing F F).2 Ω b c).2.2 Φ i₁ i₂ p uniqInProof_6
      refine ⟨l.comp μ, ?_, fun n y hy => ?_⟩
      · change pt Ω _ = pt Ω _ + pt Ω _
        rw [← map, ← map, ← map, ← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃, map_add]
      · let _ := (i₂ : F →+* Φ).toAlgebra
        let _ := (l.comp i₂ : F →+* Ω).toAlgebra
        exact (d n y hy).map' (⟨(l : Φ →+* Ω), fun _ => rfl⟩ : Φ →ₐ[F] Ω).toLinearMap
          (LinearMap.ker_eq_bot.2 l.injective),
    ι, by
      change pt F _ = -pt F _
      rw [← uniq _ _ _ r₂, ← uniq _ (AlgHom.id _ _) _ r₁]⟩
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨s, -⟩ := (k.dualInProof_11 K (algebraMap K AlgebraicClosureCarrier)).1 w
  refine ⟨Φ, _, _, i₁, i₂, μ, P, Q, p, h₁, h₂, h₃, (k.evalIdentity_25 F G s g φ x Φ i₁ i₂ φ' x' r p hEqInProof_40).2.2 Φ i₁ i₂ μ p ?_⟩
  change pt Φ μ = pt Φ i₁ + pt Φ i₂
  rw [← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃]

end Arithmetic.AbelianHeights.RelativeForm.DualEqOfEqOnOfFieldClosureEqTopTheory
