module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SmoothPlaceValuations.HcommUnionComm
public import P.FaltingsHeightBounds.SmoothPlaceValuations.MapPtTop

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal
open IntermediateField
open RelIndexCondition_5 (tensorProductProductMap injectiveInProof_101 yEqFinsupp)
open scoped TensorProduct

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier Ω]
  {a : F →ₐ[AlgebraicClosureCarrier] Ω} {b : E →ₐ[AlgebraicClosureCarrier] Ω}

private theorem adjoinIff_6 : IsCompositumAlgebraMapCondition_2 a b ↔ LetIToAlgebraCondition a b ∧ adjoin AlgebraicClosureCarrier (Set.range a ∪ Set.range b) = ⊤ := by
  have e : (algebraMap AlgebraicClosureCarrier F).toAlgebra = ‹Algebra AlgebraicClosureCarrier F› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [IsCompositumAlgebraMapCondition_2, IsCompositum, and_iff_right (a.comp_algebraMap.trans b.comp_algebraMap.symm), e]
  refine and_congr .rfl ?_
  rw [← toSubfield_inj, adjoin_toSubfield, Set.union_eq_self_of_subset_left (s := Set.range (algebraMap AlgebraicClosureCarrier Ω))
    (by rintro _ ⟨c, rfl⟩; exact .inl ⟨_, a.commutes c⟩), Set.union_comm]
  rfl

private theorem existsIntermediateField (h : LetIToAlgebraCondition a b) : ∃ (L : IntermediateField AlgebraicClosureCarrier Ω) (a' : F →ₐ[AlgebraicClosureCarrier] L)
    (b' : E →ₐ[AlgebraicClosureCarrier] L), IsCompositumAlgebraMapCondition_2 a' b' ∧ L.val.comp a' = a ∧ L.val.comp b' = b := by
  let L := adjoin AlgebraicClosureCarrier (Set.range a ∪ Set.range b)
  refine ⟨L, a.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩),
    b.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩), adjoinIff_6.2 ⟨.keyMvPolynomial L.val h, ?_⟩, rfl, rfl⟩
  apply lift_injective
  rw [lift_adjoin, lift_top, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

private theorem subsetAdjoinIdentity [IsAlgClosed Ω] {g : ℕ} {T : Fin g → F} {t : Fin g → Ω} (hT : BijectiveOfRealCondition AlgebraicClosureCarrier T)
    (ht : AlgebraicIndependent AlgebraicClosureCarrier t) : ∃ a : F →ₐ[AlgebraicClosureCarrier] Ω, a ∘ T = t := by
  let P := MvPolynomial (Fin g) AlgebraicClosureCarrier
  let _ : Algebra P F := (MvPolynomial.aeval T : P →ₐ[AlgebraicClosureCarrier] F).toRingHom.toAlgebra
  let _ : Algebra P Ω := (MvPolynomial.aeval t : P →ₐ[AlgebraicClosureCarrier] Ω).toRingHom.toAlgebra
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have : FaithfulSMul P Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  have := hT.2
  have : Algebra.IsAlgebraic P F :=
    have := isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range T)) F)
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (hT.1.aevalEquiv : P →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range T))
      (RingHom.id F) hT.1.aevalEquiv.surjective Function.injective_id (RingHom.ext fun _ => rfl)
  let l : F →ₐ[P] Ω := IsAlgClosed.lift
  have key : ∀ p : P, l (MvPolynomial.aeval T p) = MvPolynomial.aeval t p := l.commutes
  exact ⟨⟨l, fun c => by simpa [P] using key (MvPolynomial.C c)⟩, funext fun i => by simpa [P] using key (.X i)⟩

public theorem adjoinIffFractionRing : ArithmeticAbelianHeightsCondition_317 := by
  intro _ hD F E _ _ _ _
  refine ⟨fun g T hT => ?_, fun Ω _ _ a b => ⟨fun h => ?_, adjoinIff_6, fun Φ _ _ i₁ i₂ p h => ?_⟩⟩
  · let R := FractionRing (MvPolynomial (Fin g) E)
    let Ω := AlgebraicClosure R
    have ind := ((MvPolynomial.algebraicIndependent_X (Fin g) E).map' (f := IsScalarTower.toAlgHom E _ R)
      (IsFractionRing.injective _ R)).map' (f := IsScalarTower.toAlgHom E R Ω) (algebraMap R Ω).injective
    obtain ⟨a, tMembership⟩ := subsetAdjoinIdentity hT (ind.restrictScalars (algebraMap AlgebraicClosureCarrier E).injective)
    have := hT.2
    obtain ⟨L, a', b', p, -⟩ := existsIntermediateField (a := a) (b := IsScalarTower.toAlgHom AlgebraicClosureCarrier E Ω)
      (valueEqZero_327.2 fun n x hx y e => Fintype.linearIndependent_iff.1
        (hD AlgebraicClosureCarrier F E Ω a g T inferInstance (tMembership ▸ ind) n x hx) y (by simpa [Algebra.smul_def] using e))
    exact ⟨L, _, _, a', b', p⟩
  · obtain ⟨L, a, b, p, rfl, rfl⟩ := existsIntermediateField h
    exact valueEqZero_327.2 fun n x hx y e => valueEqZero_327.1
      (adjoinIff_6.1 (ValuationCondition_6.hcommUnionComm _ _ _ _ _ _ _ _ p)).1 n x hx y (L.val.injective (by simpa using e))
  · obtain ⟨L, a, b, p', rfl, rfl⟩ := existsIntermediateField h
    have hμ := injectiveInProof_101 i₁ i₂ p
    let _ : Algebra (F ⊗[AlgebraicClosureCarrier] E) Φ := (tensorProductProductMap i₁ i₂).toRingHom.toAlgebra
    have : IsScalarTower AlgebraicClosureCarrier (F ⊗[AlgebraicClosureCarrier] E) Φ := .of_algebraMap_eq fun c => ((tensorProductProductMap i₁ i₂).commutes c).symm
    have : IsDomain (F ⊗[AlgebraicClosureCarrier] E) := hμ.isDomain (tensorProductProductMap i₁ i₂).toRingHom
    have : FaithfulSMul (F ⊗[AlgebraicClosureCarrier] E) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
    have : IsFractionRing (F ⊗[AlgebraicClosureCarrier] E) Φ := .of_field (R := _) (K := Φ) (yEqFinsupp i₁ i₂ p)
    have key : ∀ t, IsFractionRing.liftAlgHom (K := Φ) (injectiveInProof_101 a b p') (tensorProductProductMap i₁ i₂ t) = tensorProductProductMap a b t :=
      fun t => IsFractionRing.lift_algebraMap (injectiveInProof_101 a b p') t
    exact ⟨L.val.comp (IsFractionRing.liftAlgHom (injectiveInProof_101 a b p')),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (x ⊗ₜ 1)),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (1 ⊗ₜ x))⟩

end Arithmetic.AbelianHeights.SmoothPlaces
