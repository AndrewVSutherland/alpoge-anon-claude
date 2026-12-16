import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap5

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial InjectiveOfLinearIndependentLidTheory
theorem toAlgebraAlgebraMapMap : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → UniformBoundsIsPointCondition := by
  intro _ u N n d E R J _ _ _ _ _ G l S x D hd p Ω R' _ _ _ φ j aMemIntermediateField ⟨h1, h2, h3⟩
  let _ := φ.toAlgebra
  let _ := ((algebraMap Ω R').comp φ).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_ringHom φ.injective
  let j' : R →ₐ[E] R' := ⟨j, h1⟩
  have ld := (u.evalEqSum.1 E Ω R' R j' p.frame.fg aMemIntermediateField ⟨h2, h3⟩).2.1
  have t := top j' p.top h2
  have x1 : (j ∘ x) l = 1 := (congrArg j p.one).trans (map_one j)
  obtain ⟨D', isHomogeneousIdentity, -⟩ := (u.vEqZero Ω R' (t ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _) :) (Fin n) _ (valuationEqOne_4 j' ld p.frame.tb h3)).1
  refine ⟨D', ⟨Function.ne_iff.2 ⟨l, x1.trans_ne one_ne_zero⟩, fun f k hf => ⟨fun s => ?_, fun z => transitionMapImpl j' ld x f z (inrBound (gen (toAffinePoint φ G))) fun g sub q l' => ?_⟩⟩, x1, t, isHomogeneousIdentity⟩
  · obtain ⟨e, he⟩ := s l
    have z : aeval (j ∘ x) (X l ^ e * f) = 0 := (Ideal.span_le (I := RingHom.ker (aeval (j ∘ x) : AddSubmonoidSubmoduleCarrier N Ω →ₐ[Ω] R'))).2 (Set.range_subset_iff.2 fun i =>
      (ev j' x (G i)).trans ((congrArg j' ((p.specIdentity.2 _ d (hd i)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩)).trans (map_zero _))) he
    rwa [map_mul, map_pow, aeval_X, x1, one_pow, one_mul] at z
  · obtain ⟨e, he⟩ := (p.specIdentity.2 g k fun α m => hf (mem_support_iff.1 (sub (mem_support_iff.2 m)))).2 q l'
    have m : map φ (X l' ^ e * g) ∈ gen (toAffinePoint φ G) := (Ideal.span_le (I := (gen (toAffinePoint φ G)).comap (map φ))).2
      (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨i, rfl⟩) he
    rw [map_mul, map_pow, map_X] at m
    exact ⟨e, m⟩
end ProjectiveVarieties
