module

public import P.DiophantineApplications.RationalDistanceSets.LiftCondition5

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open Polynomial Corollaries.Curves

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma gDvdU {G H : k[X][X]} {t y : K} (ht : Transcendental k t)
    (hG : Irreducible G) (hdegImpl : 0 < G.natDegree)
    (polynomialEval_19 : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0)
    (polynomialEval_20 : H.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : G ∣ H := by
  have hinj : Function.Injective (aeval t : k[X] →ₐ[k] K).toRingHom :=
    transcendental_iff_injective.mp ht
  set f : FractionRing k[X] →+* K := IsFractionRing.lift hinj
  have hf : f.comp (algebraMap k[X] (FractionRing k[X])) =
      (aeval t : k[X] →ₐ[k] K).toRingHom := RingHom.ext (IsFractionRing.lift_algebraMap hinj)
  have hprim := hG.isPrimitive hdegImpl.ne'
  have hirr := (hprim.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing k[X])).mp hG
  refine hprim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing k[X]) ?_
  by_contra hPrimeNatAbs
  obtain ⟨a, b, hab⟩ := hirr.coprime_iff_not_dvd.mpr hPrimeNatAbs
  have := congrArg (eval₂ f y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_map, eval₂_map, hf, polynomialEval_19, polynomialEval_20, eval₂_one] at this
  simp at this

theorem algebraMapEval_2 : IrreducibleNatDegreeCondition := by
  intro k K E _ _ _ _ _ _ _ G t y x h hmodImpl hG hh hdvd
  set ev : k[X][X] →+* E :=
    (algebraMap K E).comp (eval₂RingHom (aeval t : k[X] →ₐ[k] K).toRingHom y) with logHeightLeFinrank
  have hT : ev (C (X - C x)) = algebraMap K E t - algebraMap k E x := by
    simp [logHeightLeFinrank, ← IsScalarTower.algebraMap_apply]
  have hH : ev (h.map C) = aeval (algebraMap K E y) h := by
    rw [aeval_algebraMap_apply]
    simp only [logHeightLeFinrank, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_map,
      aeval_def]
    have hC : (aeval t : k[X] →ₐ[k] K).toRingHom.comp C = algebraMap k K :=
      RingHom.ext fun c => by simp
    rw [hC]
  set A : Subring E := ev.range
  have hI : Ideal.span {(⟨_, C (X - C x), rfl⟩ : A), ⟨_, h.map C, rfl⟩} ≠ ⊤ := by
    intro htop
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (htop ▸ Submodule.mem_top (x := (1 : A)))
    obtain ⟨P, hP⟩ := a.2
    obtain ⟨Q, hQ⟩ := b.2
    have hD : ev (P * C (X - C x) + Q * h.map C - 1) = 0 := by
      have := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
      rw [map_sub, map_add, map_mul, map_mul, hP, hQ, this, map_one, sub_self]
    have mDifferentiableAt : G ∣ P * C (X - C x) + Q * h.map C - 1 :=
      gDvdU hmodImpl.transcendental hG hmodImpl.natDegree_pos hmodImpl.root
        ((map_eq_zero_iff _ (algebraMap K E).injective).mp hD)
    set ψ : k[X][X] →+* AdjoinRoot h :=
      eval₂RingHom ((AdjoinRoot.of h).comp (evalRingHom x)) (AdjoinRoot.root h)
    have hMvPolynomialEqAlgebraMap : ((AdjoinRoot.of h).comp (evalRingHom x)).comp C = AdjoinRoot.of h :=
      RingHom.ext fun c => by simp
    have hPowerSeriesIdentity_11 : ψ G = 0 := by
      rw [coe_eval₂RingHom, ← eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hdvd
    have hSubalgebraIdentity_7 : ψ (h.map C) = 0 := by
      rw [coe_eval₂RingHom, eval₂_map, hMvPolynomialEqAlgebraMap, AdjoinRoot.eval₂_root]
    have hZModIdentity_13 : ψ (C (X - C x)) = 0 := by simp [ψ]
    obtain ⟨R, hR⟩ := mDifferentiableAt
    have hSubalgebraEqRingHom := congrArg ψ hR
    rw [map_mul, hPowerSeriesIdentity_11, zero_mul, map_sub, map_add, map_mul, map_mul, hZModIdentity_13, hSubalgebraIdentity_7, map_one] at hSubalgebraEqRingHom
    have := AdjoinRoot.nontrivial h (natDegree_pos_iff_degree_pos.mp hh).ne'
    simp at hSubalgebraEqRingHom
  obtain ⟨O, hAO, hMatrixGt_3⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hmem : ∀ p : k[X][X], ev p ∈ O := fun p => hAO ⟨p, rfl⟩
  refine ⟨O, fun c => ?_, ?_, ?_, ?_⟩
  · simpa [logHeightLeFinrank, ← IsScalarTower.algebraMap_apply] using hmem (C (C c))
  · simpa [logHeightLeFinrank] using hmem X
  · rw [← hT, ← ValuationSubring.mem_nonunits_iff]
    exact hMatrixGt_3 ⟨_, Ideal.subset_span (Set.mem_insert _ _), rfl⟩
  · rw [← hH, ← ValuationSubring.mem_nonunits_iff]
    exact hMatrixGt_3 ⟨_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩

end Corollaries.RationalDistanceSets
