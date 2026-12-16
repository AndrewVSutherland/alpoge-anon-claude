module
public import P.FaltingsHeightBounds.GoodReduction.IsCompositumAlgebraMapCondition
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.DedekindDomain.Dvr

public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_2

open IsLocalRing

private lemma formallySmoothAlgebraMap {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Q : Ideal R) [Algebra.FormallySmooth R B] :
    Algebra.FormallySmooth (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.2 fun C _ _ J hJImpl g => ?_
  letI : Algebra R C := ((algebraMap (R ⧸ Q) C).comp (Ideal.Quotient.mk Q)).toAlgebra
  haveI : IsScalarTower R (R ⧸ Q) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g' : B →ₐ[R] C ⧸ J :=
    (g.restrictScalars R).comp (Ideal.Quotient.mkₐ R (Q.map (algebraMap R B)))
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.comp_surjective R B J hJImpl g'
  have hkerImpl : ∀ b ∈ Q.map (algebraMap R B), f b = 0 := by
    intro b hb
    refine Submodule.span_induction (hx := hb) ?_ (by simp) (fun x y _ _ hx hy => by
      rw [map_add, hx, hy, add_zero]) (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero])
    rintro _ ⟨q, hq, rfl⟩
    rw [f.commutes]
    change algebraMap (R ⧸ Q) C (Ideal.Quotient.mk Q q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]
  let algebraMapInProof_180 : B ⧸ Q.map (algebraMap R B) →ₐ[R ⧸ Q] C :=
    { Ideal.Quotient.lift _ f.toRingHom hkerImpl with
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        change f (algebraMap R B r) = _
        rw [f.commutes]
        rfl }
  refine ⟨algebraMapInProof_180, AlgHom.ext fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hf b

set_option maxHeartbeats 1000000 in
theorem evalIdentityHaveI : IsDedekindDomainSubalgebraCondition := by
  intro evalIdentity_511 R F _ _ _ _ A Q _ hQ hAevalGtElim hfin hsmImpl evalIdentity_27 hOneLeMul_3
  classical
  haveI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  obtain ⟨M, hM, hQdisj⟩ := Ideal.exists_le_maximal _ hOneLeMul_3
  haveI := hM.isPrime
  obtain ⟨P, hPmin, -⟩ := Ideal.exists_minimalPrimes_le hQdisj
  haveI hPp : P.IsPrime := hPmin.1.1
  have hQP : Q.map (algebraMap R A) ≤ P := hPmin.1.2
  have hcomap : P.comap (algebraMap R A) = Q :=
    (hQ.eq_of_le (Ideal.IsPrime.comap (algebraMap R A)).ne_top
      (Ideal.map_le_iff_le_comap.1 hQP)).symm
  refine ⟨P, hPp, hcomap, ?_⟩
  let B := Localization.AtPrime P
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  haveI : IsDomain B := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  haveI : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_isLocalization P.primeCompl
  haveI : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R A B
  haveI : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
  haveI : Algebra.EssFiniteType R B := Algebra.EssFiniteType.comp R A B
  set I := Q.map (algebraMap R B) with hI
  have hVolumeIdentity_2 : I = (Q.map (algebraMap R A)).map (algebraMap A B) := by
    rw [hI, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hIm : I ≤ maximalIdeal B := by
    rw [hVolumeIdentity_2, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hQP
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal B).ne_top hIm)
  haveI : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  letI : Field (R ⧸ Q) := Ideal.Quotient.field Q
  haveI : Finite (R ⧸ Q) := hfin
  letI : Algebra (R ⧸ Q) (B ⧸ I) := Ideal.Quotient.algebraQuotientMapQuotient
  have hfsImpl : Algebra.FormallySmooth (R ⧸ Q) (B ⧸ I) := formallySmoothAlgebraMap Q
  have uniformPoints : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ I) :=
    (inferInstance : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)))
  have hprime : ∀ p : Ideal (B ⧸ I), p.IsPrime → p.IsMaximal := by
    intro p hp
    let J := p.comap (Ideal.Quotient.mk I)
    have hJA : J.comap (algebraMap A B) = P := by
      refine le_antisymm ?_ (hPmin.2 ⟨Ideal.IsPrime.comap _, ?_⟩ ?_)
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
      · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        intro q hq
        change Ideal.Quotient.mk I (algebraMap R B q) ∈ p
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hq)]
        exact p.zero_mem
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
    have hJImpl : J = maximalIdeal B := by
      rw [← IsLocalization.map_comap P.primeCompl B J]
      change Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) = _
      rw [hJA, Localization.AtPrime.map_eq_maximalIdeal]
    have hpmImpl : p = maximalIdeal (B ⧸ I) := by
      refine le_antisymm (le_maximalIdeal hp.ne_top) fun x hx => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ maximalIdeal B := by
        by_contra h
        exact hx ((notMem_maximalIdeal.1 h).map _)
      rw [← hJImpl] at hb
      exact hb
    rw [hpmImpl]
    exact maximalIdeal.isMaximal _
  haveI : Ring.KrullDimLE 0 (B ⧸ I) := Ring.krullDimLE_zero_iff.2 hprime
  haveI : IsArtinianRing (B ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hfieldImpl : IsField (B ⧸ I) := evalIdentity_511 (R ⧸ Q) (B ⧸ I) uniformPoints hfsImpl
  have hIsMaximalEqIdeal_2 : I.IsMaximal := Ideal.Quotient.maximal_of_isField I hfieldImpl
  have hIeq : I = maximalIdeal B := IsLocalRing.eq_maximalIdeal hIsMaximalEqIdeal_2
  haveI : Q.IsPrime := hQ.isPrime
  let SubmoduleMatrixCondition_4 := Localization.AtPrime Q
  haveI : IsDiscreteValuationRing SubmoduleMatrixCondition_4 :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hAevalGtElim SubmoduleMatrixCondition_4
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible SubmoduleMatrixCondition_4
  have hunit : ∀ y : Q.primeCompl, IsUnit (algebraMap R B y) := by
    rintro ⟨y, hy⟩
    change IsUnit (algebraMap R B y)
    rw [IsScalarTower.algebraMap_apply R A B]
    exact IsLocalization.map_units B (⟨algebraMap R A y, fun h => hy (by rw [← hcomap]; exact h)⟩ :
      P.primeCompl)
  let φ : SubmoduleMatrixCondition_4 →+* B := IsLocalization.lift hunit
  have hφ : φ.comp (algebraMap R SubmoduleMatrixCondition_4) = algebraMap R B := IsLocalization.lift_comp hunit
  have hprinc : (maximalIdeal B).IsPrincipal := by
    refine ⟨⟨φ ϖ, ?_⟩⟩
    rw [← hIeq, hI, ← hφ, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := B)).out 5 2).1 hprinc

end Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_2
