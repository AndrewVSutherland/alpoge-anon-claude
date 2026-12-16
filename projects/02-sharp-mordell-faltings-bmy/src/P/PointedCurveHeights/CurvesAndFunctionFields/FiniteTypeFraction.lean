import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace finiteTypeFraction

open Polynomial IsLocalRing

variable {k A : Type} [Field k] [PerfectField k] [CommRing A] [Algebra k A]
  [IsDedekindDomain A] [Algebra.FiniteType k A]

omit [PerfectField k] [IsDedekindDomain A] in
lemma residueFieldInProof_4 (m : Ideal A) [m.IsMaximal] : Module.Finite k m.ResidueField := by
  have : Algebra.FiniteType k m.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k A m.ResidueField)
      (Ideal.algebraMap_residueField_surjective m)
  exact finite_of_finite_type_of_isJacobsonRing k _

lemma maximalIdealEqIdeal_5 {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    maximalIdeal R = Ideal.span {x} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq] at hx hx2 ⊢
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  by_cases ha : IsUnit a
  · exact (Ideal.span_singleton_mul_left_unit ha ϖ).symm
  · exfalso
    apply hx2
    rw [pow_two]
    refine Ideal.mul_mem_mul ?_ (Ideal.mem_span_singleton_self ϖ)
    rw [← hϖ.maximalIdeal_eq]
    exact (IsLocalRing.mem_maximalIdeal a).mpr ha

lemma isSmoothAt_2 (m : Ideal A) [m.IsMaximal] (hbot : m = ⊥) :
    Algebra.IsSmoothAt k m := by
  have hf : IsField A := Ring.isField_iff_maximal_bot.mpr (hbot ▸ ‹m.IsMaximal›)
  let := hf.toField
  have : Module.Finite k A := finite_of_finite_type_of_isJacobsonRing k A
  have : Algebra.IsSeparable k A := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale k A := Algebra.FormallyEtale.of_isSeparable k A
  infer_instance

lemma isSmoothAt (m : Ideal A) [hm : m.IsMaximal] (hbot : m ≠ ⊥) : Algebra.IsSmoothAt k m := by
  classical
  set matrixInProof_19 := Localization.AtPrime m
  set κ := m.ResidueField
  have : IsDiscreteValuationRing matrixInProof_19 :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hbot matrixInProof_19
  have hmax : m.map (algebraMap A matrixInProof_19) = maximalIdeal matrixInProof_19 := Localization.AtPrime.map_eq_maximalIdeal
  have hmem : ∀ x ∈ m, algebraMap A matrixInProof_19 x ∈ maximalIdeal matrixInProof_19 := fun x hx =>
    hmax ▸ Ideal.mem_map_of_mem _ hx
  obtain ⟨π, hIsLocalRingIdentity_2, hπ⟩ : ∃ π ∈ m, algebraMap A matrixInProof_19 π ∉ maximalIdeal matrixInProof_19 ^ 2 := by
    by_contra! H
    have hle : maximalIdeal matrixInProof_19 ≤ maximalIdeal matrixInProof_19 ^ 2 := by
      conv_lhs => rw [← hmax]
      rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => H x hx
    have hnfImpl : ¬ IsField matrixInProof_19 := fun h =>
      IsDiscreteValuationRing.not_a_field matrixInProof_19 (IsLocalRing.isField_iff_maximalIdeal_eq.mp h)
    exact ((IsLocalRing.maximalIdeal_sq_lt_maximalIdeal matrixInProof_19).mpr hnfImpl).not_ge hle
  have : Module.Finite k κ := residueFieldInProof_4 m
  have : Algebra.IsSeparable k κ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k κ
  obtain ⟨a, ha⟩ := Ideal.algebraMap_residueField_surjective m α
  set h := minpoly k α
  have hsep : h.Separable := Algebra.IsSeparable.isSeparable k α
  have oneLeExpExp : aeval α h = 0 := minpoly.aeval k α
  have hres : ∀ (x : A) (f : k[X]), algebraMap A κ (aeval x f) = aeval (algebraMap A κ x) f :=
    fun x f => (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k A κ) x f).symm
  have hkerImpl : ∀ x : A, algebraMap A κ x = 0 ↔ x ∈ m := fun x => by
    rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  obtain ⟨z, hPowEqAeval_2, hz⟩ : ∃ z : A, algebraMap A κ z = α ∧
      algebraMap A matrixInProof_19 (aeval z h) ∉ maximalIdeal matrixInProof_19 ^ 2 := by
    by_cases ha2Impl : algebraMap A matrixInProof_19 (aeval a h) ∈ maximalIdeal matrixInProof_19 ^ 2
    · refine ⟨a + π, ?_, ?_⟩
      · rw [map_add, ha, (hkerImpl π).mpr hIsLocalRingIdentity_2, add_zero]
      · intro hc
        set g : A →ₐ[k] matrixInProof_19 ⧸ maximalIdeal matrixInProof_19 ^ 2 :=
          (Ideal.Quotient.mkₐ k (maximalIdeal matrixInProof_19 ^ 2)).comp (IsScalarTower.toAlgHom k A matrixInProof_19)
        have hg : ∀ x, g x = 0 ↔ algebraMap A matrixInProof_19 x ∈ maximalIdeal matrixInProof_19 ^ 2 := fun x =>
          Ideal.Quotient.eq_zero_iff_mem
        have e2 : g π ^ 2 = 0 := by
          rw [← map_pow, hg, map_pow]
          exact Ideal.pow_mem_pow (hmem π hIsLocalRingIdentity_2) 2
        have key := Polynomial.aeval_add_of_sq_eq_zero h (g a) (g π) e2
        rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ← map_add,
          Polynomial.aeval_algHom_apply, (hg _).mpr hc, (hg _).mpr ha2Impl, zero_add,
          ← map_mul, eq_comm, hg, map_mul] at key
        have hu : IsUnit (algebraMap A matrixInProof_19 (aeval a (derivative h))) := by
          rw [IsLocalization.AtPrime.isUnit_to_map_iff matrixInProof_19 m]
          intro hmemImpl
          apply hsep.aeval_derivative_ne_zero oneLeExpExp
          rw [← ha, ← hres]
          exact (hkerImpl _).mpr hmemImpl
        exact hπ ((Ideal.unit_mul_mem_iff_mem _ hu).mp key)
    · exact ⟨a, ha, ha2Impl⟩
  have hzeroImpl : aeval z h ∈ m := (hkerImpl _).mp (by rw [hres, hPowEqAeval_2, oneLeExpExp])
  have hz0Impl : aeval z h ≠ 0 := fun h0 => hz (by rw [h0, map_zero]; exact zero_mem _)
  let : Algebra k[X] A := (aeval z).toRingHom.toAlgebra
  have halg : ∀ f, algebraMap k[X] A f = aeval z f := fun _ => rfl
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun c => by
    rw [halg, Polynomial.algebraMap_apply, Polynomial.aeval_C]
    rfl
  have : IsScalarTower k k[X] matrixInProof_19 := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A matrixInProof_19, IsScalarTower.algebraMap_apply k k[X] A,
      ← IsScalarTower.algebraMap_apply k[X] A matrixInProof_19]
  set p := m.under k[X]
  have hp : p = Ideal.span {h} := by
    ext f
    change algebraMap k[X] A f ∈ m ↔ _
    rw [halg, ← hkerImpl, hres, hPowEqAeval_2, ← RingHom.mem_ker]
    exact SetLike.ext_iff.mp (minpoly.ker_aeval_eq_span_minpoly k α) f
  have hinj : Function.Injective (algebraMap k[X] A) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hJImpl
    have hJLeIsLocalRing := (RingHom.ker_isPrime (algebraMap k[X] A)).isMaximal hJImpl
    have hIdealEqBy_2 : RingHom.ker (algebraMap k[X] A) ≤ p := fun f hf => by
      change algebraMap k[X] A f ∈ m
      rw [RingHom.mem_ker.mp hf]
      exact zero_mem _
    have hptImpl : p ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
    have hEvalDistinct : h ∈ p := hp ▸ Ideal.subset_span rfl
    rw [← hJLeIsLocalRing.eq_of_le hptImpl hIdealEqBy_2, RingHom.mem_ker, halg] at hEvalDistinct
    exact hz0Impl hEvalDistinct
  have : Module.IsTorsionFree k[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Algebra.FiniteType k[X] A := .of_restrictScalars_finiteType k k[X] A
  have : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let := Localization.AtPrime.algebraOfLiesOver p m
  have : Algebra.IsUnramifiedAt k[X] m := by
    rw [Algebra.isUnramifiedAt_iff_map_eq k[X] p m]
    refine ⟨?_, ?_⟩
    · exact Algebra.isSeparable_tower_top_of_isSeparable k p.ResidueField κ
    · rw [hp, Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply k[X] A matrixInProof_19, halg]
      exact (maximalIdealEqIdeal_5 (hmem _ hzeroImpl) hz).symm
  have : Algebra.IsEtaleAt k[X] m := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat m
  have : Algebra.FormallySmooth k[X] matrixInProof_19 := inferInstance
  exact Algebra.FormallySmooth.comp k k[X] matrixInProof_19

lemma algebraMapLocalization : Algebra.Smooth k A := by
  have : Algebra.FinitePresentation k A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨?_, inferInstance⟩
  rw [← Algebra.smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro q
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.2.ne_top
  have : Algebra.IsSmoothAt k m := by
    by_cases hb : m = ⊥
    · exact isSmoothAt_2 m hb
    · exact isSmoothAt m hb
  obtain ⟨f, hf, hsmImpl⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k m
  exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hsmImpl) (fun h => hf (hqm h))

omit [PerfectField k] [Algebra.FiniteType k A] in
lemma rankEqOne {K : Type} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    [IsFractionRing A K] (hK : Module.rank K Ω[K⁄k] = 1) (s : A) (hs : s ≠ 0)
    [Algebra.IsStandardSmooth k (Localization.Away s)] :
    Module.rank (Localization.Away s) Ω[Localization.Away s⁄k] = 1 := by
  set B := Localization.Away s
  have hu : IsUnit (algebraMap A K s) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs)
  let : Algebra B K := (IsLocalization.Away.lift s hu).toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq s hu x).symm
  have : IsScalarTower k B K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A K, IsScalarTower.algebraMap_apply k A B,
      ← IsScalarTower.algebraMap_apply A B K]
  have : IsFractionRing B K := IsFractionRing.isFractionRing_of_isLocalization
    (Submonoid.powers s) B K (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  have : Algebra.FormallyEtale B K := .of_isLocalization (nonZeroDivisors B)
  rw [← (KaehlerDifferential.isBaseChange_of_formallyEtale k B K).rank_eq, hK]

end finiteTypeFraction

theorem finiteTypeFraction : ArithmeticConditionCondition_93 := by
  intro hsep _ _ k K _ _ _ _ honeImpl A hA
  have := hA.isDedekindDomainInProof
  have := hA.finiteType
  have := hA.fraction
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := hsep k K honeImpl
  have hK : Module.rank K Ω[K⁄k] = 1 := by
    rw [← (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (KaehlerDifferential.D k K t))
      (hbij t ht)).rank_eq, Module.rank_self]
  have hsmImpl : Algebra.Smooth k A := finiteTypeFraction.algebraMapLocalization
  refine ⟨hsmImpl, ?_⟩
  obtain ⟨S, hS, hstdImpl⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k A
  refine ⟨S \ {0}, by rwa [Ideal.span_sdiff_singleton_zero], fun x hx => ?_⟩
  dsimp only
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have := hstdImpl x hx.1
  have hx0 : x ≠ 0 := hx.2
  have : Nontrivial (Localization.Away x) := (IsLocalization.injective (Localization.Away x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)).nontrivial
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
  exact finiteTypeFraction.rankEqOne hK x hx0

end Arithmetic.SmoothCurve
