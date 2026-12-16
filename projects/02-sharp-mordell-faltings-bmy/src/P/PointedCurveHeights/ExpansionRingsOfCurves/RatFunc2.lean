import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood


namespace wordsKey
open MilnorWood.Field Polynomial IntermediateField Module
open scoped LaurentSeries

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem algebraMapEqZero_4 (j : K →ₐ[F] F⸨X⸩) (c : F) : (j (algebraMap F K c)).order = 0 := by
  rw [AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.order_C

theorem andEq {g₁ g₂ : ℕ} (h₁ : AlgebraMapRangeCondition F K g₁) (h₂ : AlgebraMapRangeCondition F K g₂) : g₁ = g₂ := by
  obtain ⟨φ, hφ⟩ := h₁.1
  obtain ⟨m, hm₁, hm₂⟩ := ((h₁.2 φ hφ).2.2.and (h₂.2 φ hφ).2.2).exists
  omega

theorem transcendentalInProof_14 {g : ℕ} (hK : AlgebraMapRangeCondition F K g) (j : K →ₐ[F] F⸨X⸩) {u : K}
    (hu : (j u).order < 0) : Transcendental F u := by
  refine (hK.2 u ?_).1
  rintro ⟨c, rfl⟩
  rw [algebraMapEqZero_4] at hu
  exact lt_irrefl _ hu

theorem fMembership_59 [PerfectField F] (hO : SubringIsDedekindDomainCondition) (hS : TranscendentalElimConditionCondition)
    (hK : TranscendentalFiniteDimensional F K) (j : K →ₐ[F] F⸨X⸩) {u : K} (hut : Transcendental F u)
    (hu : (j u).order < 0) {f : K} (hf : ValuationSubringAlgebraMapCondition j f) : f ∈ existsCharZeroIsAlgClosed_2 F u := by
  obtain ⟨hcov, hW, -⟩ := hS F K hK u hut
  refine (hO K (existsCharZeroIsAlgClosed_2 F u).toSubring hcov.1.isDedekindDomainInProof hcov.1.fraction).1 _ le_rfl f ?_
  intro W hW'
  have hoverImpl : Over F W := fun c => hW' (Subalgebra.algebraMap_mem _ c)
  exact hf W hoverImpl ⟨u, (hW W hoverImpl).1 hW', hu⟩

theorem isDedekindDomainNeIsIntegral [PerfectField F] (b : IndependentGeneratorDimensionData) (monicInProof_37 : PerfectFieldTranscendentalCondition) (logHeightInProof_9 : IsFunctionFieldImpl F K)
    {g : ℕ} (hg : AlgebraMapRangeCondition F K g) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {u : K}
    (hu : F⟮u⟯ = ⊤) (ho : (j u).order < 0) : AlgebraMapRangeCondition F K 0 ∧
      ∃ e : F[X] ≃ₐ[F] regularOff j, ∀ p, (e p : F⸨X⸩) = j (aeval u p) := by
  have ht := transcendentalInProof_14 hg j ho
  obtain ⟨h0, hclImpl⟩ := (monicInProof_37 F K).1 u ht hu
  have hoff : ValuationSubringAlgebraMapCondition j u := (((monicInProof_37 F K).2 j h0 hj).2 u hu ho).1
  refine ⟨h0, ?_⟩
  let a : regularOff j := ⟨j u, Algebra.subset_adjoin ⟨u, hoff, rfl⟩⟩
  have hvalImpl : ∀ p, ((aeval a p : regularOff j) : F⸨X⸩) = j (aeval u p) := fun p => by
    rw [aeval_subalgebra_coe, aeval_algHom_apply]
  have hinj : Function.Injective (aeval a : F[X] →ₐ[F] regularOff j) := by
    intro p q hpq
    have h1 := congrArg Subtype.val hpq
    rw [hvalImpl, hvalImpl] at h1
    exact (transcendental_iff_injective.mp ht) (j.toRingHom.injective h1)
  have hsurj : Function.Surjective (aeval a : F[X] →ₐ[F] regularOff j) := by
    have hle : regularOff j ≤ (aeval (j u)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf' : f ∈ Algebra.adjoin F {u} :=
        hclImpl ▸ fMembership_59 b.dimensionInProof_5 b.dimensionInProof_4 logHeightInProof_9.1 j ht ho hf
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hf'
      obtain ⟨p, rfl⟩ := hf'
      exact ⟨p, aeval_algHom_apply j u p⟩
    intro c
    obtain ⟨p, hp⟩ := hle c.2
    exact ⟨p, Subtype.ext ((hvalImpl p).trans ((aeval_algHom_apply j u p).symm.trans hp))⟩
  exact ⟨AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun p => hvalImpl p⟩

end

theorem separableIdentity_2 {F : Type} [Field F] [PerfectField F] (hPW : PerfectFieldPairCondition_2) (P : Pair F)
    (j : P.C.field →ₐ[F] F⸨X⸩) (hj : OrderLocalRingCondition P.x j) (u : P.C.field)
    (e : F[X] ≃ₐ[F] regularOff j) (he : ∀ p, (e p : F⸨X⸩) = j (aeval u p)) (f : F[X])
    (hf : ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)) :
    f.Separable ∧ f.natDegree = P.degree := by
  obtain ⟨-, I, hI, hI0, hradImpl, hdegImpl⟩ := hPW F P j hj
  have hspanImpl : Ideal.span {f} = I.comap e := by
    ext p
    rw [Ideal.mem_span_singleton, hf, Ideal.mem_comap, hI (aeval u p) (e p) (he p).symm]
  have hmapImpl : I = (Ideal.span {f}).map e := by
    rw [hspanImpl, Ideal.map_comap_of_surjective _ e.surjective]
  have rEqZero : f ≠ 0 := by
    rintro rfl
    apply hI0
    rw [hmapImpl, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
  have hJImpl : (Ideal.span {f}).IsRadical := hspanImpl ▸ hradImpl.comap e
  have hIsRadicalEqIdeal : IsRadical f := fun n y hy => Ideal.mem_span_singleton.mp
    (hJImpl (Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_span_singleton.mpr hy⟩))
  refine ⟨PerfectField.separable_iff_squarefree.mpr
    ((isRadical_iff_squarefree_of_ne_zero rEqZero).mp hIsRadicalEqIdeal), ?_⟩
  rw [← finrank_quotient_span_eq_natDegree, ← hdegImpl]
  exact (Ideal.quotientEquivAlg _ I e hmapImpl).toLinearEquiv.finrank_eq

section
open scoped RatFunc

def ratFunc_39 (F : Type) [Field F] : RatFunc F →ₐ[F] F⸨X⸩ where
  toRingHom := algebraMap (RatFunc F) F⸨X⸩
  commutes' c := by
    change algebraMap (RatFunc F) F⸨X⸩ (algebraMap F (RatFunc F) c) = algebraMap F F⸨X⸩ c
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) F⸨X⸩, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply]
    simp

theorem ratFuncEqHahnSeries (F : Type) [Field F] : ratFunc_39 F RatFunc.X = HahnSeries.single 1 1 := by
  change algebraMap (RatFunc F) F⸨X⸩ RatFunc.X = _
  exact RatFunc.coe_X

end

theorem ratFuncEqTop_3 (F : Type) [Field F] : F⟮(RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F (RatFunc.X : RatFunc F)⁻¹)

theorem ratFuncEqTop_2 {F L : Type} [Field F] [Field L] [Algebra F L] (e : L ≃ₐ[F] RatFunc F) :
    F⟮e.symm (RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : e z ∈ F⟮(RatFunc.X : RatFunc F)⁻¹⟯ := (ratFuncEqTop_3 F) ▸ trivial
  have hm := (IntermediateField.mem_map (f := (e.symm : RatFunc F →ₐ[F] L)) _).mpr
    ⟨e z, hz, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
  simpa using hm

end wordsKey

theorem wordsKey : GenusConditionCondition_23 := by
  intro b monicInProof_37 _ hPW logHeightInProof_8 F _ _
  refine ⟨fun P => ?_, fun f hfm hfsImpl => ?_⟩
  · obtain ⟨logHeightInProof_9, -, hgen, -⟩ := b.words' F P.C
    obtain ⟨j, hj⟩ := (b.dimensionInProof_6 F P.C).1 P.x
    have key : ∀ u f, P.LocalRingMonicCondition u f →
        AlgebraMapRangeCondition F P.C.field 0 ∧ f.Separable ∧ f.natDegree = P.degree := by
      rintro u f ⟨hu, tendstoAtTop_26, -, hf⟩
      have ho : (j u).order < 0 := lt_of_not_ge fun h => tendstoAtTop_26 ((hj.2 u).1 h)
      obtain ⟨h0, e, he⟩ := wordsKey.isDedekindDomainNeIsIntegral b monicInProof_37 logHeightInProof_9 hgen j hj.1 hu ho
      exact ⟨h0, wordsKey.separableIdentity_2 hPW P j hj u e he f hf⟩
    refine ⟨⟨fun hg => ?_, fun ⟨u, f, h⟩ => wordsKey.andEq hgen (key u f h).1⟩,
      fun u f h => (key u f h).2⟩
    rw [hg] at hgen
    obtain ⟨⟨u, hu, ho⟩, -⟩ := (monicInProof_37 F P.C.field).2 j hgen hj.1
    obtain ⟨-, e, he⟩ := wordsKey.isDedekindDomainNeIsIntegral b monicInProof_37 logHeightInProof_9 hgen j hj.1 hu ho
    obtain ⟨-, I, hI, hI0, -, -⟩ := hPW F P j hj
    let J : Ideal (Polynomial F) := I.comap e
    have hJ0Impl : J ≠ ⊥ := by
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      intro h
      have hm : e.symm a ∈ J := by simpa [J, Ideal.mem_comap] using haI
      rw [h, Ideal.mem_bot] at hm
      exact ha0 (by simpa using congrArg e hm)
    classical
    let g := Submodule.IsPrincipal.generator J
    have hgJ : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hg0 : g ≠ 0 := fun h => hJ0Impl (by rw [← hgJ, h, Ideal.span_singleton_eq_bot.mpr rfl])
    refine ⟨u, normalize g, hu, fun h => not_le.mpr ho ((hj.2 u).2 h),
      Polynomial.monic_normalize hg0, fun p => ?_⟩
    rw [normalize_dvd_iff, ← Ideal.mem_span_singleton, hgJ, Ideal.mem_comap]
    exact hI (Polynomial.aeval u p) (e p) (he p).symm
  · have algebraicClosureInProof_18 : Transcendental F (RatFunc.X : RatFunc F) := RatFunc.transcendental_X
    obtain ⟨h0K, -⟩ := (monicInProof_37 F (RatFunc F)).1 RatFunc.X algebraicClosureInProof_18 RatFunc.adjoin_X
    have hIsFunctionFieldEqRatFunc : IsFunctionFieldImpl F (RatFunc F) := (((b.dimensionInProof_7 F (RatFunc F)).1 0).mp h0K).1
    obtain ⟨C, ⟨e⟩⟩ := b.dimensionInProof_45 F (RatFunc F) hIsFunctionFieldEqRatFunc
    obtain ⟨logHeightInProof_9, -, hgen, -⟩ := b.words' F C
    let j : C.field →ₐ[F] LaurentSeries F := (wordsKey.ratFunc_39 F).comp e.toAlgHom
    have hRatFuncEqHahnSeries : j (e.symm RatFunc.X) = HahnSeries.single 1 1 := by
      simp [j, wordsKey.ratFuncEqHahnSeries]
    have hj1 : ∃ t, (j t).order = 1 :=
      ⟨e.symm RatFunc.X, by rw [hRatFuncEqHahnSeries]; exact HahnSeries.order_single one_ne_zero⟩
    obtain ⟨x, hx⟩ := (b.dimensionInProof_6 F C).2.1 j hj1
    set u : C.field := e.symm (RatFunc.X⁻¹) with starProjectionInProof
    have hmul : j u * j (e.symm RatFunc.X) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, map_one, map_one]
    have hZeroMulDistinct_2 : j u ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
    have ho : (j u).order < 0 := by
      have h1 := congrArg HahnSeries.order hmul
      rw [HahnSeries.order_mul hZeroMulDistinct_2 (by rw [hRatFuncEqHahnSeries]; exact HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_one, hRatFuncEqHahnSeries, HahnSeries.order_single one_ne_zero] at h1
      omega
    have hu : IntermediateField.adjoin F {u} = ⊤ := wordsKey.ratFuncEqTop_2 e
    obtain ⟨-, ψ, hψ⟩ := wordsKey.isDedekindDomainNeIsIntegral b monicInProof_37 logHeightInProof_9 hgen j hj1 hu ho
    let I : Ideal (regularOff j) := (Ideal.span {f}).comap ψ.symm
    have hrf : (Ideal.span {f}).IsRadical := fun y hy => by
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hy
      exact Ideal.mem_span_singleton.mpr
        (hfsImpl.squarefree.isRadical n y (Ideal.mem_span_singleton.mp hn))
    have hI0 : I ≠ ⊥ := by
      intro h
      have hm : ψ f ∈ I := by simp [I]
      rw [h, Ideal.mem_bot, map_eq_zero_iff _ ψ.injective] at hm
      exact hfm.ne_zero hm
    obtain ⟨Δ, h, h', hΔ⟩ := logHeightInProof_8 F C x j I hx hI0 (hrf.comap ψ.symm)
    refine ⟨⟨C, x, Δ, h, h'⟩, u, hu, fun hx' => not_le.mpr ho ((hx.2 u).2 hx'), hfm, fun p => ?_⟩
    rw [← Ideal.mem_span_singleton, ← hΔ (Polynomial.aeval u p) (ψ p) (hψ p).symm]
    simp [I]

end Arithmetic.SmoothCurve
