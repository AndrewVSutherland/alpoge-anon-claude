import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.PowerSeriesConstantCoeffTheory

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

variable (Ω) in
noncomputable def rangeEqTop (φ : F →+* PowerSeries F) : Subring (PowerSeries F) :=
  Subring.closure (Set.range (PowerSeries.map (algebraMap Ω F)) ∪ Set.range φ)

theorem eMembership_11 {K : Type} [Field K] {ι : PowerSeries F →+* K} (hι : Function.Injective ι)
    {E : Subfield K} {ψ : F →+* PowerSeries F}
    (mvPowerSeriesPderiv : ∀ p, ι (PowerSeries.map (algebraMap Ω F) p) ∈ E) (hψ : ∀ f, ι (ψ f) ∈ E) {g : PowerSeries F}
    (hg : ∃ u ∈ rangeEqTop Ω ψ, ∃ v ∈ rangeEqTop Ω ψ, v ≠ 0 ∧ g * v = u) : ι g ∈ E := by
  obtain ⟨u, hu, v, hvImpl, hv0Impl, huv⟩ := hg
  have hle : rangeEqTop Ω ψ ≤ E.toSubring.comap ι :=
    Subring.closure_le.mpr (Set.union_subset (Set.range_subset_iff.mpr mvPowerSeriesPderiv)
      (Set.range_subset_iff.mpr hψ))
  have hMapNeZeroIffDistinct_7 : ι v ≠ 0 := (map_ne_zero_iff ι hι).mpr hv0Impl
  have : ι g = ι u / ι v := by rw [eq_div_iff hMapNeZeroIffDistinct_7, ← map_mul, huv]
  rw [this]
  exact E.div_mem (hle hu) (hle hvImpl)

theorem evalNeZero_44 {x : F} (hx : Transcendental Ω x) {p : Polynomial (PowerSeries Ω)}
    (hp : p ≠ 0) : p.eval₂ (PowerSeries.map (algebraMap Ω F)) (PowerSeries.C x) ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Polynomial.ext fun k => by simp [h k])
  obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n (p.coeff k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (PowerSeries.ext fun n => by simp [h n])
  let q : Polynomial Ω := ∑ i ∈ p.support, Polynomial.monomial i (PowerSeries.coeff n (p.coeff i))
  have hq : q ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.coeff · k) h0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at this
    exact hn (by simpa [hk] using this)
  intro h
  apply hx
  refine ⟨q, hq, ?_⟩
  have := congrArg (PowerSeries.coeff n) h
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at this
  simp only [q, map_sum, Polynomial.aeval_monomial]
  simpa [← map_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_map] using this

theorem powerSeriesPlace [Algebra ℂ Ω] (IsHomogeneousCondition : Ω →+* PowerSeries Ω) (placeInProof_3 : F →+* PowerSeries F)
    (hd : ∀ c, placeInProof_3 (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (IsHomogeneousCondition c))
    (hC : ∀ z : ℂ, IsHomogeneousCondition (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z))
    (x : F) (hx : Transcendental Ω x)
    (h1 : ∀ f, ∃ u ∈ rangeEqTop Ω (PowerSeries.C (R := F)), ∃ v ∈ rangeEqTop Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ placeInProof_3 f * v = u)
    (h2 : ∀ f, ∃ u ∈ rangeEqTop Ω placeInProof_3, ∃ v ∈ rangeEqTop Ω placeInProof_3, v ≠ 0 ∧ PowerSeries.C f * v = u) :
    ∀ μ ∈ logBound_13 Ω F, IsHomogeneousCondition μ = PowerSeries.C μ := by
  classical
  intro μ hμ
  let L := FractionRing (PowerSeries Ω)
  let K := AlgebraicClosure (FractionRing (PowerSeries F))
  let ι : PowerSeries F →+* K :=
    (algebraMap (FractionRing (PowerSeries F)) K).comp (algebraMap (PowerSeries F) _)
  have hι : Function.Injective ι := (algebraMap (FractionRing (PowerSeries F)) K).injective.comp
    (IsFractionRing.injective (PowerSeries F) (FractionRing (PowerSeries F)))
  let φ : PowerSeries Ω →+* PowerSeries F := PowerSeries.map (algebraMap Ω F)
  have hφ : Function.Injective φ := PowerSeries.map_injective _ (algebraMap Ω F).injective
  let _ : Algebra L K := (IsFractionRing.lift (A := PowerSeries Ω) (K := L) (g := ι.comp φ)
    (hι.comp hφ)).toAlgebra
  have hLK : ∀ p, algebraMap L K (algebraMap (PowerSeries Ω) L p) = ι (φ p) := fun p =>
    IsFractionRing.lift_algebraMap _ p
  let Ω'' := algebraicClosure L K
  have _ : IsAlgClosed Ω'' := IsAlgClosure.isAlgClosed L
  let ρ : PowerSeries Ω →+* Ω'' := (algebraMap L Ω'').comp (algebraMap _ L)
  have hρ : Function.Injective ρ := (algebraMap L Ω'').injective.comp
    (IsFractionRing.injective (PowerSeries Ω) L)
  have hasCompactSupportInProof_7 : ∀ p, (ρ p : K) = ι (φ p) := hLK
  let _ : Algebra ℂ Ω'' := (ρ.comp ((PowerSeries.C (R := Ω)).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] Ω'' := { ρ.comp PowerSeries.C with commutes' := fun _ => rfl }
  let e : Ω →ₐ[ℂ] Ω'' := { ρ.comp IsHomogeneousCondition with
    commutes' := fun z => by
      change ρ (IsHomogeneousCondition (algebraMap ℂ Ω z)) = ρ (PowerSeries.C (algebraMap ℂ Ω z))
      rw [hC] }
  have key : ∀ (ψ : F →+* PowerSeries F) (g : PowerSeries F),
      (∃ u ∈ rangeEqTop Ω ψ, ∃ v ∈ rangeEqTop Ω ψ, v ≠ 0 ∧ g * v = u) →
      ι g ∈ IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ)) := fun ψ g hg =>
    eMembership_11 (E := (IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ))).toSubfield) hι
      (fun p => by rw [← hasCompactSupportInProof_7]; exact IntermediateField.algebraMap_mem _ (ρ p))
      (fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩) hg
  let intermediateFieldAdjoin_59 := IntermediateField.adjoin Ω'' (Set.range (ι.comp (PowerSeries.C (R := F))))
  let j : F →+* intermediateFieldAdjoin_59 := (ι.comp PowerSeries.C).codRestrict intermediateFieldAdjoin_59
    fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* intermediateFieldAdjoin_59 := (ι.comp placeInProof_3).codRestrict intermediateFieldAdjoin_59 fun f => key PowerSeries.C (placeInProof_3 f) (h1 f)
  have tj : Transcendental Ω'' (j x) := by
    have t1 : Transcendental L (ι (PowerSeries.C x)) := by
      rintro ⟨p, hp, hpx⟩
      have hq := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors (PowerSeries Ω))
        (algebraMap L K) p hpx
      have hcomp : (algebraMap L K).comp (algebraMap (PowerSeries Ω) L) = ι.comp φ :=
        RingHom.ext hLK
      rw [hcomp, ← Polynomial.hom_eval₂] at hq
      exact evalNeZero_44 hx (mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp)
        (hι (hq.trans (map_zero ι).symm))
    have t2 : Transcendental Ω'' (ι (PowerSeries.C x)) :=
      (Algebra.IsAlgebraic.transcendental_iff L Ω'').mp t1
    exact (transcendental_algebraMap_iff (A := K) (algebraMap intermediateFieldAdjoin_59 K).injective).mp t2
  have hj : AlgebraMapSubmoduleCondition i.toRingHom j := by
    refine ⟨fun a => ?_, ?_, ⟨x, tj⟩⟩
    · apply Subtype.ext
      change ι (PowerSeries.C (algebraMap Ω F a)) = (ρ (PowerSeries.C a) : K)
      rw [hasCompactSupportInProof_7, PowerSeries.map_C]
    · apply IntermediateField.lift_injective intermediateFieldAdjoin_59
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
  have vEqAdd : IntermediateField.adjoin Ω'' (Set.range j') = ⊤ := by
    apply IntermediateField.lift_injective intermediateFieldAdjoin_59
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => (j' f).2)
    · refine IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => ?_)
      exact key placeInProof_3 _ (h2 f)
  have hj' : AlgebraMapSubmoduleCondition e.toRingHom j' := by
    refine ⟨fun a => ?_, vEqAdd, ?_⟩
    · apply Subtype.ext
      change ι (placeInProof_3 (algebraMap Ω F a)) = (ρ (IsHomogeneousCondition a) : K)
      rw [hasCompactSupportInProof_7, hd]
    · by_contra hNeInProof
      push Not at hNeInProof
      have _ : Algebra.IsAlgebraic Ω'' (IntermediateField.adjoin Ω'' (Set.range j')) :=
        IntermediateField.isAlgebraic_adjoin fun _ ⟨f, hf⟩ => hf ▸
          (not_not.mp (hNeInProof f)).isIntegral
      have hmem : j x ∈ IntermediateField.adjoin Ω'' (Set.range j') := vEqAdd ▸ trivial
      exact tj (IntermediateField.isAlgebraic_iff.mp
        (Algebra.IsAlgebraic.isAlgebraic (⟨j x, hmem⟩ : IntermediateField.adjoin Ω'' (Set.range j'))))
  have := hμ Ω'' intermediateFieldAdjoin_59 i e j j' hj hj'
  exact (hρ this).symm

end Arithmetic.FunctionFieldCurves.FieldOfModuli.PowerSeriesConstantCoeffTheory
