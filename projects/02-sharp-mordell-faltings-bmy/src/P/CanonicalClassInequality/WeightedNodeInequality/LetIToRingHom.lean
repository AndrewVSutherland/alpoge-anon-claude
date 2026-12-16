import P.CanonicalClassInequality.WeightedNodeInequality.AddMemSupHG
import P.CanonicalClassInequality.WeightedNodeInequality.MemMapAddLe
import P.CanonicalClassInequality.WeightedNodeInequality.AddMonoidHomProdMap
import P.CanonicalClassInequality.WeightedNodeInequality.ValuationEqOne

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

open CanonicalClassInequality.SpaceAnalyticAtCondition LatticeChernInequality in
theorem letIToRingHom : FamIndepCondition := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n N d d' hN hA hF s π κ' ν' hν hle hκ differentiableOnEqExp
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := o.k.algebraMapIff_4 hB
  have hd : IntegralIdentityLogCondition E n d := (hF b₀).adm
  obtain ⟨⟨hAlgebraMapNeZero, -⟩, hH⟩ := o.aMemB L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d hd
  have hc : ∀ (b : FieldPointAbsoluteValueStrictData L t) (V : ValuationSubring K), Parshin.ValuationConditionConjCondition b.1 V →
      Parshin.ValuationConditionConjCondition b.1 (V.comap (algebraMap F K)) := fun b V hV a ha => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hV a ha
  have finrankEqSubmodule : ∀ V, logHeightLeFinrank_2 ((1 / N : ℚ) • polynomialInProof_5 t K E d) V ^ N = logHeightLeFinrank_2 (polynomialInProof_5 t K E d) V := fun V => by
    rw [← powIdentity_25, smul_smul, mul_one_div_cancel (by exact_mod_cast hN.ne'), one_smul]
  have top : ∀ V : ValuationSubring K, logHeightLeFinrank_2 (idealInclusion (algebraMap F K ∘ fun i : d => i.1.g.2)) V =
      d.sup fun i => V.valuation (algebraMap F K i.g.2) := fun V => by
    obtain ⟨σ, -, h1, h2⟩ := supEqComap V (algebraMap F K) d fun i => i.g.2
    rw [h2, gEqZero.1 (generalPositionGtAlgebraMap o.gen V d (fun i => i.g.2) hg0 h1.symm)]
  have key : ∀ (V : ValuationSubring K) (u x : F), (V.comap (algebraMap F K)).valuation u = injectiveIdentity d _ →
      mvPolynomialPolynomial_3 d _ ^ 3 * mapDomainEqDegree t E _ = (V.comap (algebraMap F K)).valuation (x * u) ^ 3 *
        E.l.sup (V.comap (algebraMap F K)).valuation →
      logHeightLeFinrank_2 (polynomialInProof_5 t K E d) V * V.valuation (algebraMap F K x) = 1 := by
    intro V u x hu heq
    obtain ⟨σ, -, h1, h2⟩ := supEqComap V (algebraMap F K) d fun i => i.g.2
    obtain ⟨a, -, h3, -⟩ := supEqComap V (algebraMap F K) E.l fun q => q
    obtain ⟨τ, -, h5, h6Impl⟩ := supEqComap V (algebraMap F K) {1, algebraMap Ω F t} fun q => q
    simp only [Finset.sup_insert, Finset.sup_singleton, map_one, ← IsScalarTower.algebraMap_apply] at h5 h6Impl
    rw [mvPolynomialPolynomial_3, mapDomainEqDegree, h1, h5, show E.l.sup _ = _ from h3, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      comapIffValuation_16] at heq
    have continuousLinearMapProj_3 : logHeightLeFinrank_2 (algebraMapInProof t K E) V ^ 3 = V.valuation (algebraMap F K a) / V.valuation (algebraMap F K τ) ^ E.k := by
      rw [← powIdentity_25, algebraMapInProof, smul_smul, gEqZero.1 (generalPositionGtAlgebraMap o.gen V E.l (fun q => q) hAlgebraMapNeZero h3.symm), ← h6Impl, ← maxDistinct_2,
        ← powIdentity_25, ← subIdentity_14]
      norm_num
    have n1 := valueNeZero_25 (idealInclusion (algebraMap F K ∘ fun i : d => i.1.g.2)) V
    have n2Impl := valueNeZero_25 (ringHomBound K t) V
    rw [top, h2] at n1
    rw [maxDistinct_2, h6Impl] at n2Impl
    refine aEqB_12 three_ne_zero ?_
    rw [polynomialInProof_5, subIdentity_14, addBound_14, top, h2, continuousGtFderiv, ← gEqZero.1 (generalPositionGtAlgebraMap o.gen V d (fun i => i.s) hs0 hu), mul_pow, div_pow,
      mul_pow, continuousLinearMapProj_3]
    simp only [map_mul, map_pow, mul_pow] at heq
    field_simp
    rw [mul_comm (_ ^ E.k), heq]
    ac_rfl
  let T : submoduleAddSubmonoid F ρ →+ submoduleAddSubmonoid K s := (MeasurableSpaceMeasureCondition_4.inlInr_50 π).toAddMonoidHom.comp (toFunAlgebraMap_4 F K ρ)
  have hu : ∀ e, T (up F e) = up K (π *ᵥ e) := fun e => by
    have := algebraMapIdentity_174 (K := K) (1 : F) e
    rw [one_smul, map_one, one_smul] at this
    exact (congrArg (MeasurableSpaceMeasureCondition_4.inlInr_50 π) this).trans (MeasurableSpaceMeasureCondition_4.inlInrIdentity_6 π e)
  refine ⟨valuationBound_29.2 ⟨1, one_ne_zero, fun V hV => ?_⟩, (mvPolynomialSubring d).image (π *ᵥ ·), (valuationLtIsAlgebraic d).image T, (valuationLtIsAlgebraic d').image T,
    d.image fun i => algebraMap F K i.φ, hν, differentiableOnEqExp, hN, fun b V hV => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (o.prodEqZero.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, z, m, p, l, -, -, h1, h2, -, -, hl⟩ := (hF b).valuationBound_2 _ (hc b V hb)
    rw [map_one, ← key V u x h1 h2]
    exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hl.xiImpl)
  · obtain ⟨u, x, z, m, p, l, -, -, h1, h2, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := (hF b).valuationBound_2 _ (hc b V hV)
    obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K x) hN
    obtain ⟨θ, hθ⟩ := appIdentity_2 (algebraMapInProof t K E) V
    have k1Impl := key V u x h1 h2
    have explicitBounds_11 : GeneralPositionImpl (continuousGtFderiv K d) V (algebraMap F K u) := generalPositionGtAlgebraMap o.gen V d (fun i => i.s) hs0 h1
    refine ⟨1 * algebraMap F K u, θ, X, algebraMap F K z, algebraMap F K m, π *ᵥ p, T l, by rwa [one_mul], hθ,
      gEqZero.2 (aEqB_12 hN.ne' ?_), hle b p hp, ⟨c, _, Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.mulVec_smul]⟩,
      ?_, ?_⟩
    · rw [← map_pow, hX, eqInvOfMulEqOneLeftAddBoundEq, inv_pow, finrankEqSubmodule]
      exact eq_inv_of_mul_eq_one_right k1Impl
    · rw [polynomialInProof_5, subIdentity_14, addBound_14, div_mul_eq_mul_div, div_eq_one_iff_eq (valueNeZero_25 _ _), top] at k1Impl
      rw [valuationLtIsAlgebraic, Finset.image_image, Finset.sup_image, hX, one_mul, map_mul, map_mul, gEqZero.1 explicitBounds_11, gEqZero.1 hθ, k1Impl]
      rfl
    · rw [hX, ← hu]
      refine hl.map (algebraMap F K) (fun _ h => h) T (fun a w => by simp [T, algebraMapIdentity_177]) (fun _ => rfl)
        (fun g => (MeasurableSpaceMeasureCondition_4.matrixZModIdentity_25 π hκ _).trans (aevalIdentity_31 E.κ g)) 1 ?_ ?_
        (fun g hg => by rw [uNeIdeal_2]; exact Submodule.subset_span (by simpa using hg)) (by rw [uNeIdeal_2, Finset.coe_image])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, hle b e he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by ext <;> simp [matrixIdentity_10, hA]⟩
  · refine hNNInProof (o.parInProof_6 L Ω F t hB hg ρ r E η ξ hE n d hd) fun b hb V hV => ?_
    obtain ⟨u, hu⟩ := (V.comap (algebraMap F K)).valuation_surjective (injectiveIdentity d _)
    have := key V u 1 hu (by rw [one_mul, hu]; exact (hb.2.2.2.2 _ (hc b V hV)).2.2)
    exact gEqZero.2 (aEqB_12 hN.ne' (by rw [finrankEqSubmodule]; simpa using this.symm))

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
