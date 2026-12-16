import P.ShafarevichVarieties.EffectiveSzpiroAndCount.DegBoundPositionResidueData
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.CenterInvariant
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces.EffectiveFormImpl

theorem matrixComputableMap : PrimrecFactorialCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial → NumberFieldCardCondition_9 → ComputableNumberFieldCondition_2 → ComputableNumberFieldCondition_3 := by
  classical
  rintro matrixInProof_23 constantCoeffEqAdd ex no ⟨G, cG, H⟩
  refine ⟨fun σ => G σ + σ * σ + 4, ((matrixInProof_23 _ _).2 ((matrixInProof_23 _ _).2 cG ((matrixInProof_23 (fun σ => σ) fun σ => σ).2 Computable.id
    Computable.id).2.1).1 (Computable.const 4)).1, fun n d d3 K _ _ S => ?_⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have c1 : 1 ≤ cond S := Vright.logBound_2 S
  have r2 : (1 : ℝ) ≤ 2 * finrank ℚ K := by exact_mod_cast (by omega : 1 ≤ 2 * finrank ℚ K)
  obtain ⟨T₀, t1, t2⟩ := no K ((2 * finrank ℚ K) ^ G (n + d) * cond S) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r2) c1)
  choose! g hg using H n d d3 K S
  obtain ⟨T, t3Impl, univPiFinset⟩ := Vright.submoduleZModEqAlg (fun F => F.IsHomogeneous d ∧ IsSmoothForm F)
    (fun F => Vright.centerInvariant d (subst (g F).val (map (algebraMap _ K) F))) (Fintype.piFinset fun _ => T₀)
    fun F hF => Fintype.mem_piFinset.2 fun w => t2 _ (hg F hF.1 hF.2 _)
  refine ⟨T, le_trans ?_ (Vright.logLeFinrank n d _ _ _ _ r1 (zero_le_one.trans c1) t1), fun F h1 h2 => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at t3Impl
    exact Nat.cast_le.2 t3Impl
  obtain ⟨F₀, m, ⟨h3, h4⟩, e⟩ := univPiFinset F ⟨h1, h2⟩
  have e1 := Vright.pEqQ_17 ((constantCoeffEqAdd n K _).2.2.1 _ d (h3.map _)) ((constantCoeffEqAdd n K _).2.2.1 _ d (h1.map _)) e
  have e2 : subst (g F₀ * (g F)⁻¹).val (map (algebraMap _ K) F₀) = map (algebraMap _ K) F := by
    rw [Units.val_mul, ← (constantCoeffEqAdd n K _).2.1, e1, (constantCoeffEqAdd n K _).2.1, (g F).mul_inv, (constantCoeffEqAdd n K _).1]
  have valuationLtOne : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))),
      ∀ P : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), IsSmoothForm P →
        MvPolynomialSubtypeCondition (v.valuation K).valuationSubring (map (algebraMap _ K) P) := fun v hvImpl P hP => by
    obtain ⟨f, hf⟩ := Vright.valuationEqAlgebraMap _ v hvImpl
    exact ⟨map f P, by rw [map_map, hf], ((constantCoeffEqAdd n _ P).2.2.2.2.2.1 _ f).2.2.2.2 hP⟩
  have en := fun v hvImpl => ex n d K _ _ (g F₀ * (g F)⁻¹) d3 (h3.map _) (valuationLtOne v hvImpl F₀ h4) (by
    rw [e2]
    exact valuationLtOne v hvImpl F h2)
  have inj : Function.Injective (algebraMap ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) K) := Subtype.val_injective
  obtain ⟨γ, hγ⟩ := Vright.subringBound_12 _ inj (g F₀ * (g F)⁻¹) fun i j =>
    ⟨Vright.rangeIffPresheaf _ _ fun v hvImpl => (en v hvImpl i j).1, Vright.rangeIffPresheaf _ _ fun v hvImpl => (en v hvImpl i j).2⟩
  refine ⟨F₀, m, γ, map_injective _ inj ?_⟩
  rw [((constantCoeffEqAdd n _ F₀).2.2.2.2.2.1 K _).1, hγ, e2]

end SmoothHypersurfaces.EffectiveFormImpl
