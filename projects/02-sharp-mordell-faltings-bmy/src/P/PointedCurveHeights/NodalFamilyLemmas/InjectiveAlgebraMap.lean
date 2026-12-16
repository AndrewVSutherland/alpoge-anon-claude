import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace injectiveAlgebraMap_8

open IntermediateField in
theorem intermediateFieldEqTop {F E K L : Type} [Field F] [Field E] [Field K] [Field L] [Algebra F E]
    [Algebra F K] [Algebra E L] (i : K →+* L)
    (hi : ∀ a, i (algebraMap F K a) = algebraMap E L (algebraMap F E a))
    (htop : adjoin E (Set.range i) = ⊤) (z : Fin 2 → K) (hz : adjoin F (Set.range z) = ⊤) :
    adjoin E (Set.range (i ∘ z)) = ⊤ := by
  set T := adjoin E (Set.range (i ∘ z))
  let S : IntermediateField F K := (T.toSubfield.comap i).toIntermediateField fun a => by
    change i (algebraMap F K a) ∈ T
    rw [hi]
    exact T.algebraMap_mem _
  have hS : adjoin F (Set.range z) ≤ S := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact subset_adjoin E _ ⟨j, rfl⟩
  rw [hz] at hS
  refine eq_top_iff.2 ?_
  rw [← htop, adjoin_le_iff]
  rintro _ ⟨f, rfl⟩
  exact hS (Set.mem_univ f)

theorem heightEqFinrank_8 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (hE : MilnorWood.CoversAndRothBounds.NumberFieldLogHeightCondition_7) (c : F) :
    Height.logHeight₁ (algebraMap F E c) = Module.finrank F E * Height.logHeight₁ c := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight,
    ← hE F E (Fin 2) ![c, 1]]
  congr 1
  ext j
  fin_cases j <;> simp

end injectiveAlgebraMap_8

theorem injectiveAlgebraMap_8 : SmoothEtaleChartCondition_9 := by
  intro g F E _ _ _ _ _ C C' p n z G hp hG
  obtain ⟨i, hi, htop, -⟩ := g.fieldInProof_2 F E C C' p hp
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  obtain ⟨hz, hG0Impl, logHeightLeFinrank, hdegImpl⟩ := hG
  refine ⟨i ∘ z, MvPolynomial.map (algebraMap F E) G, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact injectiveAlgebraMap_8.intermediateFieldEqTop i hi htop z hz
  · exact fun h => hG0Impl (MvPolynomial.map_injective _ hinj (by simpa using h))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    have : (algebraMap E C'.field).comp (algebraMap F E) = i.comp (algebraMap F C.field) := by
      ext a; exact (hi a).symm
    rw [this, ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.aeval_def, logHeightLeFinrank, map_zero]
  · rw [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ hinj]
    exact hdegImpl
  · simp only [supportLogHeight, MvPolynomial.support_map_of_injective _ hinj, MvPolynomial.coeff_map,
      injectiveAlgebraMap_8.heightEqFinrank_8 g.restrictInProof_7, Finset.mul_sum]

end Arithmetic.SmoothCurve.NodalFamilyLemmas
