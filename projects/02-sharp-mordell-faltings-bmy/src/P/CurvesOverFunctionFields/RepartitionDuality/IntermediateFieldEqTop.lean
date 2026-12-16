import P.CurvesOverFunctionFields.RepartitionDuality.ArithmeticPointsCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl.ExtendScalarsAdjoinMapTheory

open IntermediateField

theorem trdegEqOne (k F : Type) [Field k] [Field F] [Algebra k F] [h : IrreducibleSubmoduleCondition k F] :
    Algebra.trdeg k F = 1 := by
  obtain ⟨x, hx, hfin⟩ := h.heightOneSpectrumEqAsIdeal
  have hind : AlgebraicIndependent k (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have hb : IsTranscendenceBasis k (fun _ : Unit => x) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, Set.range_const]
    exact Algebra.IsAlgebraic.of_finite _ _
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem rangeEqIntermediateField {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [h : IrreducibleSubmoduleCondition Ω F]
    (i : Ω →+* Ω) (j : F →+* F) (hj : Function.Surjective j)
    (hc : ∀ a, j (algebraMap Ω F a) = algebraMap Ω F (i a)) : AlgebraMapSubmoduleCondition i j := by
  refine ⟨hc, ?_, ?_⟩
  · rw [hj.range_eq, IntermediateField.adjoin_univ]
  · obtain ⟨x, hx, -⟩ := h.heightOneSpectrumEqAsIdeal
    obtain ⟨y, rfl⟩ := hj x
    exact ⟨y, hx⟩

theorem isAlgebraicInProof_10 {K W : Type} [Field K] [Field W] [Algebra K W]
    {E E' : IntermediateField K W} (h : E ≤ E') {x : W} (hx : IsAlgebraic E x) :
    IsAlgebraic E' x := by
  let _ : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' W := .of_algebraMap_eq fun _ => rfl
  exact hx.extendScalars (IntermediateField.inclusion h).toRingHom.injective

theorem isAlgebraicInProof_22 {K W W' : Type} [Field K] [Field W] [Field W'] [Algebra K W] [Algebra K W']
    (e : W →+* W') {E : IntermediateField K W} {E' : IntermediateField K W'}
    (hE : ∀ x ∈ E, e x ∈ E') {w : W} (hw : IsAlgebraic E w) : IsAlgebraic E' (e w) := by
  obtain ⟨p, hp, hAevalEqPow⟩ := hw
  let ψ : E →+* E' := (e.comp (algebraMap E W)).codRestrict E' fun x => hE x x.2
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).mpr hp, ?_⟩
  have hc : (algebraMap E' W').comp ψ = e.comp (algebraMap E W) := by ext; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hAevalEqPow, map_zero]

theorem intermediateFieldEqTop_7 {K W : Type} [Field K] [Field W] [Algebra K W] (S : Set W) :
    adjoin K (((↑) : adjoin K S → W) ⁻¹' S) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, hy⟩ -
  have hm : y ∈ (adjoin K (((↑) : adjoin K S → W) ⁻¹' S)).map (adjoin K S).val := by
    have hs : (adjoin K S).val '' (((↑) : adjoin K S → W) ⁻¹' S) = S := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        exact ⟨⟨x, subset_adjoin K S hx⟩, hx, rfl⟩
    rwa [IntermediateField.adjoin_map, hs]
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).mp hm
  rwa [show z = ⟨y, hy⟩ from Subtype.ext hzy] at hz

end Arithmetic.FunctionFieldCurves.PointsImpl.ExtendScalarsAdjoinMapTheory
