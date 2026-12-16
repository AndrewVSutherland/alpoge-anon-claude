import P.PointedCurveHeights.CurvesDiscsAndForms.SmallModel
import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraicNumbers

namespace Arithmetic.SmoothCurve
open MilnorWood PlaneModel MvPolynomial IntermediateField

def PlaneGenus : Prop := ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, HasLargeHeight G ↔ Irreducible G ∧
  ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field), Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

theorem linearIndependentIdentity_4 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (g : ℕ) : PlaneModel.Genus Ω g ↔ AlgebraicFunctionFields.V.GenusImpl AlgebraicNumbers Ω g :=
  exists_congr fun _ => forall₂_congr fun D _ => by
    rw [show Submodule.span AlgebraicNumbers {f : Ω | ∀ v : Place Ω, v.1 f ≤ WithZero.exp (D v)} = AlgebraicFunctionFields.V.pImpl (k := AlgebraicNumbers) D from
      (AlgebraicFunctionFields.V.pImpl (k := AlgebraicNumbers) D).span_eq]
    rfl

theorem algebraicNumbers_16 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] {G : MvPolynomial (Fin 2) AlgebraicNumbers} {x y : Ω} (ne : G ≠ 0)
    (tr : Transcendental AlgebraicNumbers x) (top : AlgebraicNumbers⟮x, y⟯ = ⊤) (zero : aeval ![x, y] G = 0) : TranscendentalFiniteDimensional AlgebraicNumbers Ω := by
  have alg : IsAlgebraic AlgebraicNumbers⟮x⟯ y := by
    by_contra h
    have one : AlgebraicIndependent AlgebraicNumbers ![x] := algebraicIndependent_iff_transcendental.2 tr
    have h' : Transcendental (Algebra.adjoin AlgebraicNumbers (Set.range ![x])) y := by
      rw [← transcendental_adjoin_iff, Matrix.range_cons_empty]
      exact h
    have two := (one.option_iff_transcendental y).2 h'
    have three : AlgebraicIndependent AlgebraicNumbers ![x, y] := by
      convert two.comp ![some 0, none] (by decide) using 1
      ext i
      fin_cases i <;> rfl
    exact ne (algebraicIndependent_iff.1 three G zero)
  have := adjoin.finiteDimensional alg.isIntegral
  have e : AlgebraicNumbers⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective AlgebraicNumbers (by rw [adjoin_simple_adjoin_simple, top]; rfl)
  exact ⟨x, tr, ((equivOfEq e).trans topEquiv).toLinearEquiv.finiteDimensional⟩

theorem andCongrRightTop (T : EffectiveCaseTorsionCondition) : PlaneGenus := fun G => and_congr_right fun vanishingIdealEqIdeal => by
  constructor
  · rintro ⟨Ω, _, _, x, y, g, tr, top, zero, two, gen⟩
    have fn : IsFunctionFieldImpl AlgebraicNumbers Ω := ⟨algebraicNumbers_16 vanishingIdealEqIdeal.ne_zero tr top zero, fun a ha =>
      minpoly.mem_range_of_degree_eq_one AlgebraicNumbers a
        (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers (minpoly.irreducible ha.isIntegral))⟩
    obtain ⟨C, ⟨e⟩⟩ := T.detCastDet AlgebraicNumbers Ω fn
    have h := (T.transport AlgebraicNumbers _ _ e.symm _).1 (T.uniformMordellCountSharpEqRoot AlgebraicNumbers C).2.2.1
    have := submoduleInProof_370 h
    refine ⟨C, e.symm x, e.symm y, fun a => tr (by simpa using a.algHom (e : _ →ₐ[AlgebraicNumbers] Ω)), ?_, e.injective ?_,
      two.trans (((linearIndependentIdentity_4 g).1 gen).eq.trans (genusEqG T.standard h)).le⟩
    · have := congrArg (IntermediateField.map (e.symm : Ω →ₐ[AlgebraicNumbers] C.field)) top
      rw [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] at this
      exact this.trans (AlgHom.fieldRange_eq_top.2 e.symm.surjective)
    · have : (e : _ →ₐ[AlgebraicNumbers] Ω).comp (aeval ![e.symm x, e.symm y]) = aeval ![x, y] := by
        ext i
        fin_cases i <;> simp
      exact ((AlgHom.congr_fun this G).trans zero).trans (map_zero e).symm
  · rintro ⟨C, x, y, tr, top, zero, two⟩
    have h := (T.uniformMordellCountSharpEqRoot AlgebraicNumbers C).2.2.1
    have := submoduleInProof_370 h
    exact ⟨_, _, _, x, y, _, tr, top, zero, two, (linearIndependentIdentity_4 _).2 (genusEqG T.standard h ▸ AlgebraicFunctionFields.V.genusGenus)⟩

end Arithmetic.SmoothCurve
