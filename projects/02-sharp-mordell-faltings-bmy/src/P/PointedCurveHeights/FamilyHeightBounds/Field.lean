import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



namespace fieldInProof_11
open MilnorWood KaehlerDifferential IntermediateField
open scoped LaurentSeries

theorem transcendentalInProof_14 {F : Type} [Field F] (C : SmoothCurve F) (hc : SmoothCurveFieldCondition_2)
    (j : C.field →ₐ[F] F⸨X⸩) (t : C.field) (ht : (j t).order = 1) : Transcendental F t := by
  intro halg
  obtain ⟨c, hc'⟩ := hc F C t halg
  have hC : algebraMap F F⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [← hc', AlgHom.commutes, hC, HahnSeries.order_C] at ht
  exact zero_ne_one ht

theorem mvPolynomialInProof_17 {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (g : DomIntegralIdentityFinFaceData)
    (t : C.field) (ht : Transcendental F t) : CoeffSubfieldCondition F t := by
  have hw := (g.words' F C).1.1
  have : FiniteDimensional F⟮t⟯ C.field := (g.dimensionInProof F C.field hw).1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  exact ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩

theorem rangeEqIdeal (g : DomIntegralIdentityFinFaceData) (matrixInProof_8 : TranscendentalEmbeddingCondition) (mp : NumberFieldSmoothCurveCondition_9) (finrankEqSubmodule : ContainsSpecialLinearTopCondition)
    (psImpl : SmoothCurvePointCondition_2) : NumberFieldSmoothCurveCondition_26 := by
  intro F _ _ C m
  have hw := (g.words' F C).1
  refine ⟨fun x => ?_, fun t ht => ?_⟩
  · obtain ⟨j, hj⟩ := (g.dimensionInProof_6 F C).1 x
    obtain ⟨t, ht⟩ := hj.1
    exact ⟨t, ((psImpl F C x j hj).1 t).2 ht, transcendentalInProof_14 C g.dimensionInProof_14 j t ht⟩
  have hsep := mvPolynomialInProof_17 C g t ht
  have hp := finrankEqSubmodule F C.field hw.1 t m hsep
  refine ⟨hp.1, fun σ s s' t' hm he => ?_⟩
  obtain ⟨d, hd⟩ := ((g.dimensionInProof F C.field hw.1).2.2 t hsep).2 (D F C.field t')
  have hpowImpl : power F m (D F C.field t') = d ^ m • power F m (D F C.field t) := by
    have h2 := hp.2 fun _ => d
    rw [Fin.prod_const] at h2
    rw [← h2, ← hd]
    rfl
  rw [hpowImpl, smul_smul] at he
  have hs : s = s' * d ^ m := hp.1.1 he
  rw [mp F C σ m s t, mp F C σ m s' t', hs, matrixInProof_8 F C.field hw σ m t t' s' d hm ht hd.symm]

end fieldInProof_11

theorem fieldInProof_11 : ArithmeticSmoothCurveCondition_56 := fieldInProof_11.rangeEqIdeal

end Arithmetic.SmoothCurve
