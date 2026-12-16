import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace wordsSubalgebra

theorem valuationIff_60 (b : IndependentGeneratorDimensionData) (hvImpl : CardFilterCardCondition) {F : Type} [Field F] (C : SmoothCurve F)
    (Δ : Set C.X) (f : C.field) :
    (∀ y ∈ Δ, VanishesAt y f) ↔ ∀ Q ∈ valuationSubringFunctionField Δ, Q.valuation f < 1 := by
  obtain ⟨-, e, he⟩ := b.dimensionInProof_2 F C
  constructor
  · rintro h Q ⟨y, hy, hQ⟩
    exact ((hvImpl F C y Q hQ).1 f).1 (h y hy)
  · intro h y hy
    exact ((hvImpl F C y (e y).1 (he y).1).1 f).2 (h _ ⟨y, hy, (he y).1⟩)

end wordsSubalgebra

theorem wordsSubalgebra : GenusConditionCondition_10 := by
  intro b hquotInProof sigmaInProof_5 isWeightedHomogeneous_33 fieldInProof_17 hvImpl fieldInProof_18 fieldInProof_20 F _ _ P w O hO
  obtain ⟨logHeightInProof_9, -, hgen, -⟩ := b.words' F P.C
  refine ⟨fun j I hg hj hI => ?_, fun u f hP => ?_⟩
  · have hIT : ∀ f (a : regularOff j), j f = a.1 →
        (a ∈ I ↔ ∀ Q ∈ valuationSubringFunctionField (P.Δ : Set P.C.X), Q.valuation f < 1) := by
      intro f a hfaImpl
      rw [hI f a hfaImpl]
      exact wordsSubalgebra.valuationIff_60 b hvImpl P.C _ f
    constructor
    · intro hG
      exact hquotInProof F P.C.field P.C.genus w O j hO hgen hj.1 _ I hIT (fieldInProof_18 F P w O j hO hj hG)
    · intro hD
      exact fieldInProof_20 F P w O j hO hj (sigmaInProof_5 F P.C.field P.C.genus w O j hO hgen hj.1 hg _ I hIT hD)
  · obtain ⟨hu, tendstoAtTop_26, hmonImpl, hdivImpl⟩ := hP
    obtain ⟨j, hj⟩ := (b.dimensionInProof_6 F P.C).1 P.x
    have hordImpl : (j u).order < 0 := by
      by_contra h
      exact tendstoAtTop_26 ((hj.2 u).1 (not_lt.1 h))
    have htrImpl : Transcendental F u := by
      intro halg
      obtain ⟨c, hc⟩ := logHeightInProof_9.2 u halg
      apply tendstoAtTop_26
      rw [← hc]
      refine (hj.2 _).1 ?_
      rw [AlgHom.commutes]
      have hC : (algebraMap F (LaurentSeries F)) c = HahnSeries.C c := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      rw [hC, HahnSeries.order_C]
    have h0 : AlgebraMapRangeCondition F P.C.field 0 := ((isWeightedHomogeneous_33 F P.C.field).1 u htrImpl hu).1
    have hg0 : P.C.genus = 0 := by
      have e1 := ((b.dimensionInProof_7 F P.C.field).1 _).1 hgen
      have e2 := ((b.dimensionInProof_7 F P.C.field).1 _).1 h0
      exact e1.2.symm.trans e2.2
    have hPolynomial : ∀ p : Polynomial F, f ∣ p ↔
        ∀ Q ∈ valuationSubringFunctionField (P.Δ : Set P.C.X), Q.valuation (Polynomial.aeval u p) < 1 := fun p =>
      (hdivImpl p).trans (wordsSubalgebra.valuationIff_60 b hvImpl P.C _ _)
    rw [← fieldInProof_17 F P.C.field P.C.genus w O j hO hgen hj.1 hg0 _ u f hu hordImpl hmonImpl hPolynomial]
    exact ⟨fieldInProof_18 F P w O j hO hj, fieldInProof_20 F P w O j hO hj⟩

end Arithmetic.SmoothCurve
