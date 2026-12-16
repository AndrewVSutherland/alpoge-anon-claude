import P.ArithmeticMiyaokaYau.SmoothCurveCharts.IteratedPreimage

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.fibreProper
open CategoryTheory AlgebraicGeometry SmoothCurve Limits
open scoped TensorProduct

theorem iteratedPreimageIsPullback {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [LocallyOfFiniteType f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (Limits.pullback.snd f o) y 0)
    {B : Type} [CommRing B] [Algebra A B] (a : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion a]
    (ha : a ≫ f = spec (algebraMap A B)) (k : Type) [Field k] [IsAlgClosed k] [Algebra A k] (q : Ideal (k ⊗[A] B))
    (hq : q.IsPrime) : DepTauCardDepData k q := by
  obtain ⟨j, _, hj, -⟩ := iteratedPreimage (IsPullback.of_hasPullback f (spec (algebraMap A k))) a ha
  exact cNePolynomial _ j hj ⟨q, hq⟩ (h k _ _)

theorem isReducedInProof {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [IsProper f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (Limits.pullback.snd f o) y 0) :
    GeometricallyReduced f := by
  refine geometricallyReduced_2 f fun B _ _ a _ ha K _ _ => ?_
  have := rootIsReduced (iteratedPreimageIsPullback f h a ha (AlgebraicClosure K))
  have := isReduced_of_injective _
    (Algebra.TensorProduct.cancelBaseChange A K (AlgebraicClosure K) (AlgebraicClosure K) B).injective
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := K) (A := AlgebraicClosure K))
    (Algebra.TensorProduct.includeRight_injective (algebraMap K (AlgebraicClosure K)).injective)

end Arithmetic.Parshin.SchemeSetting.fibreProper
