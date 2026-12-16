import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IntegralAt

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {ι : Type} {c : MatrixLinearIndependentCondition A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

structure IsCompositumAlgebraMapCondition (c : MatrixLinearIndependentCondition A.X ι) (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left) : Prop where
  proper : IsProper G.hom
  flat : Flat G.hom
  specIdentity : IsPullback j A.X.hom G.hom (specMapImpl O.subtype)
  points : ∀ (F : Type) [Field F] (i : K →+* F) (R : Subring F) [IsLocalRing R] (P : Pt A i), (∀ a ∈ O, i a ∈ R) →
    ((∃ Q : Spec (.of R) ⟶ G.left, specMapImpl R.subtype ≫ Q = P.xIdentity_2 ≫ j) ↔
      ∃ x, c.AevalIdentityCondition P.xIdentity_2 x ∧ GeneratesInProof R x 1)
  valuationConditionIff : ∀ y : G.left, ∃ (U : G.left.Opens) (k : ι) (φ : MvPolynomial ι O →+* Γ(G.left, U)), y ∈ U ∧
    IsAffineOpen U ∧ Function.Surjective φ ∧ j ⁻¹ᵁ U = c.domain k ∧ ∀ (F : Type) [Field F] (i : K →+* F) (P : Pt A i) x,
      c.AevalIdentityCondition P.xIdentity_2 x → x k = 1 → ∀ p, ev (P.xIdentity_2 ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p

open MonObj in
def OverSpecCondition (j : A.X.left ⟶ G.left) (d : G ⊗ G ⟶ G) : Prop := ∀ {T : Over (Spec (.of K))} (P Q : T ⟶ A.X)
  (s : T.left ⟶ (G ⊗ G).left), s ≫ (fst G G).left = P.left ≫ j → s ≫ (snd G G).left = Q.left ≫ j →
    s ≫ d.left = (P / Q).left ≫ j

end ExplicitAbelianVarieties
