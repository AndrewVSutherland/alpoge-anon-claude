import Mathlib
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineSpaceCoordinates
import R.BlowupsOfSchemes.AffineSpaceCharts.SmoothCoordinateCodimension

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

def SmoothPullbackHasLocalAmbientEmbedding : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (pXImpl : X ⟶ Spec (CommRingCat.of k)) (pYImpl : Y ⟶ Spec (CommRingCat.of k))
    (pAImpl : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth pAImpl]
    [LocallyOfFiniteType pAImpl] [QuasiCompact pAImpl]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ pAImpl = pXImpl →
    ∀ (M c : ℕ) (ρ : A ⟶ affineSpaceIndexedBy k (ULift.{u} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ affineSpaceIndexedByToSpec k (ULift.{u} (Fin M)) = pAImpl →
      HasSmoothCoordCodim (affineSpaceIndexedByToSpec k (ULift.{u} (Fin M))) ρ c →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ pXImpl = pYImpl →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (pAImpl_2 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth pAImpl_2 ∧ LocallyOfFiniteType pAImpl_2 ∧ QuasiCompact pAImpl_2 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ pAImpl = pAImpl_2 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ N₀ : ℕ, r ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
              ∃ σ : A' ⟶ affineSpaceIndexedBy k (ULift.{u} (Fin (M + N))),
                IsClosedImmersion σ ∧
                σ ≫ affineSpaceIndexedByToSpec k (ULift.{u} (Fin (M + N))) = pAImpl_2 ∧
                HasSmoothCoordCodim
                  (affineSpaceIndexedByToSpec k (ULift.{u} (Fin (M + N)))) σ (c + (N - r))

end FunctorialResolution

end
