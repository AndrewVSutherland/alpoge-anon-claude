import P.ShafarevichVarieties.GeneralTypeCase.Local

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase ProjectiveVarieties.GeneralTypeCase

namespace ProjectiveVarieties.GeneralCase

def General : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = (2 * finrank ℚ K) ^ G (N + d) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), IsGeneral n d I → GoodOutside n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsFunctionField (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * SmoothHypersurfaces.EffectiveCase.cond S) ∧
  (∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * SmoothHypersurfaces.EffectiveCase.cond S) ∧
    ∀ I, IsGeneral n d I → GoodOutside n S I → ∃ J ∈ T, Birational K I J) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * SmoothHypersurfaces.EffectiveCase.cond S) ∧
    ∀ I, IsRigid n d I → GoodOutside n S I → ∃ J ∈ T, Isomorphic I J

end ProjectiveVarieties.GeneralCase
