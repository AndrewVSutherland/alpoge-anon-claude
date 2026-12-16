import P.ShafarevichVarieties.GoodReductionOfForms.Torsion
import P.ShafarevichVarieties.ComputableSearch.Cond

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase

namespace ProjectiveVarieties.EffectiveCaseImpl

def LowStepFtopData (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * SmoothHypersurfaces.EffectiveCase.cond S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ IsSaturated (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * SmoothHypersurfaces.EffectiveCase.cond S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), IdealMvPolynomialCutMoveData n d a b I → MvPolynomialIsHomogeneousCondition_13 I →
      (∀ v ∉ S, GoodReductionImpl n d a b (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def TorsionImpl : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → LowStepFtopData a 0 fun N d r => (2 * r) ^ G (N + d + a)

def ProjectiveVarietiesCondition_9 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → LowStepFtopData a b fun N d r => G (N + d + a + b + r)

end ProjectiveVarieties.EffectiveCaseImpl
