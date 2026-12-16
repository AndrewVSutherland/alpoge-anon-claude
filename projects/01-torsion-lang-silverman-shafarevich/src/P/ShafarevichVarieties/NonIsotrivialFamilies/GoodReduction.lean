import P.ShafarevichVarieties.NonIsotrivialFamilies.Hyperbolic

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace SmoothHypersurfaces.Quantitative

def GoodReduction {n : ℕ} {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (F : MvPolynomial (Fin n) K) : Prop := ∃ (a : Kˣ) (g : GL (Fin n) K)
  (F₀ : MvPolynomial (Fin n) (v.valuation K).valuationSubring),
    map (v.valuation K).valuationSubring.subtype F₀ = C (a : K) * subst g.val F ∧ IsSmoothForm F₀

def SzpiroImpl : Prop := ∀ (n d r : ℕ), 3 ≤ d → ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K), F.IsHomogeneous d →
    (∀ v ∉ S, GoodReduction v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
      Height.logHeight₁ ((C (a : K) * subst g.val F).coeff α) ≤
        c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|)

def NumberFieldHeightOneSpectrum_2 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (MvPolynomial (Fin n) K), ∀ F : MvPolynomial (Fin n) K,
    F.IsHomogeneous d → (∀ v ∉ S, GoodReduction v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), C (a : K) * subst g.val F ∈ T

def CharZeroIsAlgClosedCondition_25 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (T : Finset Ω),
  ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ F : MvPolynomial (Fin n) (Subring.closure (T : Set Ω)), F.IsHomogeneous d →
    IsSmoothForm F → ∃ g : GL (Fin n) Ω, subst g.val (map (Subring.subtype _) F) ∈ s

end SmoothHypersurfaces.Quantitative
