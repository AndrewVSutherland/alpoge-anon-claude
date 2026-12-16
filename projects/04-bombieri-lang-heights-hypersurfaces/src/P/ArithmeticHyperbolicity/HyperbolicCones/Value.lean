import P.BombieriLangHeights.HeightTransferSites.Site
import P.ArithmeticHyperbolicity.HyperbolicCones.Cone

noncomputable section

namespace Arithmetic.Brody

open MvPolynomial NumberField Module Height IsDedekindDomain Filter V.EffectiveForm HeightTransfer Hyperbolic

variable {M r s : ℕ}

def eNNReal_2 (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : ENNReal :=
  limsup (fun m : ℕ => X.n.factorial * (Module.rank ℚ (Submodule.span ℚ {f | X.WittVectorMvPolynomialCondition B m 0 f})).toENat /
    (m : ENNReal) ^ X.n) atTop

def CharZeroCondition {N : ℕ} (S : Set (Space N)) (c : ℝ) : Prop := ∀ f : ℂ → Space N, DifferentiableOn ℂ f (Metric.ball 0 1) →
  (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ S) → measurableEqCons (f 0) (deriv f 0) ≤ c

def value {R : Type} [CommRing R] (θ : R) (y : Fin (M + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : R :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim θ y) P

def IsForm (g e : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : Prop :=
  P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧ Bounded g P

def cone {R : Type} [CommRing R] (θ : R) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ (∀ i, value θ y (E i) = 0) ∧ ∃ j, value θ y (B j) ≠ 0}

def boundary {F : Type} [Field F] [NumberField F] (θ : F) (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (e : Fin r → ℕ) (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (value θ y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

variable (G : ℕ → ℕ)

def MvPolynomialDataCondition_18 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), Data g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : Site M, 0 < X.n → Specialises X.x y → (∀ ρ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      1 ≤ g * eNNReal_2 X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + count B e y + Real.log |(discr F : ℝ)|)

def MvPolynomialIsFormCondition_2 : Prop := ∀ (g M r s : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ), M + r ≤ g → (∀ i, IsForm g (a i) (E i)) →
  (∀ j, IsForm g (e j) (B j)) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F),
    Exceptional g ![(θ : F)] → CharZeroCondition (cone (σ θ) E B) g → ∀ y ∈ cone (θ : F) E B,
      logHeight y ≤ G (g + finrank ℚ F) * (1 + boundary (θ : F) B e y + Real.log |(discr F : ℝ)|)

def ExplicitInequalitiesImpl : Prop := Computable (jump^[2] const) ∧ MvPolynomialDataCondition_18 (jump^[2] const) ∧ MvPolynomialIsFormCondition_2 (jump^[2] const)

end Arithmetic.Brody
