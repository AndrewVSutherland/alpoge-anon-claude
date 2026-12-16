module
public import P.NumberFieldHouses.IdealNormBounds.BlockSize

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

def NumberFieldFinrankCondition_95 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)), NumberFieldPolynomialRankNullData F d θ f Δ co

def NumberFieldPolynomialCondition_20 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumberFieldPolynomialRankNullData F d θ f Δ co → ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧
      (∀ a, intLogHeight (Nf.coeff a) ≤ normFormConstant d * logDiscr_7 F) ∧
      ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))

def NumberFieldPolynomialCondition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumberFieldPolynomialRankNullData F d θ f Δ co → ∀ (ι κ : Type) (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ),
    (∀ i, (ρ i).totalDegree ≤ k) → (∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) →
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, intLogHeight ((ρ' q).coeff a) ≤ B + kappa1 d k * logDiscr_7 F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalDistinct_2 (Δ : 𝓞 F) (k + 1) (ρ i))

def NumberFieldPolynomialCondition_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    NumberFieldPolynomialRankNullData F d θ f Δ co → ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ Δ →
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))

def NumberFieldPolynomialCondition_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    NumberFieldPolynomialRankNullData F d θ f Δ co → Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    Nf.totalDegree ≤ d → (∀ a, intLogHeight (Nf.coeff a) ≤ normFormConstant d * logDiscr_7 F) →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ q, (ρ' q).totalDegree ≤ k) →
    (∀ q a, intLogHeight ((ρ' q).coeff a) ≤ J / (((Q + 1) * blockSize k : ℕ) : ℝ) + kappa1 d k * logDiscr_7 F) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalDistinct_2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSize k) J₀ Q →
    J₀ ≤ J → (((Q + 1) * blockSize k : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * blockSize k : ℕ) : ℝ) * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (intLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ blockSize k < p ∧
      NullSubfieldCondition_2 p n s (blockSize k) ρ' (fun q => τ q.1 + arithmeticInProof_66 k) (fun j => γ j + arithmeticInProof_66 k * k) (mvPolynomialInProof_367 co Nf z u) g
        (fun q => co (z q.1) q.2)

def NumberFieldPolynomialCondition_15 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))),
    NumberFieldPolynomialRankNullData F d θ f Δ co → d ≤ k → 0 < n →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalDistinct_2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ¬ (p : ℤ) ∣ Δ → (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) →
    NullSubfieldCondition_2 p n s (blockSize k) ρ' (fun q => τ q.1 + arithmeticInProof_66 k) (fun j => γ j + arithmeticInProof_66 k * k) (mvPolynomialInProof_367 co Nf z u) g
        (fun q => co (z q.1) q.2) →
    NullSubfieldCondition_5 p n s k σ z ρ u g τ γ

end Arithmetic
