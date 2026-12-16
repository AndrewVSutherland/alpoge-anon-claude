module
public import P.NumberFieldHouses.CandidateOrderBounds.NumberFieldLmulCharpolyCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.modularFormCard

def maxCandidateOrder (q t : ℕ) : ℕ := 6 * q * (t + 1)
def cardMaxCandidateOrder (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def arithmeticAbelianHeights_8 (s m κ d q t : ℕ) : ℕ := cardInProof d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
def sizeMvPolynomial (cF : ℕ → ℕ → ℕ → ℕ) (s m d q t J₀ Q : ℕ) : ℕ :=
  (3 * submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d + 2 * Q + 1) * cF d q (maxCandidateOrder q t) + J₀ + Q + 1

def betaInProof (q r : ℕ) (h o A J : ℝ) (w : IhCases r → ℝ) (x : IhCases r) : ℝ :=
  if x = IhCases.polynomialMvPolynomial_4 ∨ x = IhCases.valuationEqSubring then (h + o) / J
  else if x = IhCases.beta then (q * h - A + o) / (r * J)
  else if x = IhCases.sMemEval then (A + o) / J else w x

def arithmeticInProof_25 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * submoduleMaxBeta_2 q m + 9 * d * q) * h

def MaxCandidateOrderInlCondition : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤ (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ (betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h) w) 0 ∧
    inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ (betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h) w) 0 +
        1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤
      submoduleInProof_77 s (cardMaxCandidateOrder s q t) m *
        (d * (submoduleMaxBeta_2 q m * (h - o) + (1 - 2 / (maxCandidateOrder q t : ℝ)) * A - N - o) / arithmeticInProof_25 d q m h)

def MaxCandidateOrderInlCondition_2 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o → 8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ (betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h) w) j ∧
      inlInProof_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ (betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h) w) j +
          1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤
        submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j * (d * (h - o) / arithmeticInProof_25 d q m h)

def CardMaxCandidateOrderCondition : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j ≤ arithmeticAbelianHeights_8 s m κ d q t) ∧
    Fintype.card (IhCases (maxCandidateOrder q t)) ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ 5 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ d + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧
    m + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧ q + (maxCandidateOrder q t) ^ 4 + submoduleMaxBeta_2 q m + 1 ≤ arithmeticAbelianHeights_8 s m κ d q t ∧
    2 ≤ maxCandidateOrder q t ∧ 5 * s + 2 ≤ cardMaxCandidateOrder s q t ∧
    10 * d * (2 * submoduleMaxBeta_2 q m + 9 * d * q) ≤ arithmeticAbelianHeights_8 s m κ d q t

def PrimeCharPCondition_16 : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (hNeBoundedDegree R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def NumberFieldMvPolynomialCondition_56 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, varLocalHeight (G.coeff c) ≤ o) → r * intLogHeight s₀ ≤ o → intLogHeight n₀ ≤ o → intLogHeight M ≤ o →
    ∀ i c, varLocalHeight ((hNeBoundedDegree (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

def NumberFieldPrimeCondition_27 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q r m K' : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p K)) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (L : LocalResolutionData p K d q),
    (∀ i, L.natDegreeIdentity i = map (σ i) G) → (∀ i, L.wittVector_61 i = ![(s₀ : WittVector p K), n₀, M]) →
    (fun x : Fin 5 × Fin d => eval₂ ((WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_34 d r m))).comp (σ x.2))
        (fun y => aevalIdentity p (arithmeticInProof_34 d r m) K (y, x.2)) (hNeBoundedDegree (𝓞 F) r K' G s₀ n₀ M x.1)) =
      evalWittVector_4 p K d r m (L.evalEqZero_4 r K')

def NumberFieldPrimeCondition_26 : Prop :=
  PrimeMvPolynomialCondition_16 → ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d q : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) →
    ∀ (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
      G.IsHomogeneous q → Δ = rangeCoeff G 0 1 * wittVectorSubfield_16 →
      u * polynomialInProof_7 G + w * Polynomial.derivative (polynomialInProof_7 G) = Polynomial.C wittVectorSubfield_16 →
      ¬ (p : ℤ) ∣ s₀ * n₀ * M * Algebra.norm ℤ Δ →
      ∃ L : LocalResolutionData p (ResidueGeometry.PrimeFieldClosure p) d q, (∀ i, L.natDegreeIdentity i = map (σ i) G) ∧
        ∀ i, L.wittVector_61 i = ![(s₀ : WittVector p (ResidueGeometry.PrimeFieldClosure p)), n₀, M]

def NumberFieldPrimeCondition_32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d r m : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (z : IhCases r → 𝓞 F) (e : Fin d → ℕ),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) →
    ¬ (p : ℤ) ∣ Algebra.norm ℤ (z IhCases.polynomialMvPolynomial_4) →
    ev (ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_34 d r m) (fun x => σ x.2 (z x.1))
      (grpOver p (arithmeticInProof_34 d r m) (ResidueGeometry.PrimeFieldClosure p) (∏ i, X (IhCases.polynomialMvPolynomial_4, i) ^ e i)) ≠ 0

def MaxCandidateOrderCondition : Prop :=
  ∀ cF : ℕ → ℕ → ℕ → ℕ, NumberFieldLmulCharpolyCondition cF → CardPrimeCondition → PrimeMvPolynomialCondition_16 → ∀ s m κ d q t J₀ Q : ℕ, 1 ≤ d → 3 ≤ q →
    PrimeInfiniteCondition_2 q s (cardMaxCandidateOrder s q t) m κ →
    NumberFieldFinrankCondition_11 d (IhCases (maxCandidateOrder q t)) (Fin 5) (m + 1) (d + 1) (arithmeticAbelianHeights_8 s m κ d q t) J₀ Q →
    NumberFieldFinrankCondition_23 d q (1 / (t + 1)) (sizeMvPolynomial cF s m d q t J₀ Q)

def ArithmeticCondition_37 : Prop :=
  MaxCandidateOrderInlCondition → MaxCandidateOrderInlCondition_2 → CardMaxCandidateOrderCondition → PrimeCharPCondition_16 → NumberFieldMvPolynomialCondition_56 → NumberFieldPrimeCondition_27 → NumberFieldPrimeCondition_26 → NumberFieldPrimeCondition_32 → MaxCandidateOrderCondition

end Arithmetic.BinaryForms
