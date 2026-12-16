module
public import P.ThetaNullHeights.GradedReductionModels.ConeConditionCondition
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial PDerivationLifts

namespace Cone

variable (𝒞 : Cone)

def PolynomialMvPolynomialCondition_15 (c : ℕ) : Prop :=
  ∃ q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ),
    (∀ y, 𝒞.wt y = 0 →
      (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) ∧
    ∑ y with 𝒞.wt y = 0, (q y).natDegree ≤ c

def RootMvPolynomialCondition_2 (g e b p₁ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ),
    root.IsWeightedHomogeneous 𝒞.expBound 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₁ < p → (q.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p))).Separable ∧
      ∀ ω : ResidueGeometry.PrimeFieldClosure p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : UltrafilterTendstoTendstoCharZero (ResidueGeometry.PrimeFieldClosure p)) (𝒜 : GenIndexLocRedData 𝒮),
          Nonempty (𝒞.ConeIdealMvPolynomialToBaseData (𝒞.idealMvPolynomial_16 root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.expBound p = (p * e + b : ℕ)

structure PrimeDepthHomogeneousRootData {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → Pt p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ) (P : 𝒞.Φ → idealMvPowerSeries k 𝒞.depth) : Prop where
  homogeneous : ∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.expBound v.1.1 * p ^ v.1.2) w
  factorialBound_2 : ∀ f, weightedTotalDegree (fun v => v.1.2) (P f) ≤ g
  exists_ne_zero : ∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0
  cross : ∀ (S : Type) [CommRing S] [Algebra k S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsPointInProof y →
    ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')
  scale : ∀ (S : Type) [CommRing S] [Algebra k S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsPointInProof y →
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev k _ (fun l => t ^ 𝒞.expBound l * y l) (P f) = ev k _ y (P f)

end Cone

namespace ExplicitInequalitiesImpl

def maxInProof_11 (p₁ b c : ℕ) : ℕ := max p₁ (b + c)

def maxInProof_57 (p₁ b s : ℕ) : ℕ := maxInProof_11 p₁ b (s * s)

def ConeCondition_13 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ c : ℕ), 0 < g → 𝒞.RootMvPolynomialCondition_2 g e b p₁ →
    𝒞.PolynomialMvPolynomialCondition_15 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.PrimeSubfieldCondition_5 g e b' fun _ => p₀ p₁ b' c

def ConeCondition_11 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' p₁ s : ℕ), 0 < g → 𝒞.RootMvPolynomialCondition_2 g e b p₁ →
    𝒞.CardEqnCondition s → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.PrimeSubfieldCondition_5 g e b' fun _ => p₀ p₁ b' s

def ConeCondition_15 (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b b' c : ℕ) (p₁ : ℕ → ℕ), 𝒞.PrimeSubfieldCondition_5 g e b p₁ →
    𝒞.PolynomialMvPolynomialCondition_15 c → b ≤ b' → b = b' ∨ 0 < b ∨ g < e →
      𝒞.PrimeSubfieldCondition_5 g e b' fun d => p₀ (p₁ d) b' c

end ExplicitInequalitiesImpl

end Arithmetic.AbelianHeights
