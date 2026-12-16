module
public import P.ThetaNullHeights.SiegelMatrices.ArithmeticAbelianHeightsCondition
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.Cone

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace Cone

variable (𝒞 : Cone)

def CardEqnCondition (s : ℕ) : Prop :=
  ∃ (rangeEqTop : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (q : 𝒞.η → Polynomial (MvPolynomial 𝒞.θ ℤ)),
    Ideal.span (rangeEqTop : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I ∧ rangeEqTop.card ≤ s ∧
    (∀ G ∈ rangeEqTop, G.totalDegree ≤ s ∧ ∀ a, |G.coeff a| ≤ s) ∧
    (∀ y, (q y).Monic ∧ (q y).eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I ∧
      (q y).natDegree ≤ s ∧
      ∀ k, ((q y).coeff k).totalDegree ≤ s ∧ ∀ a, |((q y).coeff k).coeff a| ≤ s) ∧
    Fintype.card 𝒞.θ ≤ s ∧ Fintype.card 𝒞.η ≤ s ∧ Fintype.card 𝒞.Φ ≤ s ∧ Fintype.card 𝒞.A ≤ s ∧
    (∀ y, 𝒞.wt y ≤ s) ∧ 𝒞.k₁ ≤ s ∧
    (∀ f, (𝒞.W f).totalDegree ≤ s ∧ ∀ a, |(𝒞.W f).coeff a| ≤ s) ∧
    (∀ α, (𝒞.Δ α).totalDegree ≤ s ∧ ∀ a, |(𝒞.Δ α).coeff a| ≤ s) ∧
    (∀ α i, (𝒞.eqn α i).totalDegree ≤ s ∧ ∀ a, |(𝒞.eqn α i).coeff a| ≤ s)

def PrimeSubfieldCondition_5 (g e b : ℕ) (p₀ : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ d < p →
    ∀ x : Fin d → Pt p (𝒞.θ ⊕ 𝒞.η) (ResidueGeometry.PrimeFieldClosure p), (∀ j, 𝒞.IsPointInProof (x j)) →
      ∃ P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.expBound v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (ResidueGeometry.PrimeFieldClosure p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.IsPointInProof y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (ResidueGeometry.PrimeFieldClosure p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (ResidueGeometry.PrimeFieldClosure p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t ^ 𝒞.expBound l * y l) (P f) =
              ev (ResidueGeometry.PrimeFieldClosure p) _ y (P f)

theorem coneInProof_44 {g e b : ℕ} {p₀ : ℕ → ℕ} (h : 𝒞.PrimeSubfieldCondition_5 g e b p₀) :
    𝒞.PrimeSubfieldCondition_3 g e b := fun d => ⟨p₀ d, fun p _ hp => h d p hp⟩

end Cone

def ConeCondition_14 (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, 𝒞.AddSubmonoidModelCondition g M ∧ 𝒞.CardEqnCondition (s g M) ∧
      𝒞.PrimeSubfieldCondition_5 g (g * arithmeticAbelianHeights_2 g - 2) (b g M) (p₀ g M)

def ComputableConeConditionCondition : Prop :=
  ∃ (M₀ : ℕ → ℕ) (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ),
    Computable M₀ ∧ Computable₂ s ∧ Computable₂ b ∧
      Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2) ∧ ConeCondition_14 M₀ s b p₀

theorem coneCondition_19 {M₀ : ℕ → ℕ} {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ}
    (h : ConeCondition_14 M₀ s b p₀) : ConeCondition_3 := by
  intro g hg
  obtain ⟨hpos, h'⟩ := h g hg
  refine ⟨M₀ g, hpos, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, hθ, -, hS⟩ := h' M hM hdvd
  exact ⟨𝒞, b g M, hθ, 𝒞.coneInProof_44 hS⟩


def ConeCondition_4 (M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → MatrixSiegelCondition_82 g M

theorem coneInProof_42 {M₀ : ℕ → ℕ} (h : ConeCondition_4 M₀) : ArithmeticAbelianHeightsCondition_30 :=
  fun g hg => ⟨M₀ g, (h g hg).1, (h g hg).2⟩

end Arithmetic.AbelianHeights
