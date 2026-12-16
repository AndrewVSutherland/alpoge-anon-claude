module
public import P.ThetaIntegralModels.ThetaConstants.Siegel
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Height Module

structure Cone where
  θ : Type
  η : Type
  Φ : Type
  A : Type
  [subringInProof_505 : Fintype θ]
  [hSubringIdentity_5 : Fintype η]
  [hFiniteIUnionIdentity : Fintype Φ]
  [specInProof : Fintype A]
  [groupInProof_4 : DecidableEq θ]
  [hPowBoundIdentity : DecidableEq η]
  wt : η → ℕ
  I : Ideal (MvPolynomial (θ ⊕ η) ℤ)
  submoduleIdentity : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I
  k₁ : ℕ
  W : Φ → MvPolynomial (θ ⊕ η) ℤ
  hIsWeightedHomogeneousGt : ∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) k₁
  bound : A → Finset (θ ⊕ η)
  eqn : ∀ α, bound α → MvPolynomial (θ ⊕ η) ℤ
  etaleCoordinatesElimMem : ∀ α i, eqn α i ∈ I
  Δ : A → MvPolynomial (θ ⊕ η) ℤ
  hIsWeightedHomogeneousGt_2 : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) m
  hMatrixDivisibility : ∀ α, (Matrix.of fun i j : bound α => pderiv (j : θ ⊕ η) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))

attribute [instance] Cone.subringInProof_505 Cone.hSubringIdentity_5 Cone.hFiniteIUnionIdentity Cone.specInProof Cone.groupInProof_4 Cone.hPowBoundIdentity

namespace Cone

variable (𝒞 : Cone)

def expBound : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt

def IsPointInProof {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : Pt p (𝒞.θ ⊕ 𝒞.η) S) : Prop :=
  (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit ((aeval x (𝒞.Δ α)).coeff 0)

def depth : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 2) fun _ => 1

def PrimeSubfieldCondition_3 (g e b : ℕ) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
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

def elimValue {g M : ℕ} (hConeEquiv : 𝒞.θ ≃ CharZeroDerivationRankGermData g M) (value : 𝒞.η → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  Sum.elim (fun a => expInProof M τ (hConeEquiv a)) value

def AddSubmonoidModelCondition (g M : ℕ) : Prop :=
  𝒞.k₁ = arithmeticAbelianHeights_2 g ∧
    ∃ (hConeEquiv : 𝒞.θ ≃ CharZeroDerivationRankGermData g M) (hConeEquivFrame : 𝒞.Φ ≃ Frame g M)
      (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
        (∀ G ∈ 𝒞.I, aeval (𝒞.elimValue hConeEquiv (fun y => value y τ) τ) G = 0) ∧
        (∃ α, aeval (𝒞.elimValue hConeEquiv (fun y => value y τ) τ) (𝒞.Δ α) ≠ 0) ∧
        (∃ f, aeval (𝒞.elimValue hConeEquiv (fun y => value y τ) τ) (𝒞.W f) ≠ 0) ∧
        ∀ f, aeval (𝒞.elimValue hConeEquiv (fun y => value y τ) τ) (𝒞.W f) = c * genFinsuppMembership M τ (hConeEquivFrame f)

end Cone

def ConeCondition_3 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ (𝒞 : Cone) (b : ℕ), 𝒞.AddSubmonoidModelCondition g M ∧ 𝒞.PrimeSubfieldCondition_3 g (g * arithmeticAbelianHeights_2 g - 2) b

end Arithmetic.AbelianHeights
