module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.Cone
public import P.ThetaIntegralModels.GenericSmoothness.ExpIdealCondition
public import P.ThetaNullHeights.SiegelMatrices.ComapSubmodule

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g : ℕ}

def FractionRingSubalgebraOpensCarrier (g : ℕ) : Type := FractionRing (subalgebraOpens g)

instance FractionRingSubalgebraOpensCarrier.instFieldInProof : Field (FractionRingSubalgebraOpensCarrier g) := inferInstanceAs (Field (FractionRing (subalgebraOpens g)))

instance FractionRingSubalgebraOpensCarrier.instSubalgebraOpens : Algebra (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) :=
  inferInstanceAs (Algebra (subalgebraOpens g) (FractionRing (subalgebraOpens g)))

instance FractionRingSubalgebraOpensCarrier.instIsFractionRingSubalgebraOpens : IsFractionRing (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) :=
  inferInstanceAs (IsFractionRing (subalgebraOpens g) (FractionRing (subalgebraOpens g)))

instance FractionRingSubalgebraOpensCarrier.instAlgebraInProof : Algebra ℂ (FractionRingSubalgebraOpensCarrier g) :=
  ((algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)).comp (algebraMap ℂ (subalgebraOpens g))).toAlgebra

instance FractionRingSubalgebraOpensCarrier.instSubalgebraOpens_2 : IsScalarTower ℂ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance FractionRingSubalgebraOpensCarrier.instAlgebraInProof_3 : Algebra ℚ (FractionRingSubalgebraOpensCarrier g) :=
  ((algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)).comp (algebraMap ℚ (subalgebraOpens g))).toAlgebra

instance FractionRingSubalgebraOpensCarrier.instSubalgebraOpens_3 : IsScalarTower ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def SubalgebraOpensAlgebraMapCondition (d : ℕ) (x : FractionRingSubalgebraOpensCarrier g) : Prop :=
  ∃ (e : ℕ) (P Q : subalgebraOpens g), Q ≠ 0 ∧ MatrixOpensCondition (d + e) P ∧ MatrixOpensCondition e Q ∧
    x * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) Q = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) P

namespace Cone

variable (𝒞 : Cone)

abbrev subalgebraInProof_17 : Type := MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ ⧸ 𝒞.I

abbrev zMod_22 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : 𝒞.subalgebraInProof_17 := Ideal.Quotient.mk 𝒞.I G

abbrev LocalizationAwayCarrier (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : Type := Localization.Away (𝒞.zMod_22 u)

def idealMvPolynomial_14 {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) u - MvPolynomial.C ω}

abbrev elimValueValue {M : ℕ} (hConeEquiv : 𝒞.θ ≃ CharZeroDerivationRankGermData g M) (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  𝒞.elimValue hConeEquiv (fun y => value y τ) τ

end Cone

structure ConeConeFrameData (g M : ℕ) where
  cone : Cone
  hConeEquiv : cone.θ ≃ CharZeroDerivationRankGermData g M
  hConeEquivFrame : cone.Φ ≃ Frame g M
  value : cone.η → Matrix (Fin g) (Fin g) ℂ → ℂ
  c : ℕ
  ofRealPosDef : 0 < c
  k₁_eq : cone.k₁ = arithmeticAbelianHeights_2 g
  cardBoundBGt : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
    (∀ G ∈ cone.I, aeval (cone.elimValueValue hConeEquiv value τ) G = 0) ∧
    (∃ α, aeval (cone.elimValueValue hConeEquiv value τ) (cone.Δ α) ≠ 0) ∧
    (∃ f, aeval (cone.elimValueValue hConeEquiv value τ) (cone.W f) ≠ 0) ∧
    ∀ f, aeval (cone.elimValueValue hConeEquiv value τ) (cone.W f) = c * genFinsuppMembership M τ (hConeEquivFrame f)
  ρ : MvPolynomial (cone.θ ⊕ cone.η) ℤ →+* FractionRingSubalgebraOpensCarrier g
  hRingHomEqCone : RingHom.ker ρ = cone.I
  hInlEqAlgebraMap : ∀ a, ρ (X (Sum.inl a)) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_5 M (hConeEquiv a))
  hConeEqAlgebraMap : ∀ f, ρ (cone.W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M (hConeEquivFrame f))
  D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  isWeightedHomogeneousCone_2 : ∀ E, (D E).IsWeightedHomogeneous cone.expBound (g + 2)
  hAlgebraMapIdentity : ∀ E, ρ (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E)
  root : MvPolynomial (cone.θ ⊕ cone.η) ℤ
  rootIsWeightedHomogeneous : root.IsWeightedHomogeneous cone.expBound 0
  hRootEqAlgebraMap : ρ root = algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M)
  r : ℕ
  ch : Fin r → MvPolynomial (cone.θ ⊕ cone.η) ℤ
  isWeightedHomogeneousCone : ∀ k, (ch k).IsWeightedHomogeneous cone.expBound (4 ^ g)
  integerInProof_7 : ∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ,
    (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
      ρ (ch k) = ∑ σ, (n σ : FractionRingSubalgebraOpensCarrier g) *
        algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1
  hConeNotMem : ∀ k, ch k ∉ cone.I
  mvPolynomialCone : ∀ F ∈ subalgebraSubalgebraOpens g M, ∃ (n : ℕ) (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ),
    0 < n ∧ ρ G = n * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F
  powMemI : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) k, ∃ (m : ℕ) (F : subalgebraOpens g),
    F ∈ subalgebraSubalgebraOpens g M ∧ ρ G * ρ (ch k) ^ m = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F
  mvPolynomialCone_2 : ∀ (G : MvPolynomial (cone.θ ⊕ cone.η) ℤ) d,
    G.IsWeightedHomogeneous cone.expBound d → SubalgebraOpensAlgebraMapCondition d (ρ G)
  N₀ : ℕ
  hValuePos_11 : 0 < N₀
  smooth : ∀ N : ℕ, N₀ ∣ N → ∀ k, Algebra.Smooth ℤ (cone.LocalizationAwayCarrier (C (N : ℤ) * ch k))
  existsMatrixElim : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun f =>
    algebraMap cone.subalgebraInProof_17 (cone.LocalizationAwayCarrier (C (N : ℤ) * ch k)) (cone.zMod_22 (cone.W f))) = ⊤
  submoduleEqTop_4 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.span (Set.range fun E =>
    algebraMap cone.subalgebraInProof_17 (cone.LocalizationAwayCarrier (C (N : ℤ) * ch k)) (cone.zMod_22 (D E))) = ⊤
  partDerivative : ∀ N : ℕ, N₀ ∣ N → ∀ k f, cone.W f ∉ cone.I →
    PDerivationLifts.PartDerivationExpandOnFunData ℤ (fun s => algebraMap cone.subalgebraInProof_17 (cone.LocalizationAwayCarrier (C (N : ℤ) * ch k))
      (cone.zMod_22 (X (Sum.inl (hConeEquiv.symm (hConeEquivFrame f s))))))
      (algebraMap cone.subalgebraInProof_17 (cone.LocalizationAwayCarrier (C (N : ℤ) * ch k)) (cone.zMod_22 (cone.W f)))
  Φ : Polynomial ℤ
  monicInProof_3 : Φ.Monic
  hPolynomialMemCone : Polynomial.aeval root Φ ∈ cone.I
  primeCastRingHom : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → (Φ.map (Int.castRingHom (ZMod p))).Separable
  k₁ : Fin r
  k₂ : Fin r
  fibre : ∀ p : ℕ, p.Prime → ¬p ∣ N₀ → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
    Polynomial.aeval ω Φ = 0 →
    (cone.idealMvPolynomial_14 root ω).IsPrime ∧
    (∀ k', ch k' ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ cone.idealMvPolynomial_14 root ω) ∧
    (∀ f, cone.W f ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (cone.W f) ∉ cone.idealMvPolynomial_14 root ω) ∧
    (∀ E, D E ∉ cone.I → MvPolynomial.map (Int.castRingHom k) (D E) ∉ cone.idealMvPolynomial_14 root ω) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (cone.θ ⊕ cone.η) k ⧸ cone.idealMvPolynomial_14 root ω)
      [Ideal.Quotient.mk (cone.idealMvPolynomial_14 root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
        Ideal.Quotient.mk (cone.idealMvPolynomial_14 root ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))]
  hConeNotMem_2 : ∀ α, ∃ k f E, cone.W f ∉ cone.I ∧ D E ∉ cone.I ∧ ch k * D E * cone.W f ∣ cone.Δ α
  xMemIdeal : ∀ k f E,
    C (N₀ : ℤ) * ch k * D E * cone.W f ∈ (cone.I ⊔ Ideal.span (Set.range cone.Δ)).radical

def ConeCondition_9 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → Nonempty (ConeConeFrameData g M)

theorem ConeConeFrameData.coneInProof_24 {M : ℕ} (T : ConeConeFrameData g M) : T.cone.AddSubmonoidModelCondition g M :=
  ⟨T.k₁_eq, T.hConeEquiv, T.hConeEquivFrame, T.value, T.c, by exact_mod_cast T.ofRealPosDef.ne', T.cardBoundBGt⟩

end Arithmetic.AbelianHeights
