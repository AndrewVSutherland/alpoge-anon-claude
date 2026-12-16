module
public import P.ThetaNullHeights.GradedReductionModels.ConeConditionCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial PDerivationLifts

structure Cone.ConeIdealMvPolynomialToBaseData (𝒞 : Cone) {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) {𝒮 : UltrafilterTendstoTendstoCharZero k} (𝒜 : GenIndexLocRedData 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  mvPolynomialRed : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  surjectiveIdealSpan : Function.Surjective toBase
  surjectiveInProof_6 : Function.Surjective mvPolynomialRed
  hRingHomIdentity : RingHom.ker toBase = 𝒞.I
  hRingHomEqCastRingHom : RingHom.ker mvPolynomialRed = 𝒞.I.map (map (Int.castRingHom k)) ⊔ J
  hRedEqCastRingHom : ∀ G, 𝒮.red (toBase G) = mvPolynomialRed (map (Int.castRingHom k) G)
  isHomogeneousIffClosure : ∀ d, ∀ c ∈ 𝒮.grade d, ∃ G, G.IsWeightedHomogeneous 𝒞.expBound d ∧ mvPolynomialRed G = c
  index : 𝒮.Frame ↪ 𝒞.Φ
  rootIff_2 : 𝒮.Frame → 𝒮.Coord → 𝒞.θ
  frame_eq : ∀ f i, 𝒮.frame f i = toBase (X (.inl (rootIff_2 f i)))
  mulEqDerivative : ∀ f, 𝒮.jacobian f = toBase (𝒞.W (index f))
  hCastRingHomEqZero : ∀ φ, φ ∉ Set.range index → mvPolynomialRed (map (Int.castRingHom k) (𝒞.W φ)) = 0
  covers : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (α : 𝒞.A),
    IsUnit (x (𝒮.red (toBase (𝒞.Δ α)))) → 𝒜.ElimCondition_2 x
  regular : ∀ (x : 𝒮.Red →ₐ[k] k) (α : 𝒞.A), x (𝒮.red (toBase (𝒞.Δ α))) ≠ 0 →
    𝒜.RegularImpl (x : 𝒮.Red →+* k) ∧ ∃ f, x (𝒮.red (𝒮.jacobian f)) ≠ 0

def Cone.XIdentityGetCondition.supBotEq {𝒞 : Cone} {k : Type} [Field k] {𝒮 : UltrafilterTendstoTendstoCharZero k} {𝒜 : GenIndexLocRedData 𝒮}
    (ρ : 𝒞.XIdentityGetCondition 𝒜) : 𝒞.ConeIdealMvPolynomialToBaseData ⊥ 𝒜 :=
  { ρ with hRingHomEqCastRingHom := by rw [sup_bot_eq, ρ.hRingHomEqCastRingHom] }

def Cone.idealMvPolynomial_16 (𝒞 : Cone) (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) {k : Type} [Field k] (ω : k) :
    Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :=
  Ideal.span {map (Int.castRingHom k) root - C ω}

def Cone.RootMvPolynomialCondition (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (p₀ : ℕ),
    root.IsWeightedHomogeneous 𝒞.expBound 0 ∧ q.Monic ∧ Polynomial.aeval root q ∈ 𝒞.I ∧
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → (q.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p))).Separable ∧
      ∀ ω : ResidueGeometry.PrimeFieldClosure p, Polynomial.aeval ω q = 0 →
        ∃ (𝒮 : UltrafilterTendstoTendstoCharZero (ResidueGeometry.PrimeFieldClosure p)) (𝒜 : GenIndexLocRedData 𝒮),
          Nonempty (𝒞.ConeIdealMvPolynomialToBaseData (𝒞.idealMvPolynomial_16 root ω) 𝒜) ∧ 𝒮.dim = g ∧
            𝒮.expBound p = (p * e + b : ℕ)

def Cone.IsPointAevalCondition (𝒞 : Cone) (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (g w c : ℕ) : Prop :=
  ∀ (D : Type) [Finite D] (x : D → Pt p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.IsPointInProof (x j)) →
    (∀ j, ∀ G ∈ J, aeval (fun l => (x j l).coeff 0) G = 0) →
      ∃ P : 𝒞.Φ → idealMvPowerSeries k 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.expBound v.1.1 * p ^ v.1.2) w ∧
          (P f).totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev k _ (x j) (P f) ≠ 0) ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : Pt p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.IsPointInProof y →
          (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P f')) ∧
          ∀ f (t : WittVector p A), t.coeff 0 = 1 →
            ev k _ (fun l => t ^ 𝒞.expBound l * y l) (P f) = ev k _ y (P f)

namespace PDerivationLifts

def ConeCondition_16 : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.RootMvPolynomialCondition g e b → 𝒞.PrimeSubfieldCondition_3 g e b

def PrimeCharPCondition_199 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone)
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : UltrafilterTendstoTendstoCharZero k) (𝒜 : GenIndexLocRedData 𝒮)
    (ρ : 𝒞.ConeIdealMvPolynomialToBaseData J 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : Pt p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
    (∀ G ∈ J, aeval (fun l => (y l).coeff 0) G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), MapAddDepMapMulLeftEqAddData p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.mvPolynomialRed (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def ToBaseCondition : Prop := PrimeCharPCondition_81 → PrimeCharPCondition_199

def ConePrimeCondition_17 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : UltrafilterTendstoTendstoCharZero k) (𝒜 : GenIndexLocRedData 𝒮)
    (ρ : 𝒞.ConeIdealMvPolynomialToBaseData J 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : idealMvPowerSeries k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.expBound v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : Pt p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.mvPolynomialRed (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.rootIff_2 f i))).coeff 1) P

def ToBaseCondition_3 : Prop := ConeMvPolynomialCondition_4 → ConePrimeCondition_17

def ConePrimeCondition_10 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k]
    (J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)) (𝒮 : UltrafilterTendstoTendstoCharZero k) (𝒜 : GenIndexLocRedData 𝒮) (w : ℕ),
    Nonempty (𝒞.ConeIdealMvPolynomialToBaseData J 𝒜) → 0 < 𝒮.dim → 𝒮.expBound p = w →
      𝒞.IsPointAevalCondition p J 𝒮.dim w c

def ToBaseCondition_2 : Prop :=
  PrimeCharPCondition_81 → PrimeCharPCondition_199 → ConePrimeCondition_17 → PrimeCharPCondition_83 → ConePrimeCondition_10

def ConeConditionCondition_12 : Prop := ConePrimeCondition_10 → ConeCondition_16

end PDerivationLifts

end Arithmetic.AbelianHeights
