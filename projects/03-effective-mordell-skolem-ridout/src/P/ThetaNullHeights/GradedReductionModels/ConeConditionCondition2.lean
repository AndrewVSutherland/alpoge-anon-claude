module
public import P.ThetaNullHeights.GradedReductionModels.RedCoord
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.Cone

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial PDerivationLifts

structure Cone.XIdentityGetCondition (𝒞 : Cone) {k : Type} [Field k] {𝒮 : UltrafilterTendstoTendstoCharZero k} (𝒜 : GenIndexLocRedData 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  mvPolynomialRed : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  surjectiveIdealSpan : Function.Surjective toBase
  surjectiveInProof_6 : Function.Surjective mvPolynomialRed
  hRingHomIdentity : RingHom.ker toBase = 𝒞.I
  hRingHomEqCastRingHom : RingHom.ker mvPolynomialRed = 𝒞.I.map (map (Int.castRingHom k))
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

def Cone.PrimeSubfieldCondition_32 (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∃ (𝒮 : UltrafilterTendstoTendstoCharZero (ResidueGeometry.PrimeFieldClosure p)) (𝒜 : GenIndexLocRedData 𝒮), Nonempty (𝒞.XIdentityGetCondition 𝒜) ∧ 𝒮.dim = g ∧
      𝒮.expBound p = (p * e + b : ℕ)

namespace PDerivationLifts

def ConeCondition_17 : Prop := ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.PrimeSubfieldCondition_32 g e b → 𝒞.PrimeSubfieldCondition_3 g e b

def ConeMvPolynomialCondition_4 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (k : Type) [CommRing k] (d : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k),
    G.IsWeightedHomogeneous 𝒞.expBound d → ∃ G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k,
      G'.IsWeightedHomogeneous 𝒞.expBound d ∧ G'.totalDegree ≤ d + c ∧
        G - G' ∈ 𝒞.I.map (map (Int.castRingHom k))

def PrimeCharPCondition_219 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone) (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (𝒜 : GenIndexLocRedData 𝒮) (ρ : 𝒞.XIdentityGetCondition 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : Pt p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), MapAddDepMapMulLeftEqAddData p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.mvPolynomialRed (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def ToBaseCondition_4 : Prop := PrimeCharPCondition_81 → PrimeCharPCondition_219

def ConePrimeCondition_18 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (𝒜 : GenIndexLocRedData 𝒮) (ρ : 𝒞.XIdentityGetCondition 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : idealMvPowerSeries k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.expBound v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : Pt p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.mvPolynomialRed (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.rootIff_2 f i))).coeff 1) P

def ToBaseCondition_5 : Prop := ConeMvPolynomialCondition_4 → ConePrimeCondition_18

def ConeConditionCondition_17 : Prop :=
  PrimeCharPCondition_81 → PrimeCharPCondition_219 → ConePrimeCondition_18 → PrimeCharPCondition_83 → ConeCondition_17

end PDerivationLifts

end Arithmetic.AbelianHeights
