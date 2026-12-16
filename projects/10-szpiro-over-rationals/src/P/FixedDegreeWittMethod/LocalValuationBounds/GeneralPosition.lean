module
public import P.FixedDegreeWittMethod.LocalValuationBounds.BoundedDegree2
public import P.FixedDegreeWittMethod.LocalValuationBounds.EpErase

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial NumberField ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.Core

structure MvPolynomialSubringCondition (B : Type) [CommRing B] (η ζ : Type) where
  D : B
  vp : B
  β : B
  W : B[X]
  be : B[X]
  e : B[X]
  y : η → B[X]
  polynomialMvPolynomial : ζ → B[X]
  idealMvPolynomial : ζ → B[X]
  zzImpl : ζ → B[X]
  θ : ζ → B[X]
  e' : ζ → B[X]

structure MvPolynomialSubringCondition.InjInjectivePadicValNatData {B η ζ : Type} [CommRing B] (𝒞 : MvPolynomialSubringCondition B η ζ) {R : Type} [CommRing R] (χ : B →+* R) (A : Type)
    (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] where
  Θ : A → R
  ρ : ∀ i, E i → R
  s : ∀ i, A → E i
  inj : Function.Injective Θ ∧ ∀ i, Function.Injective (ρ i)
  oneLtLog : 𝒞.W.map χ = ∏ a, (X - C (Θ a)) ∧ ∀ i, (𝒞.idealMvPolynomial i).map χ = ∏ σ, (X - C (ρ i σ))
  polynomialMvPolynomial : ∀ i a, (𝒞.polynomialMvPolynomial i).eval₂ χ (Θ a) = ρ i (s i a)

section
variable {B η ζ R A : Type} {E : ζ → Type} [CommRing B] [CommRing R] [Fintype A] [∀ i, Fintype (E i)]
  {𝒞 : MvPolynomialSubringCondition B η ζ} {χ : B →+* R} (S : 𝒞.InjInjectivePadicValNatData χ A E)

def MvPolynomialSubringCondition.InjInjectivePadicValNatData.SignIdentityWittVectorCondition (T : MatrixInProof R η ζ A E) : Prop :=
  T.s = S.s ∧ T.vp = χ 𝒞.vp ∧ T.β = χ 𝒞.β ∧
    (∀ i σ, T.polynomialMvPolynomial i σ = (𝒞.θ i).eval₂ χ (S.ρ i σ) ∧ T.ep' i σ = (𝒞.e' i).eval₂ χ (S.ρ i σ) ∧
      χ 𝒞.D * T.z i σ = (𝒞.zzImpl i).eval₂ χ (S.ρ i σ)) ∧
    ∀ a, T.epImpl a = 𝒞.e.eval₂ χ (S.Θ a) ∧ χ 𝒞.D * T.be a = 𝒞.be.eval₂ χ (S.Θ a) ∧
      ∀ j, χ 𝒞.D * T.y j a = (𝒞.y j).eval₂ χ (S.Θ a)

def MvPolynomialSubringCondition.InjInjectivePadicValNatData.GeneralPositionImpl (k₂ : ℕ) : Prop :=
  χ 𝒞.D ≠ 0 ∧ χ 𝒞.vp ≠ 0 ∧ χ 𝒞.β ≠ 0 ∧ (∀ i, Function.Injective fun σ => (𝒞.θ i).eval₂ χ (S.ρ i σ)) ∧
    (∀ i σ, (𝒞.e' i).eval₂ χ (S.ρ i σ) ≠ 0) ∧ ∑ a, 𝒞.e.eval₂ χ (S.Θ a) ^ k₂ ≠ 0
end

def IsDomainIsUnitCondition {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : MvPolynomialSubringCondition B η ζ) (k₁ k₂ : ℕ) {M : ℕ} (D' : B) (N : ℕ)
    (b : Fin M → B) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R),
    (IsUnit (χ D') → IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.idealMvPolynomial i).map χ).Separable) ∧
    ∀ (A : Type) (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E),
      (S.GeneralPositionImpl k₂ → χ D' ≠ 0) ∧
      (IsUnit (χ D') → ∃ (T : MatrixInProof R η ζ A E) (r : Fin M → R), S.SignIdentityWittVectorCondition T ∧ T.SubringLamCondition k₁ k₂ ∧
        (∀ a, χ D' ^ N * r a = χ (b a)) ∧ Set.range r = T.formsImpl)

def MonicCondition : Prop :=
  ∀ (B η ζ : Type) [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : MvPolynomialSubringCondition B η ζ) (k₁ k₂ : ℕ), 𝒞.W.Monic → (∀ i, (𝒞.idealMvPolynomial i).Monic) →
    ∃ (D' : B) (M N : ℕ) (b : Fin M → B), IsDomainIsUnitCondition 𝒞 k₁ k₂ D' N b

def MvPolynomialSubringCondition.inlMemCone {B η ζ : Type} [CommRing B] (𝒞 : MvPolynomialSubringCondition B η ζ) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) : MvPolynomialSubringCondition B η ζ :=
  { 𝒞 with θ := θ, e' := e', e := e, vp := vp, β := β }

def MvPolynomialSubringCondition.InjInjectivePadicValNatData.inlMemCone {B η ζ : Type} [CommRing B] {𝒞 : MvPolynomialSubringCondition B η ζ} {R : Type} [CommRing R] {χ : B →+* R} {A : Type}
    {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) :
    (𝒞.inlMemCone θ e' e vp β).InjInjectivePadicValNatData χ A E :=
  { Θ := S.Θ, ρ := S.ρ, s := S.s, inj := S.inj, oneLtLog := S.oneLtLog, polynomialMvPolynomial := S.polynomialMvPolynomial }

def MatrixDerivationCondition {ζ : Type} (δ : ℕ) (h : ℝ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Prop :=
  (∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ ∧ ∀ k, Height.logHeight₁ (a.coeff k) ≤ h) ∧
    Height.logHeight₁ vp ≤ h ∧ Height.logHeight₁ β ≤ h

def ofRealIdentity_2 (δ : ℕ) (multiplicityLeMul : Bool) : ℕ := if multiplicityLeMul then δ * (δ + 1) ^ 4 else 0

def NumberFieldIsGaloisCondition_49 : Prop :=
  ∀ δ k₁ k₂ : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : MvPolynomialSubringCondition ℚ η ζ)
    (S : 𝒞.InjInjectivePadicValNatData (algebraMap ℚ L) A E) (a₀ : A) (multiplicityLeMul : Bool) (Ps : Finset ℕ) (w : ℕ → PrImpl L) (rulesImpl : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ BoundedDegreeImpl S.Θ (w q) q (rulesImpl q) ∧ (∀ i, BoundedDegreeImpl (S.ρ i) (w q) q (rulesImpl q)) ∧
      (∀ a, WithTopCondition (w q) q (-rulesImpl q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, WithTopCondition (w q) q (-rulesImpl q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, WithTopCondition (w q) q (-rulesImpl q) (v (𝒞.zzImpl i) (S.ρ i σ))) ∧
      (∀ j, WithTopCondition (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, WithTopCondition (w q) q 0 (v (𝒞.zzImpl i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ rulesImpl q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (multiplicityLeMul = false → δ < q ∧ ∀ i, ValuationSubringIdealCondition (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, MatrixDerivationCondition δ (cN * (1 + ∑ q ∈ Ps, (rulesImpl q + 1) * Real.log q)) θ e' e vp β ∧
      (S.inlMemCone θ e' e vp β).GeneralPositionImpl k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.inlMemCone θ e' e vp β).SignIdentityWittVectorCondition T → T.SubringLamCondition k₁ k₂ → ∀ t ∈ T.formsImpl, WithTopCondition (w q) q 0 t) ∧
        pMemIdeal (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - ofRealIdentity_2 δ multiplicityLeMul * (k₁ + 1) ≤ padicValRat q β

def NumberFieldIsGaloisCondition_45 : Prop :=
  ∀ δ k₁ k₂ c : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : MvPolynomialSubringCondition ℚ η ζ)
    (S : 𝒞.InjInjectivePadicValNatData (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.zzImpl i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.zzImpl i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, MatrixDerivationCondition δ (cN * (B + 1)) θ e' e vp β ∧ (S.inlMemCone θ e' e vp β).GeneralPositionImpl k₂ ∧
      (∀ T, (S.inlMemCone θ e' e vp β).SignIdentityWittVectorCondition T → T.SubringLamCondition k₁ k₂ → ∀ t ∈ T.formsImpl, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

def MvPolynomialMonicCondition_4 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k : ℕ), m.Monic → ∃ e : ℕ,
    ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, intLogHeight (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      subInProof_4 c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * subInProof_4 c (fun l => (t l : L)) x a) ∧
        house (V * subInProof_4 c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def NumberFieldFinrankCondition_123 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (δ : ℕ) (x : L) (H : ℝ), Module.finrank ℚ L ≤ δ → IsIntegral ℤ x → x ≠ 0 →
    0 ≤ H → house x ≤ Real.exp H →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ IsIntegral ℤ (N / x) ∧ ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ x‖

def NumberFieldOverCondition_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrImpl L) (q V : ℕ) (x : L), Over w q → 0 < V →
    IsIntegral ℤ ((V : L) * x) → WithTopCondition w q (-(padicValNat q V : ℤ)) x

def PrimePadicValNatCondition : Prop :=
  ∀ (V : ℕ) (Ps : Finset ℕ), 0 < V → (∀ q ∈ Ps, q.Prime) → ∑ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q ≤ Real.log V

def MvPolynomialCondition_29 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ), ∃ k, ∀ Q, ∃ J₀ Q' : ℕ, ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J →
    (∀ g, Q' * intLogHeight (c g) ≤ J) → CharZeroCondition k Q J (polynomialAlgebraicNumbers c MvPolynomial.X F)

end Arithmetic.WittVectorMethod.Loc
