module
public import P.FixedDegreeWittMethod.LocalValuationBounds.GeneralPosition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial NumberField ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.Core

abbrev Yv (ζ : Type) (δ : ℕ) : Type := (ζ × Fin 2 × Fin δ) ⊕ Fin δ ⊕ Fin 2

abbrev ArithmeticSubmoduleMatrixCarrier (ν ζ φ : Type) (δ : ℕ) : Type := ν ⊕ Unit ⊕ Option φ × Yv ζ δ

def evalEqUniv {σ ν ζ φ : Type} {δ : ℕ} (f : Option φ) (v : Yv ζ δ) : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ := .inr (.inr (.inr (f, v)))

def toLexIdentity {σ ν ζ φ : Type} {δ : ℕ} : σ ⊕ ν → σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ := Sum.map id .inl

def mvPolynomialInProof_151 {γ σ ν η ζ φ : Type} (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (δ : ℕ) (f : Option φ) :
    MvPolynomialSubringCondition (MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) η ζ :=
  let up := (MvPolynomial.rename (R := ℤ) (Sum.map id (toLexIdentity (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  let g := f.getD 𝒜.inf
  let V := fun v => MvPolynomial.X (R := ℤ) (Sum.inr (evalEqUniv (σ := σ) (ν := ν) f v) : γ ⊕ _)
  { D := up 𝒜.D, W := 𝒜.W.map up, be := (𝒜.be g).map up, y := fun j => (𝒜.y g j).map up,
    polynomialMvPolynomial := fun i => (𝒜.polynomialMvPolynomial g i).map up, idealMvPolynomial := fun i => (𝒜.idealMvPolynomial g i).map up, zzImpl := fun i => (𝒜.zzImpl g i).map up,
    vp := V (.inr (.inr 0)), β := V (.inr (.inr 1)), e := ∑ k : Fin δ, C (V (.inr (.inl k))) * X ^ (k : ℕ),
    θ := fun i => ∑ k : Fin δ, C (V (.inl (i, 0, k))) * X ^ (k : ℕ),
    e' := fun i => ∑ k : Fin δ, C (V (.inl (i, 1, k))) * X ^ (k : ℕ) }

def ptsIdentity {γ σ ν η ζ φ : Type} (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (g : φ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) : MvPolynomialSubringCondition ℚ η ζ :=
  { D := polynomialAlgebraicNumbers c t 𝒜.D, W := 𝒜.W.map (polynomialAlgebraicNumbers c t), be := (𝒜.be g).map (polynomialAlgebraicNumbers c t), y := fun j => (𝒜.y g j).map (polynomialAlgebraicNumbers c t),
    polynomialMvPolynomial := fun i => (𝒜.polynomialMvPolynomial g i).map (polynomialAlgebraicNumbers c t), idealMvPolynomial := fun i => (𝒜.idealMvPolynomial g i).map (polynomialAlgebraicNumbers c t),
    zzImpl := fun i => (𝒜.zzImpl g i).map (polynomialAlgebraicNumbers c t), vp := 1, β := 1, e := 1, θ := fun _ => 1, e' := fun _ => 1 }

structure AlgNumberFieldDegPadicValNatData {γ σ ν η ζ φ : Type} (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  deg : 𝒜.W.natDegree ≤ δ ∧ ∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ
  size : 1 ≤ J ∧ (∀ g, intLogHeight (c g) ≤ J) ∧ ∀ l, Height.logHeight₁ (t l) ≤ k * J
  theoremProved : 𝒜.ValuationConditionConjCondition c ∧ polynomialAlgebraicNumbers c t 𝒜.D ≠ 0 ∧ ∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgebraicNumbers c t)).Separable
  field : Nat.card (L ≃ₐ[ℚ] L) ≤ δ ∧ (𝒜.W.map (polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L))).Splits ∧
    (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L))).Splits) ∧ subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ 𝒜.W = 0
  ne : ∀ f, 𝒜.toSubmoduleAlg c t ϑ f ≠ 0

def PairFilterLogUpdateCommData : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (δ k : ℕ)
    (g : φ), ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    AlgNumberFieldDegPadicValNatData 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (ptsIdentity 𝒜 g c t).InjInjectivePadicValNatData (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : PrImpl L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((ptsIdentity 𝒜 g c t).D : L)
        BoundedDegreeImpl S.Θ w q (padicValNat q V) ∧ (∀ i, BoundedDegreeImpl (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, WithTopCondition w q (-(padicValNat q V : ℤ)) (v (ptsIdentity 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, WithTopCondition w q (-(padicValNat q V : ℤ)) (v ((ptsIdentity 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, WithTopCondition w q (-(padicValNat q V : ℤ)) (v ((ptsIdentity 𝒜 g c t).zzImpl i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (ptsIdentity 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((ptsIdentity 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (ptsIdentity 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((ptsIdentity 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((ptsIdentity 𝒜 g c t).zzImpl i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (ptsIdentity 𝒜 g c t).be (S.Θ a₀)

def AlgInfinitePlaceCondition_3 : Prop :=
  ∀ δ n : ℕ, ∃ isAdicCompleteIdeal_2 : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (infinitePlaceInProof k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ResidueGeometry.PrimeFieldClosure p) Ω]
    (x : Pt p (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) Ω) (r : Pt p (Fin M) Ω) (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n)
    (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    IsDomainIsUnitCondition (mvPolynomialInProof_151 𝒜 δ f) (isAdicCompleteIdeal_2 * infinitePlaceInProof) (k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k) D' N b → 𝒜.ValuationConditionConjCondition c →
    R ∈ submoduleDep p _ _ 1 k → R ∈ submoduleDep p _ _ (Sum.elim 0 1) infinitePlaceInProof → 𝒜.SubfieldWittVectorCondition c p n (f.getD 𝒜.inf) Q₀ R →
    (polynomialAlgebraicNumbers c x D').coeff 0 ≠ 0 → (∀ a, polynomialAlgebraicNumbers c x D' ^ N * r a = polynomialAlgebraicNumbers c x (b a)) →
    ∃ R' ∈ submoduleDep p (fun _ : Fin M => n) (ResidueGeometry.PrimeFieldClosure p) 1 (2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (evalEqUniv f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def AlgMvPolynomialCondition_3 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ),
    0 < k₂ → IsDomainIsUnitCondition (mvPolynomialInProof_151 𝒜 δ (some g)) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → PrImpl L),
      AlgNumberFieldDegPadicValNatData 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.toSubmoduleInProof c t ϑ g i) ≤ 1) ∧
        (𝒜.multiplicityLeMul g = false → δ < (q : ℕ) ∧ ∀ i, ValuationSubringIdealCondition (w q) (𝒜.nodeInProof c t ϑ g i))) →
      ∃ Y : Yv ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, pMemIdeal (w q) q (𝒜.toSubmoduleAlg c t ϑ g) - 1 - ofRealIdentity_2 δ (𝒜.multiplicityLeMul g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ, t' ∘ toLexIdentity = t → (∀ v, t' (evalEqUniv (some g) v) = Y v) →
          polynomialAlgebraicNumbers c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' (b a) / polynomialAlgebraicNumbers c t' D' ^ N)

def AlgMvPolynomialCondition_5 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ),
    0 < k₂ → IsDomainIsUnitCondition (mvPolynomialInProof_151 𝒜 δ none) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      AlgNumberFieldDegPadicValNatData 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.toSubmoduleInProof c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : Yv ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ, t' ∘ toLexIdentity = t → (∀ v, t' (evalEqUniv none v) = Y v) →
          polynomialAlgebraicNumbers c t' D' ≠ 0 ∧ ∀ a, |((polynomialAlgebraicNumbers c t' (b a) / polynomialAlgebraicNumbers c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

end Arithmetic.WittVectorMethod.Loc
