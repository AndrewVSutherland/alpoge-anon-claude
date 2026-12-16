module
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrixCondition
public import P.FixedDegreeWittMethod.BlowupSubstitution.Bounded

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial NumberField ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.Core

def AlgInfinitePlaceCondition_2 (δ n isAdicCompleteIdeal_2 : ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (infinitePlaceInProof k M N : ℕ)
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

def NumberFieldIsGaloisCondition_42 {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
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

def NumberFieldIsGaloisCondition_36 {γ σ ν η ζ φ : Type} (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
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

def NumberFieldIsGaloisCondition_37 {γ σ ν η ζ φ : Type} (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      AlgNumberFieldDegPadicValNatData 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.toSubmoduleInProof c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : Yv ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ, t' ∘ toLexIdentity = t → (∀ v, t' (evalEqUniv none v) = Y v) →
          polynomialAlgebraicNumbers c t' D' ≠ 0 ∧ ∀ a, |((polynomialAlgebraicNumbers c t' (b a) / polynomialAlgebraicNumbers c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

def AlgCardCondition (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), ArithmeticCondition_3.BoundedDegreeModelCondition G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → NumberFieldIsGaloisCondition_42 𝒜 δ k g (e G)

def AlgMvPolynomialCondition_2 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ), ArithmeticCondition_3.BoundedDegreeModelCondition G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → IsDomainIsUnitCondition (mvPolynomialInProof_151 𝒜 δ (some g)) k₁ k₂ D' N b → NumberFieldIsGaloisCondition_36 𝒜 δ k k₁ N g D' b (e G)

def AlgMvPolynomialCondition_4 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ), ArithmeticCondition_3.BoundedDegreeModelCondition G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → IsDomainIsUnitCondition (mvPolynomialInProof_151 𝒜 δ none) k₁ k₂ D' N b → NumberFieldIsGaloisCondition_37 𝒜 δ k N D' b (e G)

def MvPolynomialSubringCondition.BoundedDegreeImpl {ι η ζ : Type} (𝒞 : MvPolynomialSubringCondition (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (ArithmeticCondition_3.Bounded G 𝒞.D ∧ ArithmeticCondition_3.Bounded G 𝒞.vp ∧ ArithmeticCondition_3.Bounded G 𝒞.β) ∧
    (ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G 𝒞.W ∧ ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G 𝒞.be ∧ ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G 𝒞.e) ∧ (∀ j, ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G (𝒞.y j)) ∧
    ∀ i, ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G (𝒞.polynomialMvPolynomial i) ∧ ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G (𝒞.idealMvPolynomial i) ∧ ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G (𝒞.zzImpl i) ∧
      ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G (𝒞.θ i) ∧ ArithmeticCondition_3.NatDegreeBoundedDegreeCondition G (𝒞.e' i)

def MvPolynomialMonicCondition (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : MvPolynomialSubringCondition (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.idealMvPolynomial i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.BoundedDegreeImpl G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), IsDomainIsUnitCondition 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      ArithmeticCondition_3.Bounded (ce G) D' ∧ ∀ a, ArithmeticCondition_3.Bounded (ce G) (b a)

end Arithmetic.WittVectorMethod.Loc
