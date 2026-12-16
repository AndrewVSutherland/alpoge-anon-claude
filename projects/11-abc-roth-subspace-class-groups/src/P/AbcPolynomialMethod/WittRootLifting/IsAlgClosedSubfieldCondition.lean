import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.WittRootLifting.WittVectorEqInjective
import P.AbcPolynomialMethod.Specialization.RootCondition

section

noncomputable section

namespace ExplicitBounds.elimIdentity_128

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def submoduleInProof_17 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (submoduleDep p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def CoeffSubmoduleCondition_2 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ submoduleInProof_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)

end

def PrimeCharPCondition_57 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S),
    Monotone (submoduleInProof_17 p K n x) ∧ (1 : S) ∈ submoduleInProof_17 p K n x 0 ∧
    (∀ a b y z, y ∈ submoduleInProof_17 p K n x a → z ∈ submoduleInProof_17 p K n x b → y * z ∈ submoduleInProof_17 p K n x (a + b)) ∧
    (∀ l, CoeffSubmoduleCondition_2 p K n x 1 (x l)) ∧ (∀ m : ℤ, CoeffSubmoduleCondition_2 p K n x 0 m) ∧
    (∀ (c : ℕ) a b, CoeffSubmoduleCondition_2 p K n x c a → CoeffSubmoduleCondition_2 p K n x c b →
      CoeffSubmoduleCondition_2 p K n x c (a + b) ∧ CoeffSubmoduleCondition_2 p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, CoeffSubmoduleCondition_2 p K n x c a → CoeffSubmoduleCondition_2 p K n x c' b →
      CoeffSubmoduleCondition_2 p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, CoeffSubmoduleCondition_2 p K n x c (y l)) →
      submoduleInProof_17 p K n y k ≤ submoduleInProof_17 p K n x (c * k)

def PrimeCharPCondition_183 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
      [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, CoeffSubmoduleCondition_2 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p u) → CoeffSubmoduleCondition_2 p K n x c' θ

def PrimeCharPCondition_41 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ),
    0 < n → v * u = 1 →
    CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ submoduleInProof_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ submoduleInProof_17 p K n x ((c + 1) * k : ℕ)

def derivativeEval {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def PrimeCharPCondition_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧
      Function.Injective fun i => (Θ i).coeff 0

theorem wittVectorConstantCoeff : PrimeCharPCondition_36 := fun _ _ _ _ _ _ W hW hs =>
  ExplicitBounds.WittVectorSubfieldCarrier.wittVectorEqInjective W hW hs

def PrimeWittVectorCondition : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (p : ℕ)
  [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ)
  (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ResidueGeometry.PrimeFieldClosure p) Ω] (x : Pt p (σ ⊕ ν) Ω)
      (β : WittVector p Ω) (Z : Pt p ζ Ω),
      let c' := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω) (c g)
      Function.Injective (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x) →
      (mvPolynomialInProof_13 c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, mvPolynomialInProof_13 c' x 𝒜.D * Z i = evalMvPolynomial c' x 0 (𝒜.z f i)) →
      mvPolynomialInProof_13 c' x 𝒜.D * β = evalMvPolynomial c' x 0 (𝒜.β f) →
      ∃ y ∈ submoduleInProof_17 p (ResidueGeometry.PrimeFieldClosure p) n Z k,
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k, 𝒜.NumberFieldFormConditionCondition p n c f Q₀ R

abbrev arithmeticAbelianHeights_4 (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure MvPolynomialNatDegreeValuesWittData {γ σ ν ζ φ : Type} (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : MvPolynomialPolynomialMonicRootData γ (σ ⊕ Option ν) (arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (mvPolynomialInProof_13 c x
      ℬ.D) →
    let χ := mvPolynomialInProof_13 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, mvPolynomialInProof_13 c x ℬ.D * β = evalMvPolynomial c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map
          χ).eval ϑ) ∧
      ∀ Z : arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ → S,
          (∀ w, mvPolynomialInProof_13 c x ℬ.D * Z w = evalMvPolynomial c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
          (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ * η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
          (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := mvPolynomialInProof_13 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree =>
          if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      mvPolynomialInProof_13 c x ℬ.D ≠ 0

def MvPolynomialAevalCondition_6 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, derivativeEval ε i ^ E

def IsAlgClosedSubfieldCondition {γ σ ν ζ φ : Type} (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k :
    ℕ)
    (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ)
    (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)
    (mvPolynomialInProof_13 c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ submoduleDep p (fun _ : ζ => n) (ResidueGeometry.PrimeFieldClosure p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : Pt p ζ S), evalMvPolynomial c' x Θ 𝒜.W = 0 →
        (∀ i, mvPolynomialInProof_13 c' x 𝒜.D * Z i = evalMvPolynomial c' x Θ (𝒜.z f i)) →
        mvPolynomialInProof_13 c' x 𝒜.D * β = evalMvPolynomial c' x Θ (𝒜.β f) →
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev
            (ResidueGeometry.PrimeFieldClosure p) _ Z R

end ExplicitBounds.elimIdentity_128
