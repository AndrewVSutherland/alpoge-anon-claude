import P.EffectiveVojtaInequality.WittTaylorExpansion.ArithmeticCondition
import P.EffectiveVojtaInequality.WittTaylorExpansion.HasseDerivWittVector
import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates
import P.EffectiveVojtaInequality.WittTaylorExpansion.Hyperbolic

noncomputable section
namespace Arithmetic.LeadInlCarrier
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement V
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def PrimeWittVectorCondition_30 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (PrimeFieldClosure p), AevalCondition_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → idealMvPowerSeries (PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ → idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n)
      (h : MvPolynomial σ (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i f, R i f ∈ submoduleDep p _ _ 1 k ∧ 𝒜.SubfieldWittVectorCondition p n c f (Q i) (R i f)

def NumberFieldFinrankCondition_231 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → derivationInProof_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b →
      MvPolynomialAevalCondition_2 e (r * J) fun l => t (.inl l)

def IdealMvPolynomialCondition_53 (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ), 0 < n → 0 < k → 𝒜.CharZeroMvPolynomialCondition_2 I → PrimeWittVectorCondition_30 𝒜 I n k e p₀ →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, NumberFieldFinrankCondition_231 𝒜 I d e (n ^ 3 * k) δ C good

def ValuationEvalCondition (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (m j : ℕ) (ζ : F), m.Prime ∧ IsPrimitiveRoot ζ m ∧ finrank ℚ F = j * (m - 1) ∧ j ^ 2 < m
def SuperellipticConditionInProof : Prop := SuperellipticImpl.NumberFieldAevalCondition_3 → IdealMvPolynomialCondition_53 ValuationEvalCondition → IdealMvPolynomialCondition_53 fun _ _ _ => True

structure EtaleCoordinates (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type} (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  adjoinEqTop_2 : IntermediateField.adjoin E {θ} = ⊤
  valueIdentity : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace EtaleCoordinates
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ] {z : φ → ζ → F}
  (κ : EtaleCoordinates E F d z)
def expBound (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def mvPolynomialNorm : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def mvPolynomialInProof_4 (β : φ → F) (N M : ℕ) : E := (Algebra.norm E (κ.expBound β N) * Algebra.norm E κ.mvPolynomialNorm ^ M)⁻¹
def towerImpl : Fin d ⊕ (φ × Option ζ) × Fin d → E := Sum.elim κ.g fun q => κ.a q.1 q.2
end EtaleCoordinates

def PrimeCharPCondition_193 : Prop := ∀ n d : ℕ, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      UniformlyEncardCondition.submoduleInProof_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def PrimeSubfieldCondition_40 : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : η => n), R ∈ submoduleDep p _ _ 1 k → ∃ R' : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ submoduleDep p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, mvPolynomialIteratedPreimage ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (PrimeFieldClosure p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'
def EtaleCoordinatesCondition_20 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → UniformlyEncardCondition.PrimeCharPCondition_74 → PrimeCharPCondition_193 → PrimeSubfieldCondition_40

def FiniteDimensionalIntermediateField : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (θ : L) (H : Finset L),
  IntermediateField.adjoin K {θ} = ⊤ → ∃ G : Finset K, ∀ A : Subring K, (∀ y ∈ G, y ∈ A) →
    ∃ (g : Polynomial A) (A' : Subring L) (hθ : θ ∈ A') (hA : ∀ y : A, algebraMap K L y ∈ A'),
      g.map A.subtype = minpoly K θ ∧ (∀ y ∈ H, y ∈ A') ∧ ∀ (S : Type) [CommRing S] (χ : A →+* S) (θ' : S),
        g.eval₂ χ θ' = 0 → ∃ χ' : A' →+* S, χ' ⟨θ, hθ⟩ = θ' ∧ ∀ y : A, χ' ⟨_, hA y⟩ = χ y

def FiniteDimensionalPolynomialCondition : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (L μ : Type) [Field L] [Algebra X.K L] [FiniteDimensional X.K L]
  [Fintype μ] (y : μ → L),
  (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * y i = 0 → h = 0) →
    ∃ (S : Finset X.K) (H : Finset L), (∀ s ∈ S, s ∈ X.κ) ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : PointImpl L Ω), (∀ g ∈ H, g ∈ z.A) → (∀ s ∈ S, z.val (algebraMap _ L s) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (y i)

def PrimeCharPCondition_75 : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ) (X : FieldCharZeroCharZeroContractionData) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L), 0 < n → 0 < d → 𝒜.CharZeroMvPolynomialCondition_2 I →
    PrimeWittVectorCondition_30 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → AevalCondition_2 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => evalDerivation c' t ϑ (𝒜.β f) / derivationInProof_2 c' t 𝒜.D
    evalDerivation c' t ϑ 𝒜.W = 0 → derivationInProof_2 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → EtaleCoordinates X.K L d fun f i => evalDerivation c' t ϑ (𝒜.z f i) / derivationInProof_2 c' t 𝒜.D, (∀ j, (κ j).expBound β (n * k) ≠ 0) →
      ∃ k', PrimeWittVectorCondition_13 X (fun j => (κ j).mvPolynomialInProof_4 β (n * k) (n ^ 3 * k)) (fun j => (κ j).towerImpl) n k'
def TaylorExpansionCondition_8 : Prop :=
  WittTaylorExpansion.PrimeCharPCondition_8 → UniformlyEncardCondition.PrimeCharPCondition_36 → PrimeSubfieldCondition_40 → FiniteDimensionalIntermediateField → FiniteDimensionalPolynomialCondition → PrimeCharPCondition_75

def NumberFieldFinrankCondition_45 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldIdealCondition_18 : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  (𝔭 : Ideal (𝓞 E)), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭 →
    ∃ θ : 𝓞 F, (Algebra.adjoin (𝓞 E) {θ}).toSubmodule ⊔ 𝔭 • ⊤ = ⊤

def MatrixLinearIndependentCondition : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M : ℕ) (C : ℝ), 0 < N → ∃ C' : ℝ,
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → EtaleCoordinates E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).expBound β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).towerImpl i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).towerImpl i) ≤ 1) ∧
      infinitePlaceMult_2 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ infinitePlaceMult_2 (fun j => (κ j).mvPolynomialInProof_4 β N M) (fun _ => 0) b'
def GermCondition : Prop := NumberFieldFinrankCondition_45 → NumberFieldIdealCondition_18 → MatrixLinearIndependentCondition

def NumberFieldLogHeightCondition_14 : Prop := ∀ d₀ : ℕ, ∃ C : ℝ, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def NumberFieldCondition_46 : Prop := ∀ (γ τ : Type) [Fintype γ] [Fintype τ]
  (SubringGenEvalCanData : ℝ → ∀ (E : Type) [Field E] [NumberField E], ℝ → (γ → E) → (τ → E) → Prop),
  (∀ ρ ρ', ρ ≤ ρ' → ∀ (E : Type) [Field E] [NumberField E] J c y, SubringGenEvalCanData ρ E J c y → SubringGenEvalCanData ρ' E J c y) →
  (∀ (γ' : Type) [Fintype γ'] (X : FieldCharZeroCharZeroContractionData) (c : γ ⊕ γ' → X.K) (y : τ → X.K) (T₀ : Fin X.s → τ),
    X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = y ∘ T₀ →
    IntermediateField.adjoin ℚ (Set.range (Sum.elim c y)) = ⊤ → ∃ (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (z : PointImpl X.K E), (∀ g ∈ G, g ∈ z.A) →
        (∀ j, ht (z.val (c j)) ≤ ρ * J) → SubringGenEvalCanData ρ E J (fun j => z.val (c (.inl j))) (fun l => z.val (y l)) →
        MvPolynomialAevalCondition_2 e (η * J) fun i => z.val (X.T i)) →
  ∃ ρ > (0 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), 0 ≤ J →
    (∀ j, ht (c j) ≤ ρ * J) → ¬ SubringGenEvalCanData ρ E J c y
def DualConditionCondition_17 : Prop :=
  DualCondition_2 → CharZeroCondition.CharZeroIntermediateFieldCondition_20 → CharZeroCondition.CharZeroIsAlgebraicCondition_4 → CharZeroCondition.AlgebraicIndependentIsAlgebraic → NumberFieldCondition_46

def EtaleCoordinatesCondition_18 : Prop := NumberFieldFinrankCondition_183 → PrimeCharPCondition_75 → FiniteDimensionalIntermediateField → MatrixLinearIndependentCondition → NumberFieldLogHeightCondition_14 → NumberFieldCondition_46 →
  CharZeroCondition.CharZeroIntermediateFieldCondition_13 → IdealMvPolynomialCondition_53 ValuationEvalCondition

end Arithmetic.LeadInlCarrier

