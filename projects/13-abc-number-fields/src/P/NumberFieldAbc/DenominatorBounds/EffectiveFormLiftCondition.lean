import P.NumberFieldAbc.DenominatorBounds.NumberFieldQuotOfSizeCondition
import P.NumberFieldAbc.DenominatorBounds.Bottom

section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof
  Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)
variable (G : ℕ → ℕ)

def BoundedDegreeCondition_2 (g : ℕ) {γ ι ζ φ : Type} (𝒜 : UniformlyEncardCondition γ ι ζ φ) : Prop :=
  Bounded g 𝒜.D ∧ NatDegreeBoundedDegreeCondition g 𝒜.W ∧ (∀ f i, NatDegreeBoundedDegreeCondition g (𝒜.z f i)) ∧ ∀ f, NatDegreeBoundedDegreeCondition g (𝒜.β f)

def NumberFieldInfinitePlaceCondition_3 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (d e : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) →
          (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → derivationInProof_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 →
          (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      δ * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b →
      MvPolynomialAevalCondition_2 e (r * J) fun l => t (.inl l)

def IdealMvPolynomialCondition_22 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
      (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n →
        𝒜.CharZeroMvPolynomialCondition_2 I →
    𝒜.AlgebraMapRedCondition I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
        BoundedDegreeCondition_2 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumberFieldInfinitePlaceCondition_3 𝒜 I d e δ C r ρ

def PrimeCharPCondition_23 : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
      den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → aevalIdentityInl p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  MvPolynomialDenCondition p K n den num e u τ γ κ k → SubmoduleDenCondition p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def DenMvPolynomialCondition_7 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤
        intLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
      MvPolynomialDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def CardNumberFieldCondition_4 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤
    G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w

def MvPolynomialBoundedDegreeCondition_2 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ), Bounded g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ j, varLocalHeight (c j) ≤ L) →
    (∀ a, varLocalHeight ((specialize c f).coeff a) ≤ G g * L) ∧ ∀ x : α → 𝓞 F, (∀ l, varLocalHeight (x l) ≤ L) →
        varLocalHeight (derivationInProof_2 c x f) ≤ G g * L

def NumberFieldFinrankCondition_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intLogHeight m + G (finrank ℚ F) * logDiscr F

def PrimeDenCondition : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤
    G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : ArithmeticCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
        (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, SubmoduleDenCondition p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (ArithmeticCarrier_2 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := ArithmeticCarrier_2 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
            (fun l => aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) K (l, q.2))
          (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j =
            0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x
          (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def CardNumberFieldCondition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤
          N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * logDiscr F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infinitePlaceMult_2 β a b ≤ intLogHeight (Algebra.norm ℤ U) + N * logDiscr F

def NatDegreeCardCondition : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ ι ζ φ)
    (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → BoundedDegreeCondition_2 g 𝒜 →
  ∃ den cof num, Bounded (G g) den ∧ Bounded (G g) cof ∧ (∀ l, Bounded (G g) (num l)) ∧
      XIdentityGetCondition 𝒜 A e den cof num

def DenCofCondition_3 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
      XIdentityGetCondition 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → BoundedDegreeCondition_2 g 𝒜 → Bounded g den →
      Bounded g cof →
  (∀ l, Bounded g (num l)) → ∀ (p : ℕ) [Fact p.Prime]
      (c' : Option γ → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n σ) (R : Fin m → φ → MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n ζ)
      (h : MvPolynomial σ (ResidueGeometry.PrimeFieldClosure p)), h ≠ 0 → h.totalDegree ≤ e → grpOver p _ _ h = ∑ i,
          A i * Q i →
    (∀ i, A i ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDep p _ _ 1 k ∧ 𝒜.SubfieldWittVectorCondition p n c f (Q i) (R i f)) →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, MvPolynomialDenCondition p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity
        (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def EffectiveFormLiftCondition : Prop := NumberFieldLogCondition_2 → ∀ G G', Lift G G' → DenMvPolynomialCondition_7 G → CardNumberFieldCondition G →
  NatDegreeCardCondition G → DenCofCondition_3 G → MvPolynomialBoundedDegreeCondition_2 G → NumberFieldQuotOfSizeCondition G →
      IdealMvPolynomialCondition_22 G' (· = 1)

end Arithmetic.V.EffectiveForm.ModelProximityRelations
