import P.AbcPolynomialMethod.TangentProximityBounds.FintypeComputable
import P.AbcPolynomialMethod.Specialization.Specialize

noncomputable section
namespace ExplicitBounds.EffectiveFormSteps

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module _root_.AbcStatement
    AbcToolkit.AlgOfSizeQuotOfSizeCondition
open Fintype (card)
variable (G : ℕ → ℕ)

def ArithmeticEffectiveFormCondition_5 (g : ℕ) {γ ι ζ φ : Type} (𝒜 : MvPolynomialPolynomialMonicRootData γ ι ζ φ) : Prop :=
  Arithmetic.V.EffectiveForm.Bounded g 𝒜.D ∧ Arithmetic.V.EffectiveForm.NatDegreeBoundedDegreeCondition g 𝒜.W ∧
    (∀ f i, Arithmetic.V.EffectiveForm.NatDegreeBoundedDegreeCondition g (𝒜.z f i)) ∧ ∀ f, Arithmetic.V.EffectiveForm.NatDegreeBoundedDegreeCondition g (𝒜.β f)

def NumberFieldInfinitePlaceCondition_3 {γ σ ν ζ φ : Type} (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCondition_3 I c → (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → mvPolynomialInProof_13 c t 𝒜.D ≠ 0 → evalMvPolynomial c t ϑ 𝒜.W = 0 →
      (∀ f, evalMvPolynomial c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (evalMvPolynomial c t ϑ (𝒜.z (b w) i) / mvPolynomialInProof_13 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (evalMvPolynomial c t ϑ (𝒜.z (a v) i) / mvPolynomialInProof_13 c t 𝒜.D) ≤ 1) →
      δ * J ≤ infinitePlaceMult_2
          (fun f => evalMvPolynomial c t ϑ (𝒜.β f) / mvPolynomialInProof_13 c t 𝒜.D) a b →
      MvPolynomialTotalDegreeCondition_4 e (r * J) fun l => t (.inl l)

def _root_.Arithmetic.V.EffectiveForm.ModelProximityRelations.IdealMvPolynomialCondition_22 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ)
    (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.IsIntegralAlgebraMapCondition I → 𝒜.AlgebraMapRedCondition I n k e →
    n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
    ArithmeticEffectiveFormCondition_5 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumberFieldInfinitePlaceCondition_3 𝒜 I d e δ C r ρ

def PrimeCharPCondition_23 : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
  den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → SharpInequalityReduction.aevalIdentityInl_4 p K n (β := β) den ≠ 0 →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  SizedFibreCondition p K n den num e u τ γ κ k →
    SubmoduleDenCondition p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def DenMvPolynomialCondition_5 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g →
  Arithmetic.V.EffectiveForm.Bounded g den →
  (∀ l, Arithmetic.V.EffectiveForm.Bounded g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1) * J ≤ a * Arithmetic.intLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
      SharpInequalityReduction.aevalIdentityInl_4 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmoduleDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
        a a' κ E k) →
    MvPolynomialIsHomogeneousCondition_24 κ (r * J) fun i => z (.inl (e i))

def DenMvPolynomialCondition_11 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
    [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
  Arithmetic.V.EffectiveForm.Bounded g den →
  (∀ l, Arithmetic.V.EffectiveForm.Bounded g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1 / k) * J ≤ Arithmetic.intLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
      SizedFibreCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ
        γ' κ k) →
    MvPolynomialIsHomogeneousCondition_24 κ (r * J) fun i => z (.inl (e i))

def CardNumberFieldCondition_14 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
    0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ),
    Arithmetic.modularFormCard.logDiscr F ≤ ρ * J → (∀ l, Arithmetic.modularFormCard.varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, Arithmetic.modularFormCard.varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (Arithmetic.intLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → Arithmetic.intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) ∧
      ∀ Q ∈ Arithmetic.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def PrimeSubmoduleCondition_7 : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)) (g : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)
  (h ℓ t w v : Fin d → SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι), g ∈ submoduleDep p _ K 1 c →
  (∀ i, h i ∈ submoduleDep p _ K 1 c ∧ ℓ i ∈ submoduleDep p _ K 1 c ∧ t i ∈ submoduleDep p _ K 1 c ∧ w i ∈ submoduleDep p _ K 1 c ∧
    v i ∈ submoduleDep p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ submoduleDep p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * submoduleDep p _ K 1 k

def CardNumberFieldCondition_8 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
    C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, Arithmetic.modularFormCard.varLocalHeight (y i) ≤ Y) → L + Y + C * Arithmetic.modularFormCard.logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, Arithmetic.modularFormCard.varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
      (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      Arithmetic.modularFormCard.varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * Arithmetic.modularFormCard.logDiscr F ∧
      Arithmetic.modularFormCard.varLocalHeight (t b) ≤ 2 * Real.log w ∧ Arithmetic.modularFormCard.varLocalHeight (v b i) ≤ 2 * Real.log w

def MvPolynomialBoundedDegreeCondition_2 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ),
    Arithmetic.V.EffectiveForm.Bounded g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
    (∀ j, Arithmetic.modularFormCard.varLocalHeight (c j) ≤ L) →
    (∀ a, Arithmetic.modularFormCard.varLocalHeight ((specialize c f).coeff a) ≤ G g * L) ∧
    ∀ x : α → 𝓞 F, (∀ l, Arithmetic.modularFormCard.varLocalHeight (x l) ≤ L) → Arithmetic.modularFormCard.varLocalHeight (mvPolynomialInProof_13 c x f) ≤ G g * L

def NumberFieldFinrankCondition_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ Arithmetic.intLogHeight m + G (finrank ℚ F) * Arithmetic.modularFormCard.logDiscr F

def PrimeDenCondition : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n →
    ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : ExplicitBoundsCarrier_6 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, SubmoduleDenCondition p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (ExplicitBoundsCarrier_6 α β μ × Fin d) K,
      (∀ Q ∈ Arithmetic.null (ι := ExplicitBoundsCarrier_6 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
          (fun l => aevalIdentity p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => n) K (l, q.2))
          (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) *
        x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def CardNumberFieldCondition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), Arithmetic.modularFormCard.logDiscr F ≤ J →
    (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ Arithmetic.modularFormCard.varLocalHeight (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ Arithmetic.modularFormCard.varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, Arithmetic.modularFormCard.varLocalHeight (y f) ≤ ν' ∧ Arithmetic.modularFormCard.varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      Arithmetic.modularFormCard.varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧
      Arithmetic.modularFormCard.varLocalHeight M ≤ N * Arithmetic.modularFormCard.logDiscr F ∧ Arithmetic.modularFormCard.varLocalHeight μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infinitePlaceMult_2 β a b ≤ Arithmetic.intLogHeight (Algebra.norm ℤ U) + N * Arithmetic.modularFormCard.logDiscr F

def NatDegreeCardCondition : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ]
    (𝒜 : MvPolynomialPolynomialMonicRootData γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → ArithmeticEffectiveFormCondition_5 g 𝒜 →
  ∃ den cof num, Arithmetic.V.EffectiveForm.Bounded (G g) den ∧ Arithmetic.V.EffectiveForm.Bounded (G g) cof ∧
    (∀ l, Arithmetic.V.EffectiveForm.Bounded (G g) (num l)) ∧ XIdentityGetCondition 𝒜 A e den cof num

def DenCofCondition_3 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
  XIdentityGetCondition 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → ArithmeticEffectiveFormCondition_5 g 𝒜 →
  Arithmetic.V.EffectiveForm.Bounded g den → Arithmetic.V.EffectiveForm.Bounded g cof →
  (∀ l, Arithmetic.V.EffectiveForm.Bounded g (num l)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → SharpInequalityReduction.ExplicitBoundsCarrier_2 (ResidueGeometry.PrimeFieldClosure p) n σ)
      (R : Fin m → φ → SharpInequalityReduction.ExplicitBoundsCarrier_2 (ResidueGeometry.PrimeFieldClosure p) n ζ)
      (h : MvPolynomial σ (ResidueGeometry.PrimeFieldClosure p)), h ≠ 0 → h.totalDegree ≤ e →
      grpOver p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ submoduleDep p _ _ 1 k ∧
      ∀ f, R i f ∈ submoduleDep p _ _ 1 k ∧ 𝒜.NumberFieldFormConditionCondition p n c f (Q i) (R i f)) →
    ∀ (τ : ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ ⊕ ExplicitBoundsCarrier_7 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g,
      SizedFibreCondition p _ n (specialize c' den) (fun l => specialize c' (num l)) ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity
        (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def ArithmeticEffectiveFormCondition_45 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → CardArithmeticCondition_2 G →
    CardNumberFieldCondition_14 G'
def ArithmeticEffectiveFormCondition_55 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → PrimeSubmoduleCondition_7 G'
def ArithmeticEffectiveFormCondition_46 : Prop := SharpInequalityReduction.PrimeCharPCondition_47 → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' →
    PrimeSubmoduleCondition_7 G → PrimeDenCondition G'
def ArithmeticEffectiveFormCondition_34 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → MvPolynomialBoundedDegreeCondition_2 G'
def ArithmeticEffectiveFormCondition_32 : Prop := AddSubgroupMatrixCondition_5 → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' →
  NumberFieldFinrankCondition_36 G' ∧ CardNumberFieldCondition_8 G'
def ArithmeticEffectiveFormCondition_58 : Prop := NumberFieldIdealCondition_4 → ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G G' →
    CardNumberFieldCondition_14 G → PrimeDenCondition G → CardNumberFieldCondition_8 G →
    MvPolynomialBoundedDegreeCondition_2 G → DenMvPolynomialCondition_5 G'
def ArithmeticEffectiveFormCondition_49 : Prop := SharpInequalityReduction.PrimeCharPCondition_47 → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' →
    PrimeCharPCondition_23 G'
def ArithmeticEffectiveFormCondition_36 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → PrimeCharPCondition_23 G →
    MvPolynomialBoundedDegreeCondition_2 G → DenMvPolynomialCondition_5 G → DenMvPolynomialCondition_11 G'
def ArithmeticEffectiveFormCondition_39 : Prop := NumberFieldIdealCondition_4 → NumberFieldLogCondition_13 → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' →
    NumberFieldFinrankCondition_36 G → CardNumberFieldCondition G'
def ArithmeticEffectiveFormCondition_28 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → NatDegreeCardCondition G'
def ArithmeticEffectiveFormCondition_30 : Prop := SharpInequalityReduction.PrimeCharPCondition_47 → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' →
    MvPolynomialBoundedDegreeCondition_2 G → DenCofCondition_3 G'
def ArithmeticEffectiveFormCondition_54 : Prop := NumberFieldLogCondition_13 → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' →
    DenMvPolynomialCondition_11 G → CardNumberFieldCondition G → NatDegreeCardCondition G → DenCofCondition_3 G →
    MvPolynomialBoundedDegreeCondition_2 G → Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G → Arithmetic.V.EffectiveForm.ModelProximityRelations.IdealMvPolynomialCondition_22 G' (· = 1)

end ExplicitBounds.EffectiveFormSteps
