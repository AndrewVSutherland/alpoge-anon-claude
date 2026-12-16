module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.InlInr
public import P.EffectiveVojtaInequality.DegreeOneTransfer.HeightOneSpectrumEqFilter

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.MatrixDetNumberFieldCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

abbrev DegreeCarrier (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (DegreeCarrier σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (DegreeCarrier σ κ) := Fintype.ofFinite _

def TotalDegreeNumberFieldCondition (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (N : ℕ) : Prop :=
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, varLocalHeight (c g) ≤ L) →
    (∀ a, varLocalHeight ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, varLocalHeight (x l) ≤ L) → varLocalHeight (derivationInProof_2 c x f) ≤ N * L

def NumberFieldFinrankCondition_244 (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w

def PrimeCharPCondition_178 (d N n k a a' κ E c₀ : ℕ) (Γ : ℕ → ℕ) (k₀ : ℕ) : Prop :=
  ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : ArithmeticCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, SubmoduleDenCondition p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (ArithmeticCarrier_2 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := ArithmeticCarrier_2 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) K (l, q.2))
          (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def NumberFieldFinrankCondition_363 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    logDiscr F ≤ ρ * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intLogHeight (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def NumberFieldFinrankCondition_289 {γ α β σ : Type} [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * intLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
      aevalIdentityInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmoduleDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def DenMvPolynomialCondition_13 : Prop := NumberFieldMaxCondition → NumberFieldIdealCondition →
  ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r : ℝ), 0 < n → 0 < r →
  ∀ (N₀ c₀ k₀ k' : ℕ) (C ρ' ρ : ℝ) (degreeCarrier : β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ → ℕ) (Γ : ℕ → ℕ),
    TotalDegreeNumberFieldCondition γ α den N₀ →
    (∀ q, TotalDegreeNumberFieldCondition γ (ArithmeticCarrier_2 α β (DegreeCarrier σ κ)) (mvPolynomialInProof_71 den num e u a E Subtype.val q) (degreeCarrier q)) →
    NumberFieldFinrankCondition_244 d (DegreeCarrier σ κ) C →
    PrimeCharPCondition_178 d N₀ n k a a' κ E c₀ Γ k₀ →
    (let W₀ : ℝ := r + κ * k + |C| + 1
     let PullBindCondition : ℝ := N₀ * (k + 1) + 2 * d
     let T : ℝ := k + a * k + (d + 1 + E) * PullBindCondition + 2 * W₀
     let K₁ : ℝ := k + d * (2 * PullBindCondition + W₀ + card (DegreeCarrier σ κ) * W₀ + (card (DegreeCarrier σ κ)).factorial)
     (∀ j, c₀ * T + 1 + a' * W₀ + d * a' * W₀ + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
     k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j + ∑ q, degreeCarrier q + ⌈K₁⌉₊ ≤ k') →
    0 < ρ' → NumberFieldFinrankCondition_363 d (ArithmeticCarrier_2 α β (DegreeCarrier σ κ))
      (β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) n (d + 1) k' ρ' →
    0 < ρ → ρ ≤ 1 → ρ ≤ r / (4 * (|C| + 1)) → ρ ≤ 1 / (8 * E * d ^ 2 + 1) → ρ ≤ ρ' / (∑ q, degreeCarrier q + 1) →
    NumberFieldFinrankCondition_289 den num e u n k d a a' κ E r ρ

def DenMvPolynomialCondition_12 : Prop :=
  ∀ (γ α β σ : Type) (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E κ g : ℕ), Bounded g den → (∀ l, Bounded g (num l)) → a + E + κ ≤ g →
    ∀ q, Bounded (g + 2) (mvPolynomialInProof_71 den num e u a E (Subtype.val : DegreeCarrier σ κ → σ →₀ ℕ) q)

def CardDegreeCarrierCondition : Prop :=
  ∀ (σ : Type) [Fintype σ] (κ : ℕ), card (DegreeCarrier σ κ) ≤ (κ + 1) ^ card σ

def RangeCondition_22 : Prop :=
  ∀ (A W r : ℝ) (d b : ℕ), 0 ≤ A → 0 ≤ W → 0 < r → A ≤ b → W ≤ b → d ≤ b → 1 ≤ b * r →
    ∃ Γ : ℕ → ℕ, (∀ j, A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
      ∀ j, Γ j ≤ (6 * b ^ 3 + 2) ^ (j + 1)

def RangeConditionArithmeticCondition : Prop := DenMvPolynomialCondition_13 → DenMvPolynomialCondition_12 → CardDegreeCarrierCondition → RangeCondition_22 →
  Arithmetic.V.EffectiveForm.ModelProximityRelations.EffectiveFormLiftCondition_7

end Arithmetic.Variants.LogDerivativeLemmas.MatrixDetNumberFieldCondition
