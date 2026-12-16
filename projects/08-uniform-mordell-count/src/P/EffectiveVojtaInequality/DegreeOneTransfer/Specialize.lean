module
public import P.ArithmeticVariants.ParameterDependence.ArgCondition
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AvoidsCenters
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def SubmoduleDenCondition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (MatrixCoeffCarrier K n (α ⊕ β)), 𝒳 ≤ submoduleDep p _ K 1 k ∧ 𝒳 ≤ submoduleDep p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 k, aevalIdentityInl p K n den ^ E * (Q - aevalIdentityInl_2 p K n u ^ a * B) ∈
      submoduleInProof_15 p K n k (rel p K n den num) * submoduleDep p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      aevalIdentityInl p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ submoduleInProof_15 p K n k (rel p K n den num)) * submoduleDep p _ K 1 k

def MvPolynomialDenCondition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → MatrixCoeffCarrier K n (α ⊕ β)) (A : Fin m → MatrixCoeffCarrier K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ submoduleDep p _ K τ γ ∧ P i ∈ submoduleDep p _ K 1 k ∧ R i ∈ submoduleDep p _ K 1 k ∧ A i ∈ submoduleDep p _ K 1 k ∧
      EvalCondition p K n den num (P i - aevalIdentityInl_2 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    EvalCondition p K n den num (aevalIdentityInl p K n den * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

def PrimeCharPCondition_175 : Prop := ∀ n N : ℕ, 0 < n → ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → aevalIdentityInl p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  MvPolynomialDenCondition p K n den num e u τ γ κ k → SubmoduleDenCondition p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

structure NumberFieldDenMvPolynomialCofData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : logDiscr F ≤ ρ * J
  small : ∀ g, varLocalHeight (c g) ≤ ρ * J
  size : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  denNeZero : derivationInProof_2 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, derivationInProof_2 c (z ∘ .inl) den * z (.inr l) = derivationInProof_2 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ intLogHeight M ≤ k * J

def MvPolynomialIsHomogeneousCondition_5 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, varLocalHeight (H.coeff a) ≤ r) ∧ eval y H = 0

def BirationalData : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * intLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
      aevalIdentityInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmoduleDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def DenMvPolynomialCondition_15 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ intLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
      MvPolynomialDenCondition p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def NumberFieldFinrankCondition_129 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    logDiscr F ≤ ρ * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intLogHeight (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def PrimeSubmoduleCondition_4 : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (MatrixCoeffCarrier K n ι)) (g : MatrixCoeffCarrier K n ι) (h ℓ t w v : Fin d → MatrixCoeffCarrier K n ι), g ∈ submoduleDep p _ K 1 c →
  (∀ i, h i ∈ submoduleDep p _ K 1 c ∧ ℓ i ∈ submoduleDep p _ K 1 c ∧ t i ∈ submoduleDep p _ K 1 c ∧ w i ∈ submoduleDep p _ K 1 c ∧ v i ∈ submoduleDep p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → MatrixCoeffCarrier K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ submoduleDep p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * submoduleDep p _ K 1 k

def NumberFieldFinrankCondition_202 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w

def MvPolynomialTotalDegreeCondition_37 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ), ∃ N : ℕ,
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, varLocalHeight (c g) ≤ L) →
    (∀ a, varLocalHeight ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, varLocalHeight (x l) ≤ L) → varLocalHeight (derivationInProof_2 c x f) ≤ N * L

def NumberFieldIdealCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * logDiscr F

def NumberFieldFinrankCondition_126 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intLogHeight m + C * logDiscr F

def NumberFieldLogCondition_2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ varLocalHeight (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def NumberFieldMaxCondition : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F ∧ ∀ x y : 𝓞 F,
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧ ht (x : F) ≤ varLocalHeight x ∧
  intLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x ∧
  (x ≠ 0 → intLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intLogHeight n

def NumberFieldIdealCondition_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (logDiscr F) * t w

abbrev ArithmeticCarrier_2 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def mvPolynomialInProof_28 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (ArithmeticCarrier_2 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

def PrimeCharPCondition_33 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : ArithmeticCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, SubmoduleDenCondition p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (ArithmeticCarrier_2 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := ArithmeticCarrier_2 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) K (l, q.2))
          (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def NumberFieldFinrankCondition_10 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * logDiscr F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infinitePlaceMult_2 β a b ≤ intLogHeight (Algebra.norm ℤ U) + N * logDiscr F

abbrev LeadInlCarrier (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev InrInlCarrier (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def LeadInlCarrier.polynomialMvPolynomial_5 {ι φ : Type} (f : φ) (s : Bool) : LeadInlCarrier ι φ := .inr (.inl (f, if s then 1 else 0))
def LeadInlCarrier.isOfFinOrderEqValuationIdentity {σ ν φ : Type} (o : Option σ) : LeadInlCarrier (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def inrInl_2 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : LeadInlCarrier ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (LeadInlCarrier.polynomialMvPolynomial_5 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def XIdentityGetCondition {γ ι ζ φ : Type} [Fintype φ] (𝒜 : UniformlyEncardCondition γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R),
    (IsUnit (derivationInProof_2 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalDerivation c t Θ 𝒜.W = 0 →
      let D := derivationInProof_2 c t 𝒜.D
      let β := fun f => evalDerivation c t Θ (𝒜.β f)
      (IsUnit (derivationInProof_2 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (LeadInlCarrier.polynomialMvPolynomial_5 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (inrInl_2 A x D β 2 true)) ∧
      derivationInProof_2 c' x den * x (.inl none) ^ e * ∏ f, β f =
        derivationInProof_2 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * inrInl_2 A x D β 2 true ∧
      (IsUnit (derivationInProof_2 c' x den) → ∀ w : InrInlCarrier ζ φ → R, (∀ l, derivationInProof_2 c' x den * w l = derivationInProof_2 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (LeadInlCarrier.polynomialMvPolynomial_5 f s) * evalDerivation c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * inrInl_2 A x D β 2 true =
          x (.inr (.inr 0)) * (inrInl_2 A x D β 3 false + w none * inrInl_2 A x D β 2 true))

def NatDegreeDenCondition : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ ι ζ φ) (A e : ℕ), 𝒜.W.natDegree = 1 →
  ∃ den cof num, XIdentityGetCondition 𝒜 A e den cof num

def DenCofCondition : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → XIdentityGetCondition 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n σ) (R : Fin m → φ → MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n ζ)
      (h : MvPolynomial σ (ResidueGeometry.PrimeFieldClosure p)), h ≠ 0 → h.totalDegree ≤ e → grpOver p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDep p _ _ 1 k ∧ 𝒜.SubfieldWittVectorCondition p n c f (Q i) (R i f)) →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', MvPolynomialDenCondition p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def BirationalDataCondition_4 : Prop := NumberFieldMaxCondition → ArithmeticCondition_64 → NumberFieldFinrankCondition_129
def BirationalDataCondition_2 : Prop := BallEtaleSizedIteratesData → PrimeSubmoduleCondition_4 → PrimeCharPCondition_33
def BirationalDataCondition_3 : Prop :=
  NumberFieldMaxCondition → NumberFieldFinrankCondition_129 → PrimeCharPCondition_33 → NumberFieldFinrankCondition_202 → MvPolynomialTotalDegreeCondition_37 → NumberFieldIdealCondition → BirationalData
def BirationalDataCondition_7 : Prop := BallEtaleSizedIteratesData → PrimeCharPCondition_175
def BirationalDataCondition_6 : Prop := NumberFieldMaxCondition → PrimeCharPCondition_175 → MvPolynomialTotalDegreeCondition_37 → BirationalData → DenMvPolynomialCondition_15
def SubmoduleMatrixCoreCondition_5 : Prop := NumberFieldMaxCondition → NumberFieldIdealCondition → NumberFieldFinrankCondition_126 → NumberFieldLogCondition_2 → NumberFieldFinrankCondition_10
def SubmoduleMatrixCoreCondition_7 : Prop := BallEtaleSizedIteratesData → MvPolynomialTotalDegreeCondition_37 → DenCofCondition
def SubmoduleMatrixCoreCondition_2 : Prop := NumberFieldMaxCondition → DenMvPolynomialCondition_15 → NumberFieldFinrankCondition_10 → NatDegreeDenCondition → DenCofCondition → NumberFieldLogCondition_2 →
  MvPolynomialTotalDegreeCondition_37 → IdealMvPolynomialCondition_21 (· = 1)
def SubmoduleMatrixCoreCondition_3 : Prop := NumberFieldMaxCondition → (NumberFieldIdealCondition_15 → NumberFieldIdealCondition) ∧ MvPolynomialTotalDegreeCondition_37 ∧ NumberFieldLogCondition_2
def SubmoduleMatrixCoreCondition_6 : Prop := NumberFieldMaxCondition → WittVectorMethod.Core.AddSubgroupMatrixCondition_5 → NumberFieldFinrankCondition_126 ∧ NumberFieldFinrankCondition_202

theorem maxBound_32 (hGGIndepHspanHsize : BallEtaleSizedIteratesData) (main : BirationalDataCondition_7) (lattice : WittVectorMethod.Core.AddSubgroupMatrixCondition_5) (bGt : NumberFieldMaxCondition)
    (cofInProof : NumberFieldIdealCondition_15) (integers : SubmoduleMatrixCoreCondition_3) (flowInProof_2 : SubmoduleMatrixCoreCondition_6) (wide : BirationalDataCondition_4)
    (algebraicIndependentGtIdeal : PrimeSubmoduleCondition_4) (algebra : BirationalDataCondition_2) (filterInProof_2 : BirationalDataCondition_3) (trueGt : BirationalDataCondition_6) (merge : SubmoduleMatrixCoreCondition_5)
    (matrixCard : NatDegreeDenCondition) (input : SubmoduleMatrixCoreCondition_7) (sumNeClosedBall : SubmoduleMatrixCoreCondition_2) : LiftCountCondition_2 := fun maxInProof_9 =>
  let ⟨finrankCastPos, bound, denominator⟩ := integers bGt
  let ⟨residue, short⟩ := flowInProof_2 bGt lattice
  sumNeClosedBall bGt (trueGt bGt (main hGGIndepHspanHsize) bound
      (filterInProof_2 bGt (wide bGt maxInProof_9) (algebra hGGIndepHspanHsize algebraicIndependentGtIdeal) short bound (finrankCastPos cofInProof)))
    (merge bGt (finrankCastPos cofInProof) residue denominator) matrixCard (input hGGIndepHspanHsize bound) denominator bound

end Arithmetic.V.DegreeOneTransfer
