import P.AbcPolynomialMethod.Specialization.Preimage

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def explicitBounds_87 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def PrimeSubmoduleCondition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ)
    (r : Pt p κ (ExplicitBoundsCarrier_2 K n ι)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (v a g h t w ℓ : ExplicitBoundsCarrier_2 K n ι) (u : φ → ExplicitBoundsCarrier_2 K n ι)
    (𝒳 : Submodule K (ExplicitBoundsCarrier_2 K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
    v - (1 + a * g) ∈ Arithmetic.submoduleInProof_15 p K n k r * submoduleDep p _ K 1 k → a ∈ submoduleDep p _ K 1 1 →
    g ∈ submoduleDep p _ K 1 k → t ∈ submoduleDep p _ K 1 1 → w ∈ submoduleDep p _ K 1 1 → h ∈ submoduleDep p _ K 1 k →
    ℓ ∈ submoduleDep p _ K 1 1 → ℓ ∈ submoduleDep p _ K τ (γ 2) → 𝒳 ≤ submoduleDep p _ K 1 k → 𝒳 ≤ submoduleDep p _ K τ (γ 1) →
    (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ submoduleDep p _ K 1 k, X - u f * B ∈ submoduleDep p _ K 1 k ∧
      X - u f * B ∈ submoduleDep p _ K τ (γ 0) ∧
      g * (X - u f * B) ∈ Arithmetic.submoduleInProof_15 p K n k r * submoduleDep p _ K 1 k) →
    g * h ∈ (𝒳 ⊔ Arithmetic.submoduleInProof_15 p K n k r) * submoduleDep p _ K 1 k → ℓ - (t * h + v * w) ∈
        Arithmetic.submoduleInProof_15 p K n k r →
    ℓ ∈ Arithmetic.null p K n k' r τ γ (explicitBounds_87 v u) 3

def PrimeCharPCondition_176 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ),
    0 < n →
    (∀ F : MvPolynomial ι ℤ, grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
      (aeval (aevalIdentity p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
    (∀ (κ : Type) (r : Pt p κ (ExplicitBoundsCarrier_2 K n ι)) (k : ℕ) (i : κ), 1 ≤ k →
      (r i).coeff 0 ^ p ^ (n - 1) ∈ Arithmetic.submoduleInProof_15 p K n k r) ∧
    (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
      grpOver p (fun _ : ι => n) K F ∈ submoduleDep p _ K τ (t₀ * F.totalDegree)) ∧
    ∀ (F : MvPolynomial ι K) (z : ι → ℤ),
      ev K _ (wittVector_2 p K z) (grpOver p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F

def MvPolynomialTotalDegreeCondition_27 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ Arithmetic.intLogHeight (1 + a * d ^ E) ∧
    Arithmetic.intLogHeight (1 + a * d ^ E) ≤ X + E * Arithmetic.intLogHeight d + 2 ∧ Arithmetic.intLogHeight a ≤ X + 1

def MvPolynomialTotalDegreeCondition_23 : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ),
    F.totalDegree ≤ k → 0 ≤ A → 0 ≤ B → (∀ a, Arithmetic.intLogHeight (F.coeff a) ≤ A) → (∀ l, Arithmetic.intLogHeight (z l) ≤ B) →
      Arithmetic.intLogHeight (eval z F) ≤ A + k * B + k * Fintype.card ι

abbrev CorollariesLogCotangentCarrier_2 (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}

abbrev ExplicitBoundsCarrier_13 (α β σ : Type) (κ : ℕ) : Type :=
  (α ⊕ β) ⊕ (Fin 3 ⊕ CorollariesLogCotangentCarrier_2 σ κ ⊕ CorollariesLogCotangentCarrier_2 σ κ × CorollariesLogCotangentCarrier_2 σ κ ⊕
    CorollariesLogCotangentCarrier_2 σ κ × CorollariesLogCotangentCarrier_2 σ κ)

abbrev ExplicitBoundsCarrier_9 (β σ : Type) (κ : ℕ) : Type :=
  β ⊕ (Fin 2 ⊕ CorollariesLogCotangentCarrier_2 σ κ × CorollariesLogCotangentCarrier_2 σ κ)

def explicitBounds_105 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m +
    2 * (k' + E + κ + 1) + a + 2

def aevalIdentity_19 {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)

def NumberFieldLogCondition_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ Arithmetic.intLogHeight N ≤ Fintype.card ι * B ∧
      (∀ l, Arithmetic.intLogHeight (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N

def ClsPrimesCondition_4 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) → (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
    ∃ u A B lam mu : φ → ℤ,
      (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
        Arithmetic.intLogHeight (u f) ≤ Arithmetic.intLogHeight (a f) ∧ Arithmetic.intLogHeight (A f) ≤ Arithmetic.intLogHeight (a f) ∧ Arithmetic.intLogHeight (B f) ≤ Arithmetic.intLogHeight b ∧
            Arithmetic.intLogHeight (lam f) ≤ Arithmetic.intLogHeight (a f) ∧
        Arithmetic.intLogHeight (mu f) ≤ Arithmetic.intLogHeight b + Arithmetic.intLogHeight (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, Arithmetic.intLogHeight (u f)

def ClsPrimesCondition_5 : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
    ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) +
        Real.log |(y : ℝ)|

abbrev ExplicitBoundsCarrier_11 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3

abbrev ExplicitBoundsCarrier_14 (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2

section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)

def mvPolynomialInProof_946 (σ ν : Type) (T : Finset φ) : MvPolynomial (ExplicitBoundsCarrier_11 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))

def mvPolynomialInProof_736 (σ : Type) (f : Option φ) : MvPolynomial (ExplicitBoundsCarrier_11 σ ν φ) ℤ :=
  X (.inl (some (.inr (bi f))))

def mvPolynomialInProof_817 : MvPolynomial (ExplicitBoundsCarrier_11 σ ν φ) ℤ :=
  rename .inl (aevalIdentity_19 k D) * (mvPolynomialInProof_736 bi σ none * mvPolynomialInProof_946 σ ν Finset.univ)

def mvPolynomialInProof_1017 : ExplicitBoundsCarrier_14 ζ φ → MvPolynomial (ExplicitBoundsCarrier_11 σ ν φ) ℤ
  | .inl (f, w) => rename .inl (aevalIdentity_19 k (b f w)) * (X (.inr (.inl f)) *
      mvPolynomialInProof_736 bi σ none * mvPolynomialInProof_946 σ ν Finset.univ)
  | .inr (f, i) => rename .inl (aevalIdentity_19 k D) * (mvPolynomialInProof_946 σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * mvPolynomialInProof_736 bi σ (some f) * X (.inr (.inl none)) ^ a
      else mvPolynomialInProof_736 bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) *
          X (.inr (.inl (some f))) ^ a))

end

def twoInProof_7 (n k k' hCardEqBy_13 hCardEqBy_16 commuteInProof_59 twoInProof_2 : ℕ) : ℕ :=
  8 * (n * k + 2) * (commuteInProof_59 + 1) * (hCardEqBy_13 + hCardEqBy_16 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * twoInProof_2 + n * k + 3

end ExplicitBounds.SharpInequalityReduction
