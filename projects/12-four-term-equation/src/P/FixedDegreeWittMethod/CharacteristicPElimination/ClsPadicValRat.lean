module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AvoidsCenters

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.RationalPointInProof

def PrimeCharPCondition_35 : Prop := BallEtaleSizedIteratesData → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : MatrixCoeffCarrier K n (α ⊕ β))
  (I : ProjectiveVarietiesCondition fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ submoduleDep p _ K 1 b →
  aevalIdentityInl p K n den ^ e * A - C * Y ∈ maximalIdealIdentity p K n (θ + 1 : ℕ) b (rel p K n den num) * submoduleDep p _ K 1 b → asIdealEqP p 1 I ≤ θ →
  aevalIdentityInl p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ submoduleInProof_15 p K n b (rel p K n den num)) *
      submoduleDep p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)

def maximalIdealEqLog {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
def PrimeSubmoduleCondition_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : Pt p κ (MatrixCoeffCarrier K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : MatrixCoeffCarrier K n ι) (u : φ → MatrixCoeffCarrier K n ι) (𝒳 : Submodule K (MatrixCoeffCarrier K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ submoduleInProof_15 p K n k r * submoduleDep p _ K 1 k → a ∈ submoduleDep p _ K 1 1 → g ∈ submoduleDep p _ K 1 k → t ∈ submoduleDep p _ K 1 1 →
  w ∈ submoduleDep p _ K 1 1 → h ∈ submoduleDep p _ K 1 k → ℓ ∈ submoduleDep p _ K 1 1 → ℓ ∈ submoduleDep p _ K τ (γ 2) → 𝒳 ≤ submoduleDep p _ K 1 k → 𝒳 ≤ submoduleDep p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ submoduleDep p _ K 1 k, X - u f * B ∈ submoduleDep p _ K 1 k ∧ X - u f * B ∈ submoduleDep p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ submoduleInProof_15 p K n k r * submoduleDep p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ submoduleInProof_15 p K n k r) * submoduleDep p _ K 1 k → ℓ - (t * h + v * w) ∈ submoduleInProof_15 p K n k r →
  ℓ ∈ null p K n k' r τ γ (maximalIdealEqLog v u) 3
def PrimeCharPCondition_76 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (aevalIdentity p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : Pt p κ (MatrixCoeffCarrier K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ submoduleInProof_15 p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    grpOver p (fun _ : ι => n) K F ∈ submoduleDep p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (wittVector_2 p K z) (grpOver p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
def MvPolynomialTotalDegreeCondition_27 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ intLogHeight (1 + a * d ^ E) ∧ intLogHeight (1 + a * d ^ E) ≤ X + E * intLogHeight d + 2 ∧ intLogHeight a ≤ X + 1
def MvPolynomialTotalDegreeCondition_23 : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, intLogHeight (F.coeff a) ≤ A) → (∀ l, intLogHeight (z l) ≤ B) → intLogHeight (eval z F) ≤ A + k * B + k * Fintype.card ι
abbrev DegreeMvPolynomialCarrier (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
def MvPolynomialIsHomogeneousCondition_22 : Prop := NumberFieldLogCondition_5 → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (DegreeMvPolynomialCarrier σ κ))
  (_ : DecidableEq (DegreeMvPolynomialCarrier σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, intLogHeight (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ intLogHeight v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroCondition κ m J H ∧ eval x H = 0) →
    ∃ (t : DegreeMvPolynomialCarrier σ κ → ℤ) (w y : DegreeMvPolynomialCarrier σ κ → DegreeMvPolynomialCarrier σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ intLogHeight (Matrix.of y).det ≤ C * intLogHeight v ∧
      ∀ b i, intLogHeight (y b i) ≤ intLogHeight v - J / (4 * m) ∧ intLogHeight (t b) ≤ intLogHeight v ∧ intLogHeight (w b i) ≤ intLogHeight v
def DenMvPolynomialCondition_8 (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, intLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → CharZeroCondition k Q J den → (∀ l, CharZeroCondition k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, intLogHeight (z (.inl (u f))) / J → M ≠ 0 → intLogHeight M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) τ γ,
      DegSubmoduleDepLocDenData p (ResidueGeometry.PrimeFieldClosure p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroCondition κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def PrimeCharPCondition_163 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatrixCoeffCarrier K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    aevalIdentityInl p K n (β := β) den ≠ 0 → DegSubmoduleDepLocDenData p K n den num e u k P → ∃ 𝒳, SubmoduleDegSubmoduleDepDenData p K n den num e u a t κ E k' P 𝒳

def MvPolynomialIsHomogeneousCondition_79 (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (DegreeMvPolynomialCarrier σ κ)] [DecidableEq (DegreeMvPolynomialCarrier σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, intLogHeight (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ intLogHeight v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroCondition κ m J H ∧ eval x H = 0) →
    ∃ (t : DegreeMvPolynomialCarrier σ κ → ℤ) (w y : DegreeMvPolynomialCarrier σ κ → DegreeMvPolynomialCarrier σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ intLogHeight (Matrix.of y).det ≤ C * intLogHeight v ∧
      ∀ b i, intLogHeight (y b i) ≤ intLogHeight v - J / (4 * m) ∧ intLogHeight (t b) ≤ intLogHeight v ∧ intLogHeight (w b i) ≤ intLogHeight v

abbrev SubalgebraCarrier (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ DegreeMvPolynomialCarrier σ κ ⊕ DegreeMvPolynomialCarrier σ κ × DegreeMvPolynomialCarrier σ κ ⊕ DegreeMvPolynomialCarrier σ κ × DegreeMvPolynomialCarrier σ κ)
abbrev subalgebraInProof_9 (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ DegreeMvPolynomialCarrier σ κ × DegreeMvPolynomialCarrier σ κ)
def arithmeticSubmoduleMatrix_24 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2

def MulIdentityCardCondition : Prop := BallEtaleSizedIteratesData → PrimeSubmoduleCondition_5 → PrimeCharPCondition_76 → MvPolynomialTotalDegreeCondition_27 → MvPolynomialTotalDegreeCondition_23 →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ mulIdentity_70 mulIdentity_1577 AevalIdentitySubmoduleSystem : ℕ)
    [Fintype (DegreeMvPolynomialCarrier σ κ)] [DecidableEq (DegreeMvPolynomialCarrier σ κ)], 0 < n → 0 < k → 0 < m →
    PrimeCharPCondition_163 (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → MvPolynomialIsHomogeneousCondition_79 σ κ m k J₁ C₁ →
    NumberFieldMvPolynomialCondition_109 (SubalgebraCarrier α β σ κ) (subalgebraInProof_9 β σ κ) (Option φ) n 3 mulIdentity_70 mulIdentity_1577 AevalIdentitySubmoduleSystem → arithmeticSubmoduleMatrix_24 k κ E k' m C₁ (k * (k * t + 1)) ≤ mulIdentity_70 →
    DenMvPolynomialCondition_8 α β σ φ n k κ m (mulIdentity_1577 + J₁ + k * Fintype.card α + 4 * AevalIdentitySubmoduleSystem + 1) (2 * AevalIdentitySubmoduleSystem + 1)

def ArithmeticSubmoduleMatrixCondition_23 : Prop := PrimeSubmoduleCondition_5 → PrimeCharPCondition_76 → MvPolynomialTotalDegreeCondition_27 → MvPolynomialTotalDegreeCondition_23 → MvPolynomialIsHomogeneousCondition_22 → BirationalDataCondition

def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
def MvPolynomialTotalDegreeCondition_30 : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → CharZeroCondition k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → ValuationSubmonoidCondition k m J t
def MvPolynomialInjectiveCondition : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → CharZeroCondition k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  CharZeroCondition k' Q J (rename e F * monomial a 1) ∧ CharZeroCondition k' Q J (rename e F * (monomial a 1 - monomial a' 1))
def HeightLogHeightCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ intLogHeight N ≤ Fintype.card ι * B ∧ (∀ l, intLogHeight (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
def ClsPrimesCondition : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      intLogHeight (u f) ≤ intLogHeight (a f) ∧ intLogHeight (A f) ≤ intLogHeight (a f) ∧ intLogHeight (B f) ≤ intLogHeight b ∧ intLogHeight (lam f) ≤ intLogHeight (a f) ∧ intLogHeight (mu f) ≤ intLogHeight b + intLogHeight (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, intLogHeight (u f)
def ClsPrimesCondition_3 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
abbrev LeadInlCarrier (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
abbrev MvPolynomialInlCarrier (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def optionEquivLeftEqZero (σ ν : Type) (T : Finset φ) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
def eighthPowerGapRatio (σ : Type) (f : Option φ) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
def mvPolynomialInProof_238 : MvPolynomial (LeadInlCarrier σ ν φ) ℤ := rename .inl (hom k D) * (eighthPowerGapRatio bi σ none * optionEquivLeftEqZero σ ν Finset.univ)
def mvPolynomialInProof_189 : MvPolynomialInlCarrier ζ φ → MvPolynomial (LeadInlCarrier σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * eighthPowerGapRatio bi σ none * optionEquivLeftEqZero σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (optionEquivLeftEqZero σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * eighthPowerGapRatio bi σ (some f) * X (.inr (.inl none)) ^ a
      else eighthPowerGapRatio bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
def PrimeMvPolynomialCondition_39 : Prop := BallEtaleSizedIteratesData → MvPolynomialTotalDegreeCondition_30 → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n σ)
    (R : Option φ → MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ submoduleDep p _ _ 1 k → (∀ f, R f ∈ submoduleDep p _ _ 1 k ∧ SubfieldIsUnitCondition p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, DegSubmoduleDepLocDenData p (ResidueGeometry.PrimeFieldClosure p) n (up p (mvPolynomialInProof_238 k D bi)) (fun l => up p (mvPolynomialInProof_189 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : LeadInlCarrier σ ν φ ⊕ MvPolynomialInlCarrier ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ submoduleDep p _ _ τ (t₀ * (n * k : ℕ))
def PrimeMvPolynomialCondition_70 (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n σ)
    (R : Option φ → MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ submoduleDep p _ _ 1 k → (∀ f, R f ∈ submoduleDep p _ _ 1 k ∧ SubfieldIsUnitCondition p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, DegSubmoduleDepLocDenData p (ResidueGeometry.PrimeFieldClosure p) n (up p (mvPolynomialInProof_238 k D bi)) (fun l => up p (mvPolynomialInProof_189 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : LeadInlCarrier σ ν φ ⊕ MvPolynomialInlCarrier ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ submoduleDep p _ _ τ (t₀ * (n * k : ℕ))

def arithmeticSubmoduleMatrix_22 (n k k' hCardEqBy_13 hCardEqBy_16 commuteInProof_59 twoInProof_2 : ℕ) : ℕ :=
  8 * (n * k + 2) * (commuteInProof_59 + 1) * (hCardEqBy_13 + hCardEqBy_16 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * twoInProof_2 + n * k + 3

def ArithmeticSubmoduleMatrixCondition_18 : Prop := MvPolynomialTotalDegreeCondition_30 → MvPolynomialInjectiveCondition → HeightLogHeightCondition_2 → ClsPrimesCondition → ClsPrimesCondition_3 → MvPolynomialTotalDegreeCondition_23 →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' realInProof_132 κ m clsInProof_15 hMulEqOne_4 : ℕ),
    0 < n → 0 < k → PrimeMvPolynomialCondition_70 σ ν ζ φ n k k' →
    DenMvPolynomialCondition_8 (LeadInlCarrier σ ν φ) (MvPolynomialInlCarrier ζ φ) (Option σ) φ n realInProof_132 κ m clsInProof_15 hMulEqOne_4 →
    arithmeticSubmoduleMatrix_22 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ realInProof_132 →
    MvPolynomialClsCondition σ ν ζ φ n k κ m (clsInProof_15 + realInProof_132 * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * hMulEqOne_4 + 1)
      (3 * hMulEqOne_4 + 2 * n * k ^ 2 + 1)

def ArithmeticSubmoduleMatrixCondition_22 : Prop := ArithmeticSubmoduleMatrixCondition_18 → MvPolynomialTotalDegreeCondition_30 → MvPolynomialInjectiveCondition → HeightLogHeightCondition_2 → ClsPrimesCondition → ClsPrimesCondition_3 → MvPolynomialTotalDegreeCondition_23 → PrimeMvPolynomialCondition_39 → SubmoduleSubmoduleCondition_5

end Arithmetic.WittVectorMethod.IntegerPointTransfer
