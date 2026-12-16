import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def submoduleInProof_141 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :=
  restrictSupport K {a | depInProof_3 p n k τ a ≤ N}
def submoduleInProof_111 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :=
  restrictSupport K {a | depInProof_3 p n k τ a = N}
open Classical in
def pNeTotalDegree (n : ℕ) (hn : 0 < n) : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) →ₐ[K] idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) :=
  aeval fun v => if v = tendstoAtTop n hn then 1 else X v
def algebraicIndependent_2 : ArithmeticCarrier ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def inrInl_9 (n : ℕ) (hn : 0 < n) : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) := X (tendstoAtTop n hn) ^ p ^ (n - 1)
def inrInl_8 (n : ℕ) : Pt p (ArithmeticCarrier ι φ s) (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + wittVector_26 p K n
  | l => aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K l
end

def arithmeticInProof_29 (n k : ℕ) : ℕ := 3 * mvPolynomialSupport n k * k ^ 3

def PrimeSubmoduleCondition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)),
  (F ∈ submoduleInProof_141 p K n k τ N → G ∈ submoduleInProof_141 p K n k τ N' → supportMonomial p K n k hn τ (N + N') (F * G) = supportMonomial p K n k hn τ N F * supportMonomial p K n k hn τ N' G) ∧
  supportMonomial (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (tendstoAtTop n hn) ^ N' ∧
  supportMonomial p K n k hn τ N (F + G) = supportMonomial p K n k hn τ N F + supportMonomial p K n k hn τ N G ∧
  (∀ c : K, supportMonomial p K n k hn τ N (c • F) = c • supportMonomial p K n k hn τ N F) ∧
  (F ∈ submoduleInProof_141 p K n k τ N → supportMonomial p K n k hn τ N F ∈ submoduleInProof_111 p K n k τ N) ∧
  (∀ d : ℝ, F ∈ submoduleDep p _ K 1 d → supportMonomial p K n k hn τ N F ∈ submoduleDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ submoduleDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d → supportMonomial p K n k hn τ N F ∈ submoduleDep p _ K algebraicIndependent_2 d) ∧
  (∀ E : ℕ, F ∈ submoduleDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submoduleInProof_141 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ submoduleInProof_111 p K n k τ N → supportMonomial p K n k hn τ N (pNeTotalDegree K n hn G) = G)

def PrimeRestrictSupportCondition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : idealMvPowerSeries K (fun _ : ι => n)),
  aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (tendstoAtTop n hn) = 0} ∧
  aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ P ∈ submoduleDep p _ K algebraicIndependent_2 0 ∧
  (∀ d e : ℝ, P ∈ submoduleDep p _ K 1 d → P ∈ submoduleDep p _ K (fun l => (zilberPinkHeightsIdentity n k τ l : ℝ)) e →
    aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ P ∈ submoduleDep p _ K (inlInr_3 n k τ) (e + (n - 1) * d) ∧
    aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ P ∈ submoduleDep p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ (grpOver p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    grpOver p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → ArithmeticCarrier ι φ s) U))

def MvPolynomialPrimeCondition_6 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (WittVector.map (aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ).toRingHom (subfieldInProof_49 p n ρ i)).coeff j =
    (wittVector_5 p (ResidueGeometry.PrimeFieldClosure p) n (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) *
      aeval (inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n) (hom (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) (ρ i))).coeff j ∧
  pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn ((subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
    (aeval (inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n) (hom (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) (ρ i))).coeff j

def MvPolynomialPrimeCondition_8 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈ submoduleInProof_111 p (ResidueGeometry.PrimeFieldClosure p) n k τ (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i) * p ^ j)

def MvPolynomialPrimeCondition_11 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ c ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_49 p n ρ), ∀ A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k,
    aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ (c * A) ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ) (arithmeticInProof_29 n k) ∧
    supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_29 n k) (aevalIdentityInl_3 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ (c * A)) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (subfieldInProof_16 (s := s) p n k τ ρ u) * submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (2 * (arithmeticInProof_29 n k : ℝ))

def PrimeWittVectorCondition_5 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (kkImpl : ℕ), ∀ j < n,
  (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkImpl).coeff j ∈ submoduleInProof_141 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = aevalIff_5 ∧ 0 < v.1.2}

def PrimeWittVectorCondition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support, ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def ArithmeticCondition_230 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → PrimeWittVectorCondition_5 → PrimeWittVectorCondition_7 → MvPolynomialPrimeCondition_6 → MvPolynomialPrimeCondition_8 → MvPolynomialPrimeCondition_11

def NumberFieldGermCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k,
    aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_33 p n u g j f * A) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ) (arithmeticInProof_29 n k) ∧
    supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_29 n k) (aevalIdentityInl_3 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_33 p n u g j f * A)) ∈
      (Submodule.span _ {subfieldInProof_30 (s := s) p n g j f} ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (subfieldInProof_16 (s := s) p n k τ ρ u)) *
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (2 * (arithmeticInProof_29 n k : ℝ))

def MvPolynomialPrimeCondition_4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι φ s => n),
    α ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧ β ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧ γ ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧
    1 = inrInl_9 p _ n hn ^ a * α + grpOver p _ _ (X (inrInProof j f 0)) ^ G * β +
      ((subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def MvPolynomialPrimeCondition_5 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), 0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : ArithmeticCarrier_3 κ φ s),
  ((subfieldInProof_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_53 n k τ ρ u i)) ∧
    ((subfieldInProof_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (subfieldInProof_16 (s := s) p n k τ ρ u)

def LangCondition_2 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → MvPolynomialPrimeCondition_5 → NumberFieldGermCondition

def CardMvPolynomialCondition_19 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card φ ≤ k → 0 < n → n ≤ k →
  ∀ (AevalIdentitySubmoduleSystem : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ →
  (∀ l, 0 ≤ τ l ∧ (zilberPinkHeightsIdentity n k τ l : ℝ) ≤ mvPolynomialSupport n k * τ l + 1 ∧ zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (mvPolynomialSupport n k : ℝ) * γ i + n * k ≤ arithmeticInProof_15 n k γ i ∧
    n * k + arithmeticInProof_15 n k γ i ≤ arithmeticInProof_29 n k ∧ subgroupInProof_14 n k * arithmeticInProof_15 n k γ i ≤ inrAevalIff_2 k γ i) ∧
  4 * arithmeticInProof_29 n k + 2 * k ≤ traceEqMul k

def ArithmeticCondition_330 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → MvPolynomialPrimeCondition_11 → NumberFieldGermCondition → MvPolynomialPrimeCondition_4 → MvPolynomialPrimeCondition_5 → CardMvPolynomialCondition_19 → CardMvPolynomialCondition_10

end Arithmetic.E.ConstantHAbcStatementCondition
