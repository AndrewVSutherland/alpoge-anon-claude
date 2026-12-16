import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]
def index (Γ : ℕ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) : ℕ := Finsupp.weight (fun v => p ^ v.1.2 * (Γ - 2 * v.1.2)) I
def filterInProof_3 [Fintype κ] (x : Pt p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : MatrixCoeffCarrier K (m + 1) ι) : idealMvPowerSeries S fun _ : κ => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * aevalIdentity p (fun _ : κ => m + 1) S k) Q
def SubmoduleCondition (Γ θ : ℕ) (x : Pt p ι S) (Q : MatrixCoeffCarrier K (m + 1) ι) (𝔅 : Submodule K S) : Prop :=
  ∀ I, index p m Γ I < θ * p ^ m → (shift p m x Q).coeff I ∈ 𝔅
def FilterAevalIdentityCondition (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (c : ℕ) (a : WittVector p S) : Prop :=
  OfEquivEquivCondition p K (m + 1) w c a ∧ ∃ a', a * a' = 1 ∧ OfEquivEquivCondition p K (m + 1) w c a'
def FilterAevalIdentityCondition_2 (B T : ℕ) (Q : MatrixCoeffCarrier K (m + 1) ι) : Prop := ∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
  ∀ I ∈ (filterInProof_3 p m (aevalIdentity p (fun _ : ι => m + 1) K) (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q).support,
    mapDomainEqDegree p I () ≤ T * p ^ m
def AevalIdentityMatrixDependent_2 {σ ν : Type} [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ k : ℕ)
    (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E ≤ k, (mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0 ^ (E * p ^ m) * Q ∈
    maximalIdealIdentity p K (m + 1) θ k (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * submoduleDep p _ K 1 k
end Defs

def CardCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y B : ℕ), 0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → B ≤ 2 ^ l → y + 4 ≤ l →
  (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y →
    ∃ Q, SupportNatAbsCondition p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q ∧
      AevalIdentityMatrixDependent_2 p (2 ^ l) ρ (card ν * (l - y - 4)) (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) Q ∧
      FilterAevalIdentityCondition_2 p (2 ^ l) B (l + g * (10 * g + 15 + y)) Q

def PrimeCharPCondition_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ : ℕ) (K κ μ : Type) [Field K] [CharP K p] [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ], 2 * m ≤ Γ → ∃ M : (ProjectiveVarietiesCondition fun _ : κ => m + 1) → (ProjectiveVarietiesCondition fun _ : μ => m + 1) → MatrixCoeffCarrier K (m + 1) (κ × μ),
    (∀ I' I, ∀ b ∈ (M I' I).support, (∀ i, ∑ k, mapDomainEqDegree p b (i, k) = mapDomainEqDegree p I' i) ∧ (∀ k, ∑ i, mapDomainEqDegree p b (i, k) = mapDomainEqDegree p I k) ∧
      index p m Γ I' + 2 * Finsupp.weight (fun v => v.1.2 * p ^ v.1.2) b ≤ index p m Γ I) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (a : Matrix κ μ (WittVector p S)) (I : ProjectiveVarietiesCondition fun _ : μ => m + 1),
      (∀ (ι : Type) (x : Pt p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : MatrixCoeffCarrier K (m + 1) ι),
        (filterInProof_3 p m x (ν * a) Q).coeff I =
          ∑ I' ∈ (filterInProof_3 p m x ν Q).support, (filterInProof_3 p m x ν Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)) ∧
      ∀ (x : Pt p κ S) (Q : MatrixCoeffCarrier K (m + 1) κ), (filterInProof_3 p m x a Q).coeff I =
        ∑ I' ∈ (shift p m x Q).support, (shift p m x Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)

def PhaseSurjectiveSurjectivePhaseData : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (Φ : ℤ → Submodule K S) (ω : (elimInr fun _ : κ => m + 1) → ℤ), Monotone Φ → (1 : S) ∈ Φ 0 →
  (∀ a b, Φ a * Φ b ≤ Φ (a + b)) →
  let N : ℤ → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  (∀ γ a b, N γ a → N γ b → N γ (a + b) ∧ N γ (-a)) ∧ (∀ γ γ' a b, N γ a → N γ' b → N (γ + γ') (a * b)) ∧
    ∀ (ι : Type) (γ : ι → ℤ) (η : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1)), (∀ l, N (γ l) (η l)) →
      ∀ (I' : ProjectiveVarietiesCondition fun _ : ι => m + 1) I, (ev K _ η (monomial I' 1)).coeff I ∈
        Φ (Finsupp.weight ω I - Finsupp.weight (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I')

def AddSubgroupMvPolynomialCondition : Prop := ∀ (A ι : Type) [CommRing A] [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
  (h : ι → MvPolynomial ι A) (B : Matrix ι ι A), Monotone Φ → (1 : A) ∈ Φ 0 →
  (∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) → (∀ i, (h i).coeff 0 = 0 ∧ ∀ a, (h i).coeff a ∈ Φ c) →
  (∀ i j, B i j ∈ Φ c) → B * (Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)) = 1 →
    ∃ g : ι → MvPolynomial ι A, ∀ i, (g i).coeff 0 = 0 ∧ (∀ a, (g i).coeff a ∈ Φ (3 * c * a.degree)) ∧
      (∀ a ∈ (aeval g (h i) - X i).support, t < a.degree) ∧ ∀ a ∈ (aeval h (g i) - X i).support, t < a.degree

def MvPolynomialTotalDegreeCondition_15 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (A : Finset K) (d t : ℕ) (f : MvPolynomial ι K),
  f.totalDegree ≤ d → card ι * d < A.card * t →
  (∀ a : ι → K, (∀ l, a l ∈ A) → ∀ b ∈ (aeval (fun l => C (a l) + X l) f : MvPolynomial ι K).support, t ≤ b.degree) → f = 0

def PrimeCharPCondition_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ B T d c : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι S)
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → B < p →
  2 * card ι * d < B → Q ∈ submoduleDep p _ K 1 d → FilterAevalIdentityCondition_2 p m B T Q → (∀ l a, OfEquivEquivCondition p K (m + 1) w c (ν l a)) →
  SubmoduleCondition p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m → (T + 1) * p ^ m ≤ mapDomainEqDegree p I k →
    (filterInProof_3 p m x ν Q).coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w (c * d : ℕ)

def PrimeCharPCondition_56 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : ProjectiveVarietiesCondition fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ submoduleDep p _ K 1 k → AevalIdentityMatrixDependent_2 p m ρ t k Q → (∀ l, OfEquivEquivCondition p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCondition p K (m + 1) w c (v l a)) →
  FilterAevalIdentityCondition p m K w c (mvPolynomialWittVector p K x (matrixDependent ρ)) → SubmoduleCondition p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m →
  ∑ a ∈ Aᶜ, mapDomainEqDegree p I a + 3 * p ^ m ≤ t * p ^ m → (filterInProof_3 p m x v Q).coeff I ∈
    (𝔅 ⊔ submoduleInProof_57 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (mvPolynomialWittVector p K x (ρ i.1)) fun a => ∑ l, mvPolynomialWittVector p K x (pderiv l (ρ i.1)) * v l a) *
      submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def PrimeCharPCondition_53 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (x u' t : Pt p ι S) (u : WittVector p S)
  (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : ProjectiveVarietiesCondition fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k → Q ∈ submoduleDep p _ K 1 k →
  SubmoduleDepWittVectorCondition p m K Q D k e ε N → (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) → (∀ l, t l * u' l = u ^ ε) →
  (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) →
  (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) → FilterAevalIdentityCondition p m K w c u →
  (∀ l, FilterAevalIdentityCondition p m K w c (x l)) → (∀ i, OfEquivEquivCondition p K (m + 1) w c (y i)) → SubmoduleCondition p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m → u.coeff 0 ^ ((N + δ) * p ^ m) * (filterInProof_3 p m x v Q).coeff I ∈
    Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} *
      submoduleInProof_17 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submoduleInProof_17 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def PrimeCharPCondition_34 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y G s : ℕ) (K S : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (I : ProjectiveVarietiesCondition fun _ : Fin N × Fin N => m + 1), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) → (∀ q, q.2 < q.1 → b q = 0) →
  (∀ k, σ k ≤ s) → 2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m → (∀ i, ∑ k, mapDomainEqDegree p I (i, k) ≤ T * p ^ m) →
  (∀ k, ∑ i, mapDomainEqDegree p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, mapDomainEqDegree p I (i, k) + y * p ^ m →
  ∑ k, σ k * ∑ i, mapDomainEqDegree p I (i, k) + s * p ^ m ≤ G * p ^ m →
    v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I 1) ∈
      Submodule.span K {(∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ ((T - 2 * y - 1) * p ^ m)} *
        submoduleInProof_17 p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b) (G + N * T : ℕ)

def PrimeCharPCondition_11 (G : ℕ → ℕ → ℕ) : Prop := ∀ m d : ℕ, ∃ e ≤ G m d, ∀ (p : ℕ) [Fact p.Prime], G m d < p →
  ∀ (K S ι : Type) [Field K] [CharP K p] [Infinite K] [CommRing S] [Algebra K S] [Fintype ι] [DecidableEq ι]
    (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (𝔅 : Submodule K S) (l : ι) (t : ℕ), Q ≠ 0 → (∀ a ∈ Q.support, ∀ i, mapDomainEqDegree p a i ≤ d * p ^ m) →
    (∀ I, asIdealEqP p 1 I ≤ ((card ι - 1) * d + 1 : ℕ) → (shift p m x Q).coeff I ∈ 𝔅) →
    (x l).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(x l).coeff 0 ^ ((e + t) * p ^ m)} *
      submoduleInProof_17 p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((x l).coeff 0)) (G m d * (t + 1) : ℕ) ⊔
      𝔅 * submoduleInProof_17 p K (m + 1) x (G m d * (t + 1) : ℕ)

def NcardConditionCardConditionCondition : Prop := ComputableAddSubgroupCondition → PrimeCharPCondition_29 → CardCondition_3
def ArithmeticFixedDegreeCondition_9 : Prop := PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_19
def ArithmeticFixedDegreeCondition_2 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_19 → MvPolynomialTotalDegreeCondition_15 → PrimeCharPCondition_20
def ArithmeticFixedDegreeCondition_10 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_19 → AddSubgroupMvPolynomialCondition → PrimeCharPCondition_56
def ArithmeticFixedDegreeCondition_16 : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCondition_19 → PrimeCharPCondition_53
def ArithmeticFixedDegreeCondition : Prop := UniformlyEncardCondition.PrimeCharPCondition_2 → MonotoneConditionCondition → (∀ a, PrimeCharPCondition_28 a (existsLogCard a 1)) →
  PrimeCharPCondition_11 fun m d => existsLogCard (m + 2) 2 d

end Arithmetic.FixedDegree
