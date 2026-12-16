import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
import P.AbcPolynomialMethod.WittTaylorShifts.ENNReal2
import P.AbcPolynomialMethod.Specialization.Preimage
import P.AbcPolynomialMethod.WittTaylorShifts.LogValue

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.EffectiveForm
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def depInProof_2 (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def HermiteCondition {ι S : Type} [CommRing S] (w : ℕ) (P : idealMvPowerSeries S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => depInProof_2 p m v.1.2) a

def zMemRange {ι S : Type} [CommRing S] (w : ℕ) (P : idealMvPowerSeries S fun _ : ι => m + 1) : idealMvPowerSeries S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => depInProof_2 p m v.1.2) w P

def natDegreeNeEval {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (idealMvPowerSeries S fun _ : ι => m + 1) →ₐ[S] idealMvPowerSeries S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S) (Q :
    SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) :
    idealMvPowerSeries S fun _ : ι => m + 1 := ev K _ (Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) x + aevalIdentity p _ S) Q

def CharZeroIntermediateFieldCondition_2 {ι κ S : Type} [Fintype κ] [CommRing S] (x : Pt p ι S) (J : ι → κ → S)
    (x' : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1)) : Prop :=
        ∀ v : elimInr fun _ : ι => m + 1, HermiteCondition p m (depInProof_2 p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - natDegreeNeEval p m J (X v))

def HermiteConditionCondition (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', CharZeroIntermediateFieldCondition_2 p m x J x' ∧ ∀ f : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι, ev K _ x f = 0
        →
        HermiteCondition p m t (ev K _ x' f)

def matrixDependent {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def AevalIdentityMatrixDependent (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) (σ
        ⊕ ν)) : Prop :=
  ∃ E : ℕ, (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p
      (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i =>
        SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ submoduleDep_3 p (fun _ : ν => m + 1) K 1 θ})

def SubmoduleDepWittVectorCondition (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι)
    (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ submoduleDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, SharpInequalityReduction.CoeffCondition_7 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def IntMetricSpaceMulActionDepClass {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def SupportNatAbsCondition (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, mapDomainEqDegree p a l ≤ (D + 1) * p ^ m) ∧ AevalIdentityMatrixDependent p m K ρ θ Q ∧
    ∀ e ε N, IntMetricSpaceMulActionDepClass p D W e ε N → SubmoduleDepWittVectorCondition p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def PrimeENNRealCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
  0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * PrimeCharPCondition_6.eNNReal_3 p (m := 2 ^ l) x
      (fun b => Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
          16 * PrimeCharPCondition_6.eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)

def ComputableAddSubgroupCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
  64 * s * H ≤ 2 ^ 2 ^ y → ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (SharpInequalityReduction.natCastNonneg p
          i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard
          <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def PrimeCharPCondition_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin s) K) s m, (∀ v, PolynomialCondition
      (SharpInequalityReduction.elimInProof_12 p) (SharpInequalityReduction.elimInProof_12 p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * SharpInequalityReduction.elimInProof_12 p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin s) A) (v : Fin s × Fin m),
      (SharpInequalityReduction.mvPolynomialWittVector p K x (Matrix.of
          fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * SharpInequalityReduction.elimInProof_12 p v) *
        (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (SharpInequalityReduction.mvPolynomialWittVector p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def PrimeCharPCondition_24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
    (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y → ∃ Q, SupportNatAbsCondition p (2 ^ l) K ρ (l + 10 * g + 10)
        (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def PrimeShiftCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) (x : Pt p ι S) (J : ι → κ → S)
      (x' : Pt p ι (idealMvPowerSeries S fun _ : κ => m + 1)) (w : ℕ),
  HermiteCondition p m w (shift p m x Q) → CharZeroIntermediateFieldCondition_2 p m x J x' →
    HermiteCondition p m w (ev K _ x' Q) ∧ zMemRange p m w (ev K _ x' Q) = natDegreeNeEval p m J (zMemRange p m w (shift p m x Q))

def PrimeCharPCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : Pt p ι S) (J : ι → κ → S), (CharZeroIntermediateFieldCondition_2 p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * aevalIdentity p (fun _ : κ => m + 1) S k) ∧
    ∀ x', CharZeroIntermediateFieldCondition_2 p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      CharZeroIntermediateFieldCondition_2 p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def PrimeCharPCondition_58 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, SharpInequalityReduction.CoeffCondition_7 (m + 1) (eval x (ρ i)) 0) →
  AevalPderivCondition T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', CharZeroIntermediateFieldCondition_2 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        HermiteCondition p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def PrimeCharPCondition_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : Pt p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, SharpInequalityReduction.CoeffCondition_7 (m + 1) (SharpInequalityReduction.mvPolynomialWittVector p K x (ρ i)) 0) →
  AevalPderivCondition T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (SharpInequalityReduction.mvPolynomialWittVector p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    HermiteConditionCondition p m K x J

def PrimeCharPCondition_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) (x : Pt
      p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  HermiteCondition p m w (shift p m x Q) → HermiteConditionCondition p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), natDegreeNeEval p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((zMemRange p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          natDegreeNeEval p m ν ((zMemRange p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def PrimeCharPCondition_61 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) (σ ⊕ ν)) (x
      : Pt p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), AevalIdentityMatrixDependent p m K ρ θ Q →
      (∀ i, SharpInequalityReduction.CoeffCondition_7 (m + 1) (SharpInequalityReduction.mvPolynomialWittVector p K x (ρ i)) 0) →
  (SharpInequalityReduction.mvPolynomialWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (SharpInequalityReduction.mvPolynomialWittVector p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
    HermiteCondition p m w (shift p m x Q) → ∀ I ∈ (natDegreeNeEval p m (fun l => Sum.elim (v l) fun k => if l =
      .inr k then c k else 0) (zMemRange p m w (shift p m x Q))).support, θ * p ^ m ≤ ∑ k,
          mapDomainEqDegree p I (.inr k)

def FromBlocksDetCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : idealMvPowerSeries S fun _ : Fin n => m + 1)
  (I : ProjectiveVarietiesCondition fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (mapDomainEqDegree p I') ≤ toLex (mapDomainEqDegree p I)) →
  (∀ i j, j < i → a i j = 0) → (natDegreeNeEval p m a P).coeff I = (∏ i, a i i ^ mapDomainEqDegree p I i) * P.coeff I

def PrimeCharPCondition_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : ProjectiveVarietiesCondition
      fun _ : μ => m + 1),
  SubmoduleDepWittVectorCondition p m K Q D k e ε N → asIdealEqP p 1 I ≤ θ →
    ∃ R ∈ submoduleDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
        ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω)
            (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      HermiteCondition p m w (shift p m x Q) → Finsupp.weight (fun v => depInProof_2 p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (natDegreeNeEval p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
          (zMemRange p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev LeadCarrier (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def SubgroupSubalgebraCondition {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l

def PrimeCharPCondition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) (σ ⊕
      Fin r))
  (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), SupportNatAbsCondition p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, SharpInequalityReduction.mvPolynomialWittVector p K x (ρ i) = 0) → (SharpInequalityReduction.mvPolynomialWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (HermiteConditionCondition p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (SharpInequalityReduction.mvPolynomialWittVector p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ submoduleDep p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
    ev K _ (Sum.elim x ν) Q' ≠ 0 ∧ ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), IntMetricSpaceMulActionDepClass p D W e ε N →
      ¬ (p : ℤ) ∣ e₀ → ∃ R ∈ submoduleDep p (fun _ : LeadCarrier (σ ⊕ Fin r) r' r => m + 1) K 1
        (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ), ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω']
            [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : Pt p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := Pt.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          SubgroupSubalgebraCondition (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def ENNRealENNRealCondition (p : ℕ) [Fact p.Prime] : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p →
  ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
    PrimeCharPCondition_6.eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
    PrimeCharPCondition_6.eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
    ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * PrimeCharPCondition_6.eNNReal_3 p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b) ≤
        4 * PrimeCharPCondition_6.eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * PrimeCharPCondition_6.eNNReal_3 p (m := 2 ^ l) x
          (fun b => Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b + y * p ^ 2 ^ l <
            l * p ^ 2 ^ l) ≤
        2 * PrimeCharPCondition_6.eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)

def SubmoduleCoeffCondition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : Prop :=
  ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m),
    (∀ N, PolynomialCondition (SharpInequalityReduction.elimInProof_12 p) N Q →
        PolynomialCondition (SharpInequalityReduction.elimInProof_12 p) N (SharpInequalityReduction.coordBlowupSubst p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (SharpInequalityReduction.coordBlowupSubst p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (SharpInequalityReduction.coordBlowupSubst p R m e i₀ Q) =
          eval₂ f (fun v => ((SharpInequalityReduction.wittVector_41 p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else SharpInequalityReduction.wittVector_41 p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q

def PrimeCharPCondition_69 : Prop := (∀ (p : ℕ) [Fact p.Prime], ENNRealENNRealCondition p) → PrimeENNRealCondition → ComputableAddSubgroupCondition
def PrimeCharPCondition_40 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  SubmoduleCoeffCondition p K ∧ SharpInequalityReduction.SubmoduleCoeffCondition_3 p K ∧ SharpInequalityReduction.SubmoduleCoeffCondition_2 p K ∧
      SharpInequalityReduction.SubmoduleCoeffCondition_4 p K) → ComputableAddSubgroupCondition →
  PrimeCharPCondition_29 → PrimeCharPCondition_24
def ArithmeticCondition_51 : Prop := PrimeCharPCondition_4 → PrimeCharPCondition_58
def ArithmeticCondition_28 : Prop := PrimeCharPCondition_58 → PrimeCharPCondition_9
def ValuationConditionFilterCondition : Prop := PrimeCharPCondition_4 → PrimeShiftCondition → PrimeCharPCondition_13
def ArithmeticCondition_59 : Prop := PrimeCharPCondition_4 → PrimeShiftCondition → PrimeCharPCondition_58 → PrimeCharPCondition_61
def ArithmeticCondition_61 : Prop := PrimeCharPCondition_4 → PrimeShiftCondition → PrimeCharPCondition_12
def ArithmeticCondition_52 : Prop := PrimeCharPCondition_13 → PrimeCharPCondition_61 → FromBlocksDetCondition → PrimeCharPCondition_12 →
    PrimeCharPCondition_7

end ExplicitBounds.NumberFieldAbc.GrowthSteps
