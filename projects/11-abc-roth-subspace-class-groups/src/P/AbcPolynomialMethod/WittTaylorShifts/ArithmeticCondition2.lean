import P.AbcPolynomialMethod.WittTaylorShifts.Shift

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Fintype (card)

def elimInr_2 {ι : Type} (m : ℕ) (i : ι) : elimInr fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def elimInr_6 {ι : Type} (m : ℕ) (v : ι × Fin m) : elimInr fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def supportRename (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n m) : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1)
        ι :=
  ∑ b ∈ q.support, rename (fun i => elimInr_2 m (e.symm i)) (q.coeff b) *
    (∏ i, X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (SharpInequalityReduction.natCastNonneg p i)
        b)) *
    ∏ v ∈ b.support, X (elimInr_6 m (e.symm v.1, v.2)) ^ b v

def submoduleMvPolynomial_2 (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def mvPolynomialWittVector_7 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def mvPolynomialInProof_85 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def mvPolynomialInProof_86 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n m) (q :
        SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n m) :
    SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (SharpInequalityReduction.natCastNonneg p
      i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b)) * ∏ v ∈ b.support, η v ^ b v

def ArithmeticCondition_80 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def PrimeCharPCondition_63 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), SubmoduleCoeffCondition p K → ComputableAddSubgroupCondition →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, PolynomialCondition (SharpInequalityReduction.elimInProof_12 p) (SharpInequalityReduction.elimInProof_12 p v) (η v) ∧ ∀ b, ((η v).coeff
      b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * SharpInequalityReduction.elimInProof_12 p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈
      submoduleMvPolynomial_2 p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b ≤ (l + 10 * n + 10) * p ^ m)
        ∧
    PolynomialCondition (SharpInequalityReduction.elimInProof_12 p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, PolynomialCondition (SharpInequalityReduction.natCastNonneg p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs)
        * p ^ m)
      (SharpInequalityReduction.coordBlowupSubst p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (mvPolynomialInProof_86 p K D (W * p ^ m) (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_7 e ρ)) η
          q).coeff b = 0

def PrimeMvPolynomialCondition_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ submoduleMvPolynomial_2 p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b ≤ D * p ^ m) →
    ∀ a ∈ (supportRename p K e m D q).support, ∀ l, mapDomainEqDegree p a l ≤ (D + 1) * p ^ m

def PrimeMvPolynomialCondition_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b ≤ D * p ^ m) → q ≠ 0 →
      supportRename p K e m D q ≠ 0

def PrimeCharPCondition_66 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (SharpInequalityReduction.mvPolynomialWittVector p K x (Matrix.of fun i j => pderiv j (mvPolynomialWittVector_7 e ρ i)).det).coeff
      0 ^ (2 * SharpInequalityReduction.elimInProof_12 p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval
          fun l => (x l).coeff 0).toRingHom
        (fun v' => (SharpInequalityReduction.mvPolynomialWittVector p K x (mvPolynomialWittVector_7 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b ≤ D * p ^ (2 ^ l)) → PolynomialCondition
      (SharpInequalityReduction.elimInProof_12 p) w q →
  (∀ b, (∃ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (mvPolynomialInProof_86 p K D w (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_7 e ρ)) η q).coeff b = 0) →
  AevalIdentityMatrixDependent p (2 ^ l) K ρ (card ν * (l - y - 4)) (supportRename p K e (2 ^ l) D q)

def PrimeCharPCondition_70 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  SharpInequalityReduction.SubmoduleCoeffCondition_3 p K ∧ SharpInequalityReduction.SubmoduleCoeffCondition_2 p K ∧ SharpInequalityReduction.SubmoduleCoeffCondition_4 p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : SharpInequalityReduction.mvPolynomialInProof_51 (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ submoduleMvPolynomial_2 p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b ≤ D * p ^ m) → PolynomialCondition
      (SharpInequalityReduction.elimInProof_12 p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, PolynomialCondition (SharpInequalityReduction.natCastNonneg p i₀) ((l + 10 * card ι + 10 + ∑ i, (e'
      i).natAbs) * p ^ m)
      (SharpInequalityReduction.coordBlowupSubst p _ m e' i₀ q)) →
  ∀ e' ε N, IntMetricSpaceMulActionDepClass p D W e' ε N →
    SubmoduleDepWittVectorCondition p m K (supportRename p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def ArithmeticCondition_102 : Prop := PrimeCharPCondition_63 → PrimeMvPolynomialCondition_15 → PrimeMvPolynomialCondition_12 →
  PrimeCharPCondition_66 → PrimeCharPCondition_70 → PrimeCharPCondition_40

end ExplicitBounds.NumberFieldAbc.GrowthSteps
