import P.NumberFieldHouses.EffectiveCurveHeights.WeightInr
import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def inlInr_3 (n k : ℕ) (τ : ι → ℝ) : ArithmeticCarrier ι φ s → ℝ
  | Sum.inl l => zilberPinkHeightsIdentity n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def tendstoAtTop (n : ℕ) (hn : 0 < n) : elimInr (fun _ : ArithmeticCarrier ι φ s => n) := ⟨(aevalIff_5, 0), hn⟩

def inlInr_14 (n k : ℕ) (τ : ι → ℝ) : ArithmeticCarrier ι φ s → ℕ
  | Sum.inl l => zilberPinkHeightsIdentity n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def depInProof_3 (n k : ℕ) (τ : ι → ℝ) (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : elimInr (fun _ : ArithmeticCarrier ι φ s => n) => inlInr_14 n k τ v.1.1 * p ^ v.1.2) a

def supportMonomial (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) (F.coeff a)

def supportMonomial_2 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) :=
  supportMonomial p K n k hn τ (p ^ (n - 1) * E) F

def wittVector_26 (n : ℕ) : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(aevalIff_5, j), h.2⟩ else 0

def wittVector_5 (n kkImpl : ℕ) : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((kkImpl + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * wittVector_26
      (ι := ι) (φ := φ) (s := s) p K n ^ i

def aevalIdentityInl_3 (n k : ℕ) (τ : ι → ℝ) : idealMvPowerSeries K (fun _ : ι => n) →ₐ[K] idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n
      (zilberPinkHeightsIdentity n k τ l))

def arithmeticInProof_15 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(mvPolynomialSupport n k : ℝ) * γ j⌉₊ + n * k

def subfieldInProof_33 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
    ι => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def subfieldInProof_16 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    Pt p (ArithmeticCarrier_3 κ φ s) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι φ s => n) :=
  fun i => aeval (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p)) (mvPolynomialInProof_53 n k τ ρ u i)
def subfieldInProof_30 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι φ s => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (inrAevalIff s j f))) ^ g j f
end

end Arithmetic.E.ConstantHAbcStatementCondition

end

end

section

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

def PrimeSubmoduleCondition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)),
  (F ∈ submoduleInProof_141 p K n k τ N → G ∈ submoduleInProof_141 p K n k τ N' → supportMonomial p K n k hn τ (N + N') (F * G) =
      supportMonomial p K n k hn τ N F * supportMonomial p K n k hn τ N' G) ∧
  supportMonomial (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (tendstoAtTop n hn) ^ N' ∧
  supportMonomial p K n k hn τ N (F + G) = supportMonomial p K n k hn τ N F + supportMonomial p K n k hn τ N G ∧
  (∀ c : K, supportMonomial p K n k hn τ N (c • F) = c • supportMonomial p K n k hn τ N F) ∧
  (F ∈ submoduleInProof_141 p K n k τ N → supportMonomial p K n k hn τ N F ∈ submoduleInProof_111 p K n k τ N) ∧
  (∀ d : ℝ, F ∈ submoduleDep p _ K 1 d → supportMonomial p K n k hn τ N F ∈ submoduleDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ submoduleDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d →
      supportMonomial p K n k hn τ N F ∈ submoduleDep p _ K algebraicIndependent_2 d) ∧
  (∀ E : ℕ, F ∈ submoduleDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submoduleInProof_141 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ submoduleInProof_111 p K n k τ N → supportMonomial p K n k hn τ N (pNeTotalDegree K n hn G) = G)

def PrimeRestrictSupportCondition : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : idealMvPowerSeries K (fun _ : ι => n)),
  aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (tendstoAtTop n hn) = 0} ∧
  aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ P ∈ submoduleDep p _ K algebraicIndependent_2 0 ∧
  (∀ d e : ℝ, P ∈ submoduleDep p _ K 1 d → P ∈ submoduleDep p _ K (fun l => (zilberPinkHeightsIdentity n k τ l : ℝ)) e →
    aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ P ∈ submoduleDep p _ K (inlInr_3 n k τ) (e + (n - 1) * d) ∧
    aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ P ∈ submoduleDep p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, aevalIdentityInl_3 (s := s) (φ := φ) p K n k τ
      (grpOver p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    grpOver p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → ArithmeticCarrier ι φ s) U))

def PrimeWittVectorCondition_5 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime]
  (K : Type) [Field K] (kkImpl : ℕ), ∀ j < n,
  (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkImpl).coeff j ∈ submoduleInProof_141 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = aevalIff_5 ∧ 0 < v.1.2}

def PrimeWittVectorCondition_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support,
    ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def NumberFieldGermCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ)
      [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k,
    aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_33 p n u g j f * A) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 n k τ) (arithmeticInProof_29 n k) ∧
    supportMonomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_29 n k)
        (aevalIdentityInl_3 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_33 p n u g j f * A)) ∈
      (Submodule.span _ {subfieldInProof_30 (s := s) p n g j f} ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k)
          (subfieldInProof_16 (s := s) p n k τ ρ u)) *
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (2 * (arithmeticInProof_29 n k : ℝ))

def MvPolynomialPrimeCondition_4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
  (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι φ s => n),
    α ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧ β ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧ γ ∈ submoduleDep p _ _ 1 (2 * (a + G)) ∧
    1 = inrInl_9 p _ n hn ^ a * α + grpOver p _ _ (X (inrInProof j f 0)) ^ G * β +
      ((subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def MvPolynomialPrimeCondition_5 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (i : ArithmeticCarrier_3 κ φ s),
  ((subfieldInProof_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_53 n k τ ρ u i)) ∧
    ((subfieldInProof_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k)
        (subfieldInProof_16 (s := s) p n k τ ρ u)

def LangCondition_2 : Prop := PrimeSubmoduleCondition → PrimeRestrictSupportCondition → MvPolynomialPrimeCondition_5 → NumberFieldGermCondition

end Arithmetic.E.ConstantHAbcStatementCondition

end

end

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem wittVectorEqZero_2 (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact wittVectorEqZero_2 x (by omega)

theorem wittVectorIdentity_69 [CharP R p] (x : WittVector p R) :
    ∀ m : ℕ, ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
      obtain ⟨y, hy⟩ := wittVectorIdentity_69 x m
      refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
      have h := WittVector.iterate_verschiebung_mul y x m 1
      simp only [Function.iterate_one] at h
      rw [pow_succ, hy, h]

theorem wittVectorEqZero_3 [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := wittVectorIdentity_69 x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, wittVectorEqZero_2 y i.2]
  simp

end surjectiveEqCoeff

section binomial
variable {A : Type*} [CommRing A]

theorem rangeEqOne {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) *
        m ^ i = 1 := by
  obtain _ | n := n
  · have h10Impl : (1 : A) = 0 := by simpa using hm
    haveI := subsingleton_of_zero_eq_one h10Impl.symm
    exact Subsingleton.elim _ _
  let a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have ha0 : ∀ k, a k 0 = 1 := fun k => by simp [a]
  have hAddIdentity_117 : ∀ k i, a (k + 1) (i + 1) + a (k + 1) i = a k (i + 1) := by
    intro k i
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = (k + i) + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hz : ∀ i, a 0 (i + 1) = 0 := by
    intro i
    simp only [a]
    rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    intro k
    rw [Finset.sum_range_succ', ha0, pow_zero, mul_one]
  have hstepImpl : ∀ k, (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    intro k
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : m * (a (k + 1) n * m ^ n) = 0 := by rw [mul_left_comm, ← pow_succ', hm, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hAddIdentity_117 k i]
    ring
  change (1 + m) ^ k * ∑ i ∈ Finset.range (n + 1), a k i * m ^ i = 1
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, hstepImpl, ih]

end binomial

end Arithmetic.E.ConstantHAbcStatementCondition

end

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section general

theorem coeffTruncatedWittVectorGt {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : Pt p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : idealMvPowerSeries K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : elimInr (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v =>
      (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem depIdentity_18 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} (z : Pt p ι' K)
    (R : Pt p ι (idealMvPowerSeries K naturalInProof_37)) (P : idealMvPowerSeries K dep) :
    ev K naturalInProof_37 z (ev K dep R P) = ev K dep (Pt.map (ev K naturalInProof_37 z).toRingHom R) P := by
  change (ev K naturalInProof_37 z).comp (aeval fun v : elimInr dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, Pt.map, WittVector.map_coeff]
  rfl

end general

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

theorem wittVectorGtToRingHom_2 [CharP K p] {n : ℕ} (x : Pt p (ArithmeticCarrier ι φ s) K) (hx : (x aevalIff_5).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x aevalIff_5) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j =>
      if j + 1 < n then (x aevalIff_5).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom
      (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [wittVector_26, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [wittVector_26, hy, WittVector.coeff_mk,
            dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [wittVector_26, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, wittVectorEqZero_3]

theorem wittVectorGtToRingHom [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : Pt p (ArithmeticCarrier ι φ s) K)
    (hx : (x aevalIff_5).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom
        (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 (ι := ι) (φ := φ) (s := s) p K n
            (zilberPinkHeightsIdentity n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
          WittVector.truncate n (x aevalIff_5) ^ zilberPinkHeightsIdentity n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := wittVectorGtToRingHom_2 (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((zilberPinkHeightsIdentity n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n
          (WittVector.map (ev K (fun _ : ArithmeticCarrier ι φ s => n) x).toRingHom
        (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk,
          dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [wittVector_5, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact rangeEqOne hmn _

end scale

end Arithmetic.E.ConstantHAbcStatementCondition

end

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem nullBound {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end Arithmetic.E.ConstantHAbcStatementCondition

end

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem aevalEqGrpOver {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (aevalIdentity p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      grpOver p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (idealMvPowerSeries K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (idealMvPowerSeries K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (idealMvPowerSeries K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (aevalIdentity p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((grpOver p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C)
            (((iterateFrobenius (idealMvPowerSeries K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (aevalIdentity p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem finsuppEqOne_2 {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (v : elimInr (fun _ : σ => m + 1))
    (hvImpl : v.1.2 = 0) : asIdealEqP p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natDegreeBound, hvImpl, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem haveICharP_2 : MvPolynomialPrimeCondition_5 := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  have hEqInProof_34 := aevalEqGrpOver p (ResidueGeometry.PrimeFieldClosure p) n (mvPolynomialInProof_53 (s := s) n k τ ρ u i)
  refine ⟨hEqInProof_34, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkH : 1 ≤ traceEqMul k := by
    have h8Impl := Nat.one_le_pow 8 k hk
    unfold traceEqMul
    omega
  let v : elimInr (fun _ : ArithmeticCarrier_3 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier_3 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegImpl := finsuppEqOne_2 (σ := ArithmeticCarrier_3 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupport_3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegImpl.ge
  · refine (depIffSupport (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegImpl]
    exact_mod_cast hkH
  · simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff, Nat.add_sub_cancel]
    rfl

end Arithmetic.E.ConstantHAbcStatementCondition

end
