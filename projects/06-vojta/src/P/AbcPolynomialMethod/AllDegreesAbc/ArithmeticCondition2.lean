import P.AbcPolynomialMethod.AllDegreesAbc.CardMvPolynomialCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition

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

def supportMonomial (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) (F.coeff a)

def supportMonomial_2 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) :=
  supportMonomial p K n k hn τ (p ^ (n - 1) * E) F

def wittVector_26 (n : ℕ) : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(aevalIff_5, j), h.2⟩ else 0

def wittVector_5 (n kkImpl : ℕ) : WittVector p (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((kkImpl + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * wittVector_26 (ι := ι) (φ := φ) (s := s) p K n ^ i

def aevalIdentityInl_3 (n k : ℕ) (τ : ι → ℝ) : idealMvPowerSeries K (fun _ : ι => n) →ₐ[K] idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n (zilberPinkHeightsIdentity n k τ l))

def arithmeticInProof_15 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(mvPolynomialSupport n k : ℝ) * γ j⌉₊ + n * k

def subfieldInProof_49 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :=
  fun i => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)
def subfieldInProof_33 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def subfieldInProof_16 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    Pt p (ArithmeticCarrier_3 κ φ s) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι φ s => n) :=
  fun i => aeval (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p)) (mvPolynomialInProof_53 n k τ ρ u i)
def subfieldInProof_30 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι φ s => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (inrAevalIff s j f))) ^ g j f
end

def CardMvPolynomialCondition_10 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
  ∀ (AevalIdentitySubmoduleSystem : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ →
  ∀ (p : ℕ) [Fact p.Prime], ∀ i < s,
  ∀ P ∈ ConstantTuple.submoduleSubfield_8 p n k (subfieldInProof_49 p n ρ) τ γ (subfieldInProof_33 p n u g) i,
    aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 (s := s) n k τ) (arithmeticInProof_15 n k γ i) ∧
    supportMonomial_2 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (arithmeticInProof_15 n k γ i) (aevalIdentityInl_3 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) ∈
      null p (ResidueGeometry.PrimeFieldClosure p) n (traceEqMul k) (subfieldInProof_16 (s := s) p n k τ ρ u) (inlSubgroup (s := s) n k τ u) (inrAevalIff_2 k γ) (subfieldInProof_30 (s := s) p n g) (i + 1)

def MvPolynomialPrimeCondition_12 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
  (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) (q p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
  ∀ (E : ℕ) (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
    aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (inlInr_3 (s := s) n k τ) E →
  ∀ z' : ArithmeticCarrier ι φ s → ℤ, ZMODCondition q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z') (supportMonomial_2 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k hn τ E (aevalIdentityInl_3 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ P)) = 0 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P = 0

def ArithmeticCondition_329 : Prop := CardMvPolynomialCondition_10 → MvPolynomialPrimeCondition_12 → CardMvPolynomialCondition_4

end Arithmetic.E.ConstantHAbcStatementCondition
