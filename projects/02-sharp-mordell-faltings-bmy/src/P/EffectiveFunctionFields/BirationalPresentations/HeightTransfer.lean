module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

def evalAeval {τ R : Type} [CommRing R] (w : τ → R) (x : R) (ν : Polynomial (MvPolynomial τ ℤ)) : R :=
  ν.eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom x

def PolynomialMvPolynomialCondition_19 (g : ℕ) {τ R : Type} [CommRing R] (w : τ → R) (x : R) : Prop :=
  ∃ ν : Polynomial (MvPolynomial τ ℤ), NatDegreeBoundedDegreeCondition g ν ∧ (∃ k, aeval w (ν.coeff k) ≠ 0) ∧ evalAeval w x ν = 0

def BoundedDegreeCondition_7 (g : ℕ) {ι : Type} (S : Set (MvPolynomial ι ℤ)) : Prop := ∀ q ∈ S, Bounded g q

def AevalCondition_7 {ι R : Type} [CommRing R] (S : Set (MvPolynomial ι ℤ)) (x : ι → R) : Prop := ∀ q ∈ S, aeval x q = 0

def AevalConditionAevalCondition {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (x : ι → WittVector p K) : Prop := AevalCondition_7 S x ∧ (aeval x D).coeff 0 ≠ 0

structure NormedAddCommGroupInnerProduct (ι : Type) where
  T : Finset ι
  ν : {l // l ∉ T} → Polynomial (MvPolynomial T ℤ)
  E : MvPolynomial ι ℤ

namespace NormedAddCommGroupInnerProduct
variable {ι : Type} (𝒟 : NormedAddCommGroupInnerProduct ι)

def rel (l : {l // l ∉ 𝒟.T}) : MvPolynomial ι ℤ := evalAeval (fun i : 𝒟.T => X i.1) (X l.1) (𝒟.ν l)

variable [Fintype ι] [DecidableEq ι]

def arithmeticEqMvPolynomial : MvPolynomial ι ℤ := ∏ l, evalAeval (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l))

def lead : MvPolynomial ι ℤ := ∏ l, rename Subtype.val (𝒟.ν l).leadingCoeff

structure SizedImpl (g : ℕ) : Prop where
  card_le : card ι ≤ g
  bounded : ∀ l, NatDegreeBoundedDegreeCondition g (𝒟.ν l)
  pos : ∀ l, 0 < (𝒟.ν l).natDegree
  boundedDegree_26 : Bounded g 𝒟.E
  hDvd_2 : 𝒟.arithmeticEqMvPolynomial ∣ 𝒟.E
  hLeadDivisibility : 𝒟.lead ∣ 𝒟.E

omit [Fintype ι] [DecidableEq ι] in
structure submoduleInProof_80 {F : Type} [CommRing F] (t : ι → F) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) : Prop where
  zero : AevalCondition_7 (Set.range 𝒟.rel) t
  ne_zero : aeval t 𝒟.E ≠ 0
  dvd : D ∣ 𝒟.E
  inside : ∀ (R : Type) [CommRing R] [IsDomain R] (x : ι → R), AevalCondition_7 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 →
    AevalCondition_7 S x
end NormedAddCommGroupInnerProduct

def PolynomialMvPolynomialCondition_16 : Prop := ∀ (τ : Type) (g e j : ℕ) (ν : Polynomial (MvPolynomial τ ℤ)), NatDegreeBoundedDegreeCondition g ν →
  0 < ν.natDegree → j ≤ e → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ e * Polynomial.X ^ j = q * ν + r ∧ r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      (∀ k, Bounded (e * (g + 1)) (q.coeff k) ∧ Bounded (e * (g + 1)) (r.coeff k)) ∧ (j < ν.natDegree → q = 0)

def CharZeroExceptionalCondition_2 : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (t : ι → F),
  Exceptional g (fun l : T => t l) → ∃ i ∈ T, PolynomialMvPolynomialCondition_19 g (fun l : T.erase i => t l) (t i)

def PrimeIsAlgClosedCondition_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (ν : Polynomial (WittVector p K)) (a : K), ν.leadingCoeff.coeff 0 ≠ 0 → ν.eval₂ WittVector.constantCoeff a = 0 →
    (Polynomial.derivative ν).eval₂ WittVector.constantCoeff a ≠ 0 → ∃ y, ν.eval y = 0 ∧ y.coeff 0 = a

variable (G : ℕ → ℕ)

def PolynomialMvPolynomialCondition_36 : Prop := ∀ (τ : Type) (g : ℕ) (ν h : Polynomial (MvPolynomial τ ℤ)), NatDegreeBoundedDegreeCondition g ν →
  NatDegreeBoundedDegreeCondition g h → 0 < ν.natDegree → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ g * h = q * ν + r ∧ r.natDegree < ν.natDegree ∧ NatDegreeBoundedDegreeCondition (G g) r

def InfiniteMvPolynomialCondition_2 : Prop := ∀ (τ β : Type) [Fintype β] (g : ℕ) (ν : β → Polynomial (MvPolynomial τ ℤ))
  (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ)), card β ≤ g → (∀ b, NatDegreeBoundedDegreeCondition g (ν b) ∧ 0 < (ν b).natDegree) →
  NatDegreeBoundedDegreeCondition g h → h.Monic → ∃ (χ : Polynomial (MvPolynomial τ ℤ)) (e : ℕ), NatDegreeBoundedDegreeCondition (G g) χ ∧
    χ.leadingCoeff = (∏ b, (ν b).leadingCoeff) ^ e ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (w : τ → R) (x : β → R)
      (z : R), (∀ b, evalAeval w (x b) (ν b) = 0) → evalAeval (Sum.elim x w) z h = 0 → evalAeval w z χ = 0

def ConeAnalyticOnNhdCondition : Prop := ∀ (τ F : Type) [Field F] [CharZero F] (g : ℕ) (w : τ → F) (x : F), PolynomialMvPolynomialCondition_19 g w x →
  ∃ ν : Polynomial (MvPolynomial τ ℤ), NatDegreeBoundedDegreeCondition (G g) ν ∧ 0 < ν.natDegree ∧ aeval w ν.leadingCoeff ≠ 0 ∧
    evalAeval w x ν = 0 ∧ evalAeval w x (Polynomial.derivative ν) ≠ 0

def HeightTransferImpl : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (i : ι)
  (t : ι → F) (x : F), i ∈ T → PolynomialMvPolynomialCondition_19 g (fun l : T.erase i => t l) (t i) → PolynomialMvPolynomialCondition_19 g (fun l : T => t l) x →
    PolynomialMvPolynomialCondition_19 (G g) (fun l : T.erase i => t l) x

def CardMvPolynomialCondition_27 : Prop := ∀ (ι : Type) [Fintype ι] (g : ℕ), card ι ≤ g →
  ∃ s : Finset (MvPolynomial ι ℤ), s.card ≤ G g ∧ ∀ q, Bounded g q → q ∈ s

def PrimeCharPCondition_92 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F) (T : Finset ι), card ι ≤ g → BoundedDegreeCondition_7 g S →
  Bounded g D → AevalCondition_7 S t → aeval t D ≠ 0 → (∀ l ∉ T, PolynomialMvPolynomialCondition_19 g (fun i : T => t i) (t l)) →
    (∃ 𝒟 : NormedAddCommGroupInnerProduct ι, 𝒟.SizedImpl (G g) ∧ 𝒟.submoduleInProof_80 t S D) ∨ Exceptional (G g) fun i : T => t i

def ArithmeticConditionCondition_2 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F), card ι ≤ g → BoundedDegreeCondition_7 g S → Bounded g D →
  AevalCondition_7 S t → aeval t D ≠ 0 → ∃ 𝒟 : NormedAddCommGroupInnerProduct ι, 𝒟.SizedImpl (G g) ∧ 𝒟.submoduleInProof_80 t S D

def CharZeroMvPolynomialCondition_77 {μ ι : Type} [Fintype μ] [Fintype ι] (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F),
    card μ + card ι ≤ g → BoundedDegreeCondition_7 g S → Bounded g D → AevalCondition_7 S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), BoundedDegreeCondition_7 (G g) S' ∧ Bounded (G g) D' ∧
      AevalCondition_7 S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
        [CharP K p] (y : μ → WittVector p K), AevalConditionAevalCondition S' D' y → ∃ x, AevalConditionAevalCondition S D x ∧ x ∘ e = y

def LiftCondition_109 : Prop := ∀ (μ : Type) [Fintype μ], CharZeroMvPolynomialCondition_77 G (some : μ → Option μ)

def PolynomialMvPolynomialNumRelData : Prop := ∀ (μ ι : Type) [Fintype μ] [Fintype ι] (e : μ → ι), CharZeroMvPolynomialCondition_77 G e

def LiftHeightTransferCondition_8 : Prop := PolynomialMvPolynomialCondition_16 → ∀ G G', Lift G G' → PolynomialMvPolynomialCondition_36 G'
def ArithmeticCondition_25 : Prop := PolynomialMvPolynomialCondition_16 → ∀ G G', Lift G G' → InfiniteMvPolynomialCondition_2 G'
def ArithmeticHyperbolicCondition_10 : Prop := ∀ G G', Lift G G' → ConeAnalyticOnNhdCondition G'
def HeightTransferCondition : Prop := ∀ G G', Lift G G' → InfiniteMvPolynomialCondition_2 G → ConeAnalyticOnNhdCondition G → HeightTransferImpl G'
def LiftHeightTransferCondition_6 : Prop := ∀ G G', Lift G G' → CardMvPolynomialCondition_27 G'
def WittVectorCondition_7 : Prop := ∀ G G', Lift G G' → InfiniteMvPolynomialCondition_2 G → ConeAnalyticOnNhdCondition G → CardMvPolynomialCondition_27 G → PrimeCharPCondition_92 G'
def ConeConditionCondition_2 : Prop := CharZeroExceptionalCondition_2 → ∀ G G', ClosedConditionDimCondition 1 G G' → HeightTransferImpl G → PrimeCharPCondition_92 G → ArithmeticConditionCondition_2 G'
def LiftCondition_50 : Prop := PrimeIsAlgClosedCondition_8 → ∀ G G', Lift G G' → PolynomialMvPolynomialCondition_36 G → InfiniteMvPolynomialCondition_2 G → ConeAnalyticOnNhdCondition G →
  CardMvPolynomialCondition_27 G → LiftCondition_109 G'
def LiftConditionCondition_2 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → LiftCondition_109 G → PolynomialMvPolynomialNumRelData G'

end Arithmetic.CurveReduction.EffectiveFormImpl
