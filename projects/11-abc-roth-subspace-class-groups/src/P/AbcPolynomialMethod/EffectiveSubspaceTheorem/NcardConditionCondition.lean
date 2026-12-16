import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition3
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition2

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic
open scoped ENNReal

def explicitBoundsRothTheorem_2 (p : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) : ℕ := ∑ j : Fin (m + 1), p ^ (j : ℕ) * α j

def eNNRealOfReal_2 (p m : ℕ) (θ c : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin (m + 1) → ℕ, ENNReal.ofReal (Real.exp (-(c * explicitBoundsRothTheorem_2 p α / (θ * p ^ m))))

def ENNRealOfRealCondition_3 : Prop := ∀ (p m : ℕ) (θ c : ℝ), 2 ≤ p → 0 < θ → 0 < c → eNNRealOfReal_2 p m θ 1 ≠ 0 ∧
    eNNRealOfReal_2 p m θ 1 ≠ ⊤ ∧
  eNNRealOfReal_2 p m θ c ≤ ENNReal.ofReal (Real.exp (2 * c / θ) / c ^ (m + 1)) * eNNRealOfReal_2 p m θ 1

def NcardCondition_11 : Prop := ∀ (p N q b X m : ℕ) (θ : ℝ), 2 ≤ p → 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
    16 ≤ X →
  m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ → ∃ S : ℕ, (S : ℝ) ≤
      N * (m + 1) * (1 + 2 / X) * θ * p ^ m ∧
    q * ∑ i : Fin N, Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, explicitBoundsRothTheorem_2 p (a k) = S ∧
        (explicitBoundsRothTheorem_2 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} <
      Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, explicitBoundsRothTheorem_2 p (a k) = S}

def PrimeCharPCondition_106 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q b X m : ℕ) (θ : ℝ)
    (subringMvPolynomial_2 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)), 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
             16 ≤ X →
    m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ →
    ∃ (P₀ : idealMvPowerSeries K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧
        P₀ ∈ submoduleDep_2 p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (m + 1) * (1 + 2 / X) * θ ∧ ∀ f i,
          ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N (subringMvPolynomial_2 f)) P₀ ∈
        submoduleDep_3 p (fun _ : Fin N => m + 1) K (valuationLtOne_2 {i}) ((m + 1) * (1 - 1 / X) * θ)

def MatrixLinearIndependentCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
      (N m r c : ℕ)
    (u : Fin N → ι) (W : Pt p (Fin N) (idealMvPowerSeries K fun _ : ι => m + 1)) (Q : idealMvPowerSeries K fun _ : Fin N => m + 1)
    (γ : ℝ), m ≤ r →
    (∀ k, ∀ l < m + 1, (W k).coeff l ∈ submoduleDep p (fun _ : ι => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) →
    Q ∈ submoduleDep p (fun _ : Fin N => m + 1) K 1 γ →
        (∀ k, Q ∈ submoduleDep_3 p (fun _ : Fin N => m + 1) K (valuationLtOne_2 {k}) c) →
    ∃ Q' ∈ submoduleDep p (fun _ : ι => m + 1) K 1 ((r + 1) * γ),
      ev K (fun _ : Fin N => m + 1) (fun k => aevalIdentity p (fun _ : ι => m + 1) K (u k) ^ r * W k) Q =
        (∏ k, grpOver p (fun _ : ι => m + 1) K (X (u k)) ^ ((r - m) * c)) * Q'

def _root_.ExplicitBounds.SubspaceTheorem.PrimeCharPCondition_101 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r →
      ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p
        (u.coeff 0) ^ (r - m) * wittVector_57 p r m u).coeff j

def NcardConditionCondition_9 : Prop := PrimeCharPCondition_101 → MatrixLinearIndependentCondition_3
def NcardConditionCondition_13 : Prop := ENNRealOfRealCondition_3 → NcardCondition_11
def NcardConditionCondition_14 : Prop := NcardCondition_11 → PrimeCharPCondition_106

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
