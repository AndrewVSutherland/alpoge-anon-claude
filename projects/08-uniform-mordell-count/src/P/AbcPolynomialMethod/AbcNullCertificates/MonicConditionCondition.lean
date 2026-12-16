import P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.Count
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.AlgebraMapLeMul

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCondition
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

def ArithmeticMonicConditionCondition_4 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WittVectorDegrees.eNNRealLeMetric (m := m) x (WittVectorDegrees.wittVector_10 p) (fun a => WittVectorDegrees.ProjectiveVarietiesCondition.wt (WittVectorDegrees.wittVector_8 p i) a < l * T)
      + ∑ i : Fin n, WittVectorDegrees.eNNRealLeMetric (m := m) x (WittVectorDegrees.wittVector_10 p) (fun a => (l + c) * T < WittVectorDegrees.ProjectiveVarietiesCondition.wt (WittVectorDegrees.wittVector_8 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WittVectorDegrees.eNNRealLeMetric (m := m) x (WittVectorDegrees.wittVector_18 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < WittVectorDegrees.ProjectiveVarietiesCondition.wt (WittVectorDegrees.wyImpl p i0) a))
    < WittVectorDegrees.eNNRealLeMetric (n := n) (m := m) x (WittVectorDegrees.wittVector_10 p) (fun _ => True)

def ArithmeticMonicConditionCondition_6 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, ArithmeticMonicConditionCondition_4 n q (b + 1 + 2 * c') (mBImpl b l) l
def LiftCountCondition : Prop := ∀ n q b c' : ℕ, ArithmeticMonicConditionCondition_6 n q b c'

def PrimeCharPCondition_189 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WittVectorDegrees.elimInProof_2 B' m (l * T) ((l + c) * T) T P

def ArithmeticMonicConditionCondition_3 : Prop := ∀ n q c m l : ℕ, ArithmeticMonicConditionCondition_4 n (q + 1) c m l → PrimeCharPCondition_189 n q c m l

def PrimeInfiniteCondition_3 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ submoduleInProof_14 p K m r l T s

def ArithmeticMonicConditionCondition_2 : Prop := ∀ c m l : ℕ, PrimeCharPCondition_189 2 3 c m l → PrimeInfiniteCondition_3 (c + 2) m l

def PrimeCharPCondition_46 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : idealMvPowerSeries K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDep_2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q

def FactorialConditionMonicCondition_2 : Prop := ∀ S N₁ : ℕ, PrimeCharPCondition_46 S N₁ (inlInProof_14 S N₁)

def MonicConditionCondition_2 : Prop := ∀ s m l κ : ℕ, PrimeInfiniteCondition_3 s m l → PrimeCharPCondition_46 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
  modularFormCard.IsDomainIsUnitCondition (s + 1) l m κ

end Arithmetic.E.MonicCondition
