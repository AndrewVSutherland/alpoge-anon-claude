module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.LocalResolutionData
public import Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def matrixInProof_236 {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

def PrimeCharPCondition_50 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WittVectorDegrees.elimInProof_2 B' m (l * T) ((l + c) * T) T P

def PrimeInfiniteCondition (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ submoduleInProof_78 p K m θ r l T s

def PrimeCharPCondition_31 (m N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p → ∀ (K : Type) [Field K] [CharP K p] (Q : idealMvPowerSeries K (depInProof 2 (m + 1))) (γ : ℝ),
    Q ≠ 0 → Q ∈ submoduleDep_2 p _ K 1 γ → γ ≤ N₁ → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ idealDep p (2 * ((2 : ℕ) * m) + 1 + (2 : ℕ)) Q

def arithmeticMonicCondition_2 (q : ℕ) : ℕ := q + 4

def arithmeticMonicCondition_4 (q : ℕ) : ℕ := 3 * q + 16

def arithmeticMonicCondition_3 (q : ℕ) : ℕ := arithmeticMonicCondition_2 q + 1 + 2 * arithmeticMonicCondition_4 q

def arithmeticMonicCondition (q : ℕ) : ℕ := arithmeticMonicCondition_3 q + 3

def sizeDepthFactorial (q l : ℕ) : ℕ := 4 ^ ((l + arithmeticMonicCondition_2 q + 1) / 2) - 1

def factorialInProof_7 (q l : ℕ) : ℕ :=
  (2 * (8 * (sizeDepthFactorial q l + 1) ^ 2 * (l + (arithmeticMonicCondition_3 q + 2))) + 1) ^ (4 * sizeDepthFactorial q l + 2)

end Arithmetic.BinaryForms.MonicCondition
