import Mathlib
import P.TranscendenceValuations.ProjectiveEndomorphisms.GeneralPosition
import P.TranscendenceValuations.ProjectiveEndomorphisms.DPosPull
set_option autoImplicit false
noncomputable section
namespace ProjectiveDynamics.L
open MvPolynomial
open FunctionFieldHeights

section
variable {k : Type} [Field k] {N : ℕ}
def submoduleMatrix_2 (f : FunctionFieldHeights.EncPrimrecCondition k N) (q : addSubmonoidInProof k N) : Prop := ∃ c : k, f.pull q = C c * q ^ f.d
def IsAlgebraicInlIdentityCondition (f : FunctionFieldHeights.EncPrimrecCondition k N) (q : addSubmonoidInProof k N) : Prop := Prime q ∧ SubfieldWittVectorCondition q ∧ ∃ l, 0 < l ∧ submoduleMatrix_2 (f.pow l) q
def KeepKeepData (f : FunctionFieldHeights.EncPrimrecCondition k N) : Prop := ∃ q q', IsAlgebraicInlIdentityCondition f q ∧ IsAlgebraicInlIdentityCondition f q' ∧ ¬ Associated q q'
def natDegreeNeEval (n : Fin (N + 1) → k) : addSubmonoidInProof k N := ∑ i, C (n i) * X i
def mNePolynomial (v : Fin (N + 1) → k) (q : addSubmonoidInProof k N) : addSubmonoidInProof k N := ∑ i, C (v i) * pderiv i q
def EvalAddSubmonoidCondition (A B D : addSubmonoidInProof k 2) : Prop := ∀ y, eval y A = 0 → eval y B = 0 → eval y D = 0 → y = 0
end
abbrev P (N : ℕ) := addSubmonoidInProof AlgebraicClosureCarrier N
abbrev subringInProof_17 (N : ℕ) := FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N

def SubringPrimeCondition_5 : Prop := ∀ N (f : subringInProof_17 N) (p : P N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def ElimIsHomogeneousCondition : Prop := (∀ A B : P 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → AlgebraicClosureCarrier, n ≠ 0 → Prime (natDegreeNeEval n) ∧ ∀ A : P 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (natDegreeNeEval n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : AlgebraicClosureCarrier, eval (a • p + b • s) A = 0) → natDegreeNeEval n ∣ A
def TotalDegreeIdealCondition : Prop := ∀ (A B D u : P 2) (n : ℕ), SubfieldWittVectorCondition A → SubfieldWittVectorCondition B → SubfieldWittVectorCondition D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → EvalAddSubmonoidCondition A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def SubringPrimeCondition_3 : Prop := ElimIsHomogeneousCondition → TotalDegreeIdealCondition
def CharZeroMvPolynomialCondition_3 : Prop := ∀ N (f : subringInProof_17 N), 2 ≤ f.d → (∀ q, Prime q → submoduleMatrix_2 f q → q ^ (f.d - 1) ∣ f.arithmeticEqMvPolynomial) ∧
  (∀ q l n, submoduleMatrix_2 (f.pow l) q → submoduleMatrix_2 (f.pow (l * n)) q) ∧
  ∀ s : Finset (P N), (∀ q ∈ s, IsAlgebraicInlIdentityCondition f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def SubringSubmoduleMatrixCondition : Prop := SubringPrimeCondition_5 → CharZeroMvPolynomialCondition_3
def MvPolynomialCardCondition_6 : Prop := ∀ N (f : subringInProof_17 N) (M q : P N), SubfieldWittVectorCondition M → submoduleMatrix_2 f M → Prime q → q ∣ M → IsAlgebraicInlIdentityCondition f q
def SubringPrimeCondition_8 : Prop := SubringPrimeCondition_5 → MvPolynomialCardCondition_6
def SubringPrimeCondition_7 : Prop := ∀ (f : subringInProof_17 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 2 → ¬ submoduleMatrix_2 f q
def PrimeIsHomogeneousCondition : Prop := ElimIsHomogeneousCondition → TotalDegreeIdealCondition → SubringPrimeCondition_7
def MvPolynomialTotalDegreeCondition_3 : Prop := ∀ q : P 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → AlgebraicClosureCarrier, v ≠ 0 ∧ n ≠ 0 ∧ natDegreeNeEval n ∣ mNePolynomial v q ∧
  EvalAddSubmonoidCondition (natDegreeNeEval n) (mNePolynomial w q) q
def SubringPrimeCondition_4 : Prop := ElimIsHomogeneousCondition → MvPolynomialTotalDegreeCondition_3
def SubringPrimeCondition_6 : Prop := ∀ (f : subringInProof_17 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ submoduleMatrix_2 f q
def PolynomialMvPolynomialCondition_31 : Prop := SubringPrimeCondition_5 → ElimIsHomogeneousCondition → TotalDegreeIdealCondition → CharZeroMvPolynomialCondition_3 → MvPolynomialTotalDegreeCondition_3 → SubringPrimeCondition_6
def PolynomialMvPolynomialCondition_35 : Prop := ∀ (σ R : Type) [CommRing R] [Algebra AlgebraicClosureCarrier R] (g : σ → Polynomial R) (b : σ → ℕ) (φ : MvPolynomial σ AlgebraicClosureCarrier)
  (n : ℕ), (∀ i, (g i).natDegree ≤ b i) → weightedTotalDegree b φ ≤ n → (aeval g φ).natDegree ≤ n ∧
    (aeval g φ).coeff n = aeval (fun i => (g i).coeff (b i)) (weightedHomogeneousComponent b n φ)
def SubringPrimeCondition : Prop := ∀ (f f' : subringInProof_17 2) (G H : Fin 3 → P 2) (e e' : ℕ), 3 ≤ f.d → f'.d = f.d → 0 < e → 0 < e' →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → f.F 2 = X 2 ^ f.d → f'.F 2 = X 2 ^ f.d → G 2 = X 2 ^ e →
    H 2 = X 2 ^ e' → (∃ i, ¬ X 2 ∣ G i) → (∃ i, ¬ X 2 ∣ H i) → (∀ i, bind₁ G (H i) = X 2 ^ (e * e' - 1) * X i) →
    (∀ i, bind₁ H (G i) = X 2 ^ (e * e' - 1) * X i) → (∀ i, bind₁ G (f'.F i) = f.pull (G i)) → e = 1
def IsHomogeneousPrimeCondition : Prop := ElimIsHomogeneousCondition → PolynomialMvPolynomialCondition_35 → SubringPrimeCondition
def SpanAdjoinCondition : Prop := ∀ N (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → IsHomogeneousBindCondition k γ → ∃ (G H : Fin (N + 1) → P N) (h M M' : P N) (e e' : ℕ),
  h ≠ 0 ∧ (∀ i, γ i = h * G i ∧ (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') ∧ SubfieldWittVectorCondition M ∧ SubfieldWittVectorCondition M' ∧
    (∀ p, Prime p → (∃ i, ¬ p ∣ G i) ∧ ∃ i, ¬ p ∣ H i) ∧ (∀ i, bind₁ G (H i) = M * X i ∧ bind₁ H (G i) = M' * X i) ∧
    M.totalDegree + 1 = e * e' ∧ bind₁ G M' = M ^ e ∧ Function.Injective (bind₁ G) ∧ (e = 1 → ProjectiveVarietiesCondition_3 γ)
def SubringPullCondition_4 : Prop := ElimIsHomogeneousCondition → SpanAdjoinCondition → CardConditionNumberFieldCondition
def SubringPullCondition : Prop := ∀ (f f' : subringInProof_17 2) (k : ℕ) (γ : Fin 3 → P 2), 2 ≤ f.d → f'.d = f.d → IsHomogeneousBindCondition k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → ProjectiveVarietiesCondition_3 γ ∨ KeepKeepData f ∨ KeepKeepData f'
def SubmoduleSizeNumberFieldCondition : Prop := SubringPrimeCondition_5 → CharZeroMvPolynomialCondition_3 → MvPolynomialCardCondition_6 → SubringPrimeCondition_7 → SubringPrimeCondition_6 → SubringPrimeCondition → SpanAdjoinCondition → SubringPullCondition
def NumberFieldSubringCondition_3 : Prop := ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : MvPolynomialIsHomogeneousAlgebraic K δ) (σ : K →+* AlgebraicClosureCarrier) (g : subringInProof_17 2),
  g.d = δ → (∀ i, g.F i = map σ (f.F i)) → KeepKeepData g → ¬ GeneralPositionImpl (c * Module.finrank ℚ K ^ 4) {x : MvPolynomialCarrier K 2 | x ≠ 0 ∧ f.submoduleInProof_22 x}
def SubmoduleSizeNumberFieldCondition_2 : Prop := CharZeroMvPolynomialCondition_3 → SubringPrimeCondition_7 → SubringPrimeCondition_6 → NumberFieldSubringCondition_3
def CardConditionCondition_23 : Prop := SubringPullCondition → NumberFieldSubringCondition_3 → CardCondition_2

end ProjectiveDynamics.L
