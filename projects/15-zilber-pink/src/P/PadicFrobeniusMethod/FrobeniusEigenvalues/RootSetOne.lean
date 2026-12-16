import P.PadicFrobeniusMethod.LocalFrobeniusData.SubalgebraForAllDataCondition
import P.PureShimuraVarieties.LieLattices.ModelSequenceOfBlowupsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Polynomial
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff Eqv natDegreeBound)
open ToMonoidHomUnderTheory (affineHeightIdeal)
open Top (dualNumber)

abbrev valuationSubringArithmeticAction := ℂ ≃+* ℂ
def submoduleMatrix_2 (k : dualNumber) (σ : valuationSubringArithmeticAction) : Prop := ∀ a ∈ k, σ a = a
def One {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) (k : dualNumber) : Prop := affineHeightIdeal v ∧ ∀ a ∈ k, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε
def IsAlgebraicCoprimeCondition {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) (e : ℕ) (τ : valuationSubringArithmeticAction) : Prop := 0 < e ∧ ∀ a, IsAlgebraic ℚ a → v.ν a ≤ 1 → v.ν (τ a - a ^ p ^ e) < 1
def PosLinMonLinData {n : ℕ} (M : ℕ) (α β : FlipCondition n ℚ) : Prop := ∃ (d : ℕ) (A : FlipCondition n ℤ), d.Coprime M ∧ (d : ℚ) • (α - β) = (M : ℚ) • isAlgebraicIff A
abbrev rtImpl {n : ℕ} (δ : FlipCondition n ℚ) : Set ℂ := (minpoly ℚ δ).rootSet ℂ
def AevalCondition_10 (R : Set ℂ) (P : ℚ[X]) : Prop := ∀ a ∈ R, aeval a P ≠ 0 ∧ ∀ b ∈ R, a * b ∈ R → aeval (a * b) P = aeval a P * aeval b P

def FiniteDimensionalSubmoduleMatrix : Prop := ∀ (k E : dualNumber) (τ : valuationSubringArithmeticAction) (r : ℕ), FiniteDimensional ℚ E → k ≤ E → submoduleMatrix_2 k τ → 0 < r →
  ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p), ¬ p ∣ r ∧ One v k ∧ ∀ a ∈ E, v.σ a = τ a
def RootSetAevalCondition : Prop := E.EqvSymCondition → ToMonoidHomUnderTheory.ValuationSubringComapCondition → FiniteDimensionalSubmoduleMatrix
def ElimMatrixCondition : Prop := ∀ (f : ℚ[X]) (F : ℂ → ℂ), (∀ σ : valuationSubringArithmeticAction, ∀ a ∈ f.rootSet ℂ, σ (F a) = F (σ a)) →
  ∃ P : ℚ[X], ∀ a ∈ f.rootSet ℂ, aeval a P = F a
def BinaryPolynomialIsAlgClosedCondition : Prop := ∀ (K : dualNumber) [FiniteDimensional ℚ K] (θ : K) (m : ℕ), IsIntegral ℤ θ → 0 < m →
  (∀ q, q.Prime → q ≤ Module.finrank ℚ K → q ∣ m) → ∃ (a : K) (t : ℕ), IsIntegral ℤ ((a - θ) / m) ∧ 0 < t ∧
    ∏ φ : K →ₐ[ℚ] ℂ, φ a = t ∧ ∀ q, q.Prime → q ∣ t → ¬ q ∣ m → ∃ w : MatrixSubmoduleArithmeticAction q, One w K ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def FiniteDimensionalSubmoduleMatrix_3 : Prop := ∀ (k E : dualNumber) (p e m : ℕ) (v : MatrixSubmoduleArithmeticAction p) (τ : valuationSubringArithmeticAction), FiniteDimensional ℚ E → k ≤ E → submoduleMatrix_2 k τ → IsAlgebraicCoprimeCondition v e τ →
  0 < m → m.Coprime p → ∃ (K : dualNumber) (_ : FiniteDimensional ℚ K) (a : K) (s : Finset ℕ) (j i : ℕ → ℕ), k ≤ K ∧
    IsIntegral ℤ ((a - 1) / m) ∧ ∏ φ : K →ₐ[ℚ] ℂ, φ a = (p ^ e * ∏ q ∈ s, q ^ j q : ℕ) ∧ submoduleMatrix_2 E (τ ^ (1 + ∑ q ∈ s, i q * j q)) ∧
    ∀ q ∈ s, ¬ q ∣ m * p ∧ ∃ w : MatrixSubmoduleArithmeticAction q, One w k ∧ (∀ b ∈ E, w.σ b = (τ ^ i q) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def MinpolySeparableCondition_2 : Prop := BinaryPolynomialIsAlgClosedCondition → FiniteDimensionalSubmoduleMatrix_3
def MinpolySeparableCondition : Prop := ∀ (n N : ℕ) (δ₀ : FlipCondition n ℚ) (wt : ℂ → ℤ) (k : dualNumber) (u : valuationSubringArithmeticAction → ℕ → FlipCondition n ℤ), 0 < N → (minpoly ℚ δ₀).Separable →
  FiniteDimensional ℚ k → (∀ b ∈ rtImpl δ₀, b ∈ k ∧ ‖b‖ = 1 ∧ |wt b| ≤ 1 ∧ wt b⁻¹ = -wt b) →
  (∀ M, 0 < M → (∀ σ σ', submoduleMatrix_2 k σ → submoduleMatrix_2 k σ' → expSym M (u (σ * σ') M) (u σ M * u σ' M)) ∧
    (∀ σ M', submoduleMatrix_2 k σ → M' ∣ M → expSym M' (u σ M') (u σ M)) ∧ ∃ E : dualNumber, FiniteDimensional ℚ E ∧ ∀ σ, submoduleMatrix_2 E σ → expSym M (u σ M) 1) →
  (∀ q (w : MatrixSubmoduleArithmeticAction q), ¬ q ∣ N → One w k → ∃ P : ℚ[X], (∀ b ∈ rtImpl δ₀, ‖aeval b P‖ = 1 ∧ w.ν (aeval b P) = w.ν q ^ wt b) ∧
    ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ₀ P) (isAlgebraicIff (u w.σ M))) →
  ∀ p e (v : MatrixSubmoduleArithmeticAction p) τ, submoduleMatrix_2 k τ → IsAlgebraicCoprimeCondition v e τ → ∃ P : ℚ[X], (∀ b ∈ rtImpl δ₀, ‖aeval b P‖ = 1 ∧ IsIntegral ℤ (p ^ e * aeval b P)) ∧
    ∀ M, 0 < M → M.Coprime p → Eqv p M (aeval δ₀ P) (isAlgebraicIff (u τ M))
def FiniteDimensionalSubmoduleMatrix_2 : Prop := ElimMatrixCondition → FiniteDimensionalSubmoduleMatrix_3 → MinpolySeparableCondition
def MeasurableConditionSubsemiringDep : Prop := ∀ (L : dualNumber) (a : ℂ) (e : ℕ), Complex.I ∈ L → a ∈ L → FiniteDimensional ℚ L → 0 < e →
  (∀ σ, submoduleMatrix_2 L σ → ∃ b, b ^ e = a ∧ σ b = b) → ∃ b ∈ L, b ^ e = a
def MinpolySeparableCondition_4 : Prop := ∀ n, ∃ c, 0 < c ∧ ∀ (δ : FlipCondition n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : FlipCondition n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ AevalCondition_10 (rtImpl δ) P
def PrimeFiniteDimensionalCondition : Prop := FiniteDimensionalSubmoduleMatrix → ElimMatrixCondition → MeasurableConditionSubsemiringDep → MinpolySeparableCondition_4
def DistBoundSubmoduleCondition : Prop := ∀ (n r : ℕ) [Fact r.Prime], ∃ c, 0 < c ∧ ∀ (ζ : FlipCondition n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
def FiniteDimensionalSubmonoidCondition : Prop := ∀ (k : dualNumber) (c N : ℕ), FiniteDimensional ℚ k → 0 < c → 0 < N → ∃ c', 0 < c' ∧
  ∀ (l : ℕ) (G : Submonoid valuationSubringArithmeticAction) (E : dualNumber), l.Prime → FiniteDimensional ℚ E → (∀ σ, submoduleMatrix_2 E σ → σ ∈ G) →
    (∀ ρ, submoduleMatrix_2 k ρ → ∀ σ ∈ G, ρ * σ * ρ⁻¹ ∈ G) → (∀ p (v : MatrixSubmoduleArithmeticAction p), ¬ p ∣ N * l → One v k → v.σ ^ (c * natDegreeBound c p) ∈ G) →
    ∀ σ, submoduleMatrix_2 k σ → σ ^ c' ∈ G
def CharZeroMvPolynomialCondition_65 : Prop := FiniteDimensionalSubmoduleMatrix → FiniteDimensionalSubmonoidCondition
def ValuationSubringIdealCondition_7 : Prop := ∀ (n m : ℕ) (δ : FlipCondition n ℚ) (F : Type) [Field F] [CharZero F] (Q : MvPolynomial (Fin n × Fin n) F), 0 < m →
  (minpoly ℚ δ).Separable → PosLinMonLinData 3 δ 1 → (∀ j, MvPolynomial.eval (fun i => ((δ ^ (m * j)) i.1 i.2 : F)) Q = 0) →
    ∀ j, MvPolynomial.eval (fun i => ((δ ^ j) i.1 i.2 : F)) Q = 0
def PrimeNatDegreeCondition_2 : Prop := ∀ n c : ℕ, Set.Finite {R : Set (Fin n → ℤ) | ∃ (p : ℕ) (f : ℚ[X]) (a : Fin n → ℂ), p.Prime ∧ f.natDegree ≤ n ∧
  (∀ b ∈ f.rootSet ℂ, ‖b‖ = 1 ∧ IsIntegral ℤ (p ^ c * b)) ∧ (∀ i, a i ∈ f.rootSet ℂ) ∧ R = {m | IsOfFinOrder (∏ i, a i ^ m i)}}

end PureShimura.SpecialPointFrobenius
