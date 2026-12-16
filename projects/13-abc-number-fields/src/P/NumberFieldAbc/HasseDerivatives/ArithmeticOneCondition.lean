import P.NumberFieldAbc.WittAuxiliaryPolynomials.Shift
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PermEmpty
import Mathlib.RingTheory.Polynomial.RationalRoot
import P.AbcPolynomialMethod.AbcStatements.Tower

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide

def IdealAbsNormCondition {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def FinitePlaceInfinitePlaceCondition {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, IdealAbsNormCondition q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def arithmeticOne_2 (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def PowerSeriesCoeffCondition_3 {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def factorialInProof_3 (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def MvPolynomialEffectiveFormCondition : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialInProof_3 d ∧
  (∀ i, MatrixDerivationCondition 2 (factorialInProof_3 d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    PowerSeriesCoeffCondition_3 ξ (lmulCharpoly d x₀) v →
    FinitePlaceInfinitePlaceCondition (fun i : {i // aeval (lmulCharpoly d x₀) (ξ i) ≠ 0} => aeval (lmulCharpoly d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (lmulCharpoly d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - factorialInProof_3 d)

end Arithmetic.One

end

end

section

open scoped BigOperators
noncomputable section

namespace Arithmetic.One
open MvPolynomial NumberField Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide

def PolynomialPowerSeriesCondition : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
      (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def factorialInProof_18 (d n L : ℕ) : ℕ := arithmeticOne_2 (factorialInProof_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def MatrixTranslateIsSymmPhaseCases : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : MvPolynomialSmallAevalIsLeftData X (2 ^ 2 ^ L) s r (lmulCharpoly d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcStatement.ht x₀ / (n + 2) ≤
      AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ factorialInProof_18 d n L : ℕ) * Real.log X ≤ AbcStatement.ht x₀ →
  ValuationSubmonoidCondition (2 ^ 2 ^ factorialInProof_18 d n L) m (AbcStatement.ht x₀) S.imLmEqReLm

end Arithmetic.One

end

end

section

noncomputable section
namespace Arithmetic.One
open Polynomial Arithmetic.WittVectorMethod.NumberFieldSide

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def matrixNatDegree (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def derivativeInProof (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def aevalDerivative (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (matrixNatDegree n (derivativeInProof n g)) (hasseDeriv k g)).charpoly

def rangeCoeff_2 : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ rangeCoeff_2 n (derivativeInProof n g) ++
      (List.range (n + 1)).flatMap fun k => rangeCoeff_2 n (aevalDerivative n k g)

def arithmeticOne_3 {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def rangeCoeffSymbols {d : ℕ} (t : Fin d → R) : List R :=
  rangeCoeff_2 d (arithmeticOne_3 t) ++ rangeCoeff_2 d ((-1) ^ d * (arithmeticOne_3 t).comp (1 - X))
end Symbols

def MvPolynomialFactorialCondition : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), rangeCoeffSymbols (φ ∘ t) = (rangeCoeffSymbols t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, MatrixDerivationCondition 2 (factorialInProof_3 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def CharZeroIsAlgClosedCondition_12 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def powerSeriesCoeff {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def IsDomainAevalCondition : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
    (a : Fin n → R) (h : R[X]),
  (aeval (matrixNatDegree n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))

def CharZeroIsAlgClosedCondition_24 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ rangeCoeff_2 n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
        (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def CharZeroIsAlgClosedCondition_19 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) →
    w (powerSeriesCoeff x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (powerSeriesCoeff s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (powerSeriesCoeff x - ρ * e) < 1

def CharZeroIsAlgClosedCondition_18 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1) → w (powerSeriesCoeff x) ≤ 1

def ArithmeticOneCondition : Prop := PolynomialPowerSeriesCondition → IsDomainAevalCondition → CharZeroIsAlgClosedCondition_24
def ArithmeticOneCondition_2 : Prop := IsDomainAevalCondition → CharZeroIsAlgClosedCondition_24 → CharZeroIsAlgClosedCondition_12 → CharZeroIsAlgClosedCondition_19 ∧
    CharZeroIsAlgClosedCondition_18

end Arithmetic.One

end

end
