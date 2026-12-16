import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition
import P.NumberFieldHouses.EffectiveCurveHeights.DerivativeAdjoinRoot

noncomputable section
namespace Arithmetic.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def NatDegreeCoeffCondition_4 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def valueNonnegUnfold_3 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def derivativeInProof_9 (G u : R[X][X]) : R[X][X] := derivative G * valueNonnegUnfold_3 u - valueNonnegUnfold_3 G * derivative u

def mvPolynomialAeval_9 (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

def finProdFinEquivInProof_4 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def monomialInProof_4 (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def filterRange (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

def derivativeInProof_4 (G u : R[X][X]) : R[X][X] := derivative G * derivativeInProof_9 G u - u * derivativeInProof_9 G (derivative G)

def arithmeticInProof_61 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def arithmeticInProof_63 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def matrixInProof_257 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (arithmeticInProof_61 a N)) R := fun o c =>
  filterRange (Fin.addCases (motive := fun _ => R[X][X]) (fun isUnitComap => derivativeInProof_4 G (monomialInProof_4 (finProdFinEquivInProof_4 (N - 1) (a * N) isUnitComap)))
    (fun padicIntDistinct => -(G * monomialInProof_4 (finProdFinEquivInProof_4 (2 * N) (2 * a * N) padicIntDistinct))) c) (finProdFinEquivInProof_4 (3 * N) (3 * a * N) o)

def matrixInProof_262 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (arithmeticInProof_63 a N)) R := fun o c =>
  filterRange (Fin.addCases (motive := fun _ => R[X][X]) (fun ofRealIdentity => monomialInProof_4 (finProdFinEquivInProof_4 (N - 1) (a * N) ofRealIdentity) * G)
    (fun subIffAsIdeal => monomialInProof_4 (finProdFinEquivInProof_4 (N - 1) (a * N) subIffAsIdeal) * derivative G) c) (finProdFinEquivInProof_4 (2 * N) (2 * a * N) o)
end Ring

def DerivativeCondition_2 {K : Type} [Field K] (G u w : K[X][X]) : Prop :=
  derivative G * submoduleEqZero_4 G u - u * submoduleEqZero_4 G (derivative G) = G * w

def MapRingHomDerivativeCondition : Prop :=
  ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
    NatDegreeCoeffCondition_4 N (a * N) (G.map (mapRingHom φ)) →
    ((∀ u w : K[X][X], NatDegreeCoeffCondition_4 (N - 1) (a * N) u → NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) w → DerivativeCondition_2 (G.map (mapRingHom φ)) u w →
        w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
      arithmeticInProof_61 a N ≤ ((matrixInProof_257 a N G).map φ).rank + 1) ∧
    (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], NatDegreeCoeffCondition_4 (N - 1) (a * N) u → NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) w →
      DerivativeCondition_2 (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative (G.map (mapRingHom φ))) →
      ((matrixInProof_257 a N G).map φ).rank + 2 ≤ arithmeticInProof_61 a N) ∧
    ((∀ x y : K[X][X], NatDegreeCoeffCondition_4 (N - 1) (a * N) x → NatDegreeCoeffCondition_4 (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
      arithmeticInProof_63 a N ≤ ((matrixInProof_262 a N G).map φ).rank) ∧
    (∀ x y : K[X][X], NatDegreeCoeffCondition_4 (N - 1) (a * N) x → NatDegreeCoeffCondition_4 (N - 1) (a * N) y →
      x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ((matrixInProof_262 a N G).map φ).rank < arithmeticInProof_63 a N)

def CharZeroMonicCondition_2 : Prop :=
  IsAlgClosedCharZeroCondition_12 → ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
    Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
    (∀ u w : L[X][X], u.natDegree ≤ N - 1 → DerivativeCondition_2 G u w → w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
    (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0)

def CharPMonicCondition : Prop :=
  MonicNatDegreeCondition_4 → ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
    G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p → submoduleInProof_3 a (a * N : ℕ) G →
    derivative G ≠ 0 ∧
    ((∃ u w : K[X][X], NatDegreeCoeffCondition_4 (N - 1) (a * N) u ∧ NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) w ∧ DerivativeCondition_2 G u w ∧
        (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
      (∃ x y : K[X][X], NatDegreeCoeffCondition_4 (N - 1) (a * N) x ∧ NatDegreeCoeffCondition_4 (N - 1) (a * N) y ∧ x * G + y * derivative G = 0 ∧
        (x ≠ 0 ∨ y ≠ 0)))

def arithmeticInProof_36 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

def NumberFieldMvPolynomialCondition_99 : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ), 0 ≤ Λ →
    MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod → (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    (∀ i j, Real.log (max 1 (house ((matrixInProof_257 a N (mvPolynomialAeval_9 matrixSubmoduleZMod) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (arithmeticInProof_36 a N)) ∧
    (∀ i j, Real.log (max 1 (house ((matrixInProof_262 a N (mvPolynomialAeval_9 matrixSubmoduleZMod) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (arithmeticInProof_36 a N))

end Arithmetic.D
