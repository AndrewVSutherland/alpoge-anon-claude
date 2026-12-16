import P.NumberFieldHouses.EffectiveCurveHeights.NumberFieldFinrankCondition
import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraicNumbers

noncomputable section
namespace Arithmetic.CurveHeights
open NumberField Polynomial D

def PolyIsHomogeneousCondition : Prop := ∀ a N d : ℕ,
  EffectiveCurveHeights.NumberFieldFinrankCondition_94 a N d ((15 * a * N * d : ℝ) ^ (16 * 10 ^ 7 * d)) ((15 * a * N * d : ℝ) ^ (31 * 10 ^ 14 * d))

def Superelliptic : Prop := ∀ N m d : ℕ, SuperellipticCondition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hU f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (4 * 10 ^ 15 * d)

def SmoothPlane : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      AbcStatement.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hP G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d)

def Plane : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end Arithmetic.CurveHeights
