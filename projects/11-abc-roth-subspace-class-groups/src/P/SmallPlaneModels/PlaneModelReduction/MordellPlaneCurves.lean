import P.SmallPlaneModels.PlaneModelReduction.FinsuppEqAdd

namespace ExplicitBounds.CurveHeights
open NumberField Module Arithmetic _root_.AbcStatement

theorem mordellPlaneCurves (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G)) (hη : ∀ m, ht (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0) :
    max (ht x) (ht y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K) :=
  have both := plane _ δ K i G η rfl hδ hG hη ![x, y] h
  max_le (both 0) (both 1)

end ExplicitBounds.CurveHeights
