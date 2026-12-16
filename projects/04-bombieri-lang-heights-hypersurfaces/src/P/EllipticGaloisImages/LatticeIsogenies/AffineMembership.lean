module
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint

@[expose] public section

namespace Corollaries

theorem affineMembership {K : Type} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) {z : ℂ}
    (hz : IsAlgebraic ℚ z) : z ∈ ι.range := by
  have : CharZero K := ι.charZero
  have hp : minpoly ℚ z ≠ 0 := minpoly.ne_zero hz.isIntegral
  have oneLeExpExp : (((minpoly ℚ z).map (algebraMap ℚ K)).map ι).IsRoot z := by
    rw [Polynomial.map_map, Subsingleton.elim (ι.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ),
      Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  exact (IsAlgClosed.splits _).mem_range_of_isRoot
    (Polynomial.map_ne_zero hp) oneLeExpExp

end Corollaries
