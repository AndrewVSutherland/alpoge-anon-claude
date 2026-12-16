import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3

namespace ThetaCharacteristics.K

open Complex ComplexConjugate
open AlgebraicNumberSetting

theorem xIdentity_89 (e : AlgebraicNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ : Algebra AlgebraicNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral AlgebraicNumbers x := (h.tower_top AlgebraicNumbers).isIntegral
  exact minpoly.mem_range_of_degree_eq_one AlgebraicNumbers x
    (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers (minpoly.irreducible h1))

end ThetaCharacteristics.K
