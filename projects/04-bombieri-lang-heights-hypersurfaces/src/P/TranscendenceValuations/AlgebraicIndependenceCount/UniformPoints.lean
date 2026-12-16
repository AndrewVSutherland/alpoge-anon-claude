import P.TranscendenceValuations.AlgebraicIndependenceCount.AlgebraicIndependentEncard
import P.TranscendenceValuations.AlgebraicIndependenceCount.Opt
set_option autoImplicit false
namespace UniformPoints.PrimeRenameIffIsoTheory.S
open MvPolynomial
theorem uniformPoints_22 (iso : UniformPoints.S.ContainsSpecialLinearCardCondition_2) : UniformPoints.S.MvPolynomialAevalCondition_13 := by
  intro k _ _ _ L _ _ N δ X ξ ⟨T, natDegreeLeIffCoeffEqZeroCoeffEq, eXImpl⟩ h top c l σ _ a b w uniformPointsSucc dbImpl ind n
  subst eXImpl
  have H := rangeEqIdeal (c := c + 1) (B := (c + 1 + 1) ^ Fintype.card (Fin N)) (T := T) (ξ := ξ) (fun Ω _ _ _ T' d => iso Ω (Fin N) (c + 1) T' d)
    (fun A m => (natDegreeLeIffCoeffEqZeroCoeffEq A m).trans (Nat.le_succ_of_le l)) h top (Nat.le_add_left 1 c) (w := w) (fun i => by
      by_cases z : aeval ξ b = 0
      · exact ⟨0, 1, by simp, by simp, by simp, by simp [w, z]⟩
      · exact ⟨a i, b, (uniformPointsSucc i).trans c.le_succ, dbImpl.trans c.le_succ, z, rfl⟩) ind n
  rw [Fintype.card_fin] at H
  exact H
end UniformPoints.PrimeRenameIffIsoTheory.S
