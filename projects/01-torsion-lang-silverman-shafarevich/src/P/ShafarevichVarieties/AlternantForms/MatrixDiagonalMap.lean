import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.ToMatrixAlgEquivDiagonal
set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties
theorem matrixDiagonalMap : AevalCondition_4 → IsAlgClosedMatrixCondition := fun submoduleInProof_8 s N _ k _ _ F Y _ hY => by
  obtain ⟨g, y, Z, hZImpl, cm, e⟩ := NeIffEvalMvPolynomialTheory.split Y
  have h0 : instMulActionInProof (Matrix.diagonal y + Z) (aevalInProof g.val F) = 0 := by
    rw [(submoduleInProof_8 s N k F).2.2.2.2.2.2.2.1, ← e, hY, aevalInProof, map_zero]
  have := NeIffEvalMvPolynomialTheory.both y Z hZImpl cm (aevalInProof g.val F) h0
  exact ⟨g, y, Z, hZImpl, e, this⟩
end ProjectiveVarieties
