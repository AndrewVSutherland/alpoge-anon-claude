module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework
namespace MapComapEqMapTopTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem subEqSupportMonomial {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {x : L} (hp : E.subalgebraMvPolynomial (x, 1)) (j : ℕ) :
    E.sections (j + 1) ⊓ (⊥ : h.W.M.Sub Unit).comap (BinaryForms.monomialRow (x, (1 : L)) (j + 1)) =
      (E.sections j).map (BinaryForms.linearMulMatrix (1 : L) (-x) j) := by
  have hp0 : ((x, (1 : L)) : L × L) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Prod.snd h0)
  have hkerImpl := BinaryForms.submoduleSystemSub_2 (M := h.W.M) hp0 j
  have onePointInfty_2 : E.subalgebraMvPolynomial (-x, -(1 : L)) := by
    refine ⟨fun h0 => one_ne_zero (neg_eq_zero.mp (congrArg Prod.snd h0)), fun v => ?_⟩
    have := hp.2 v
    simp only [BinaryForms.Data.natDegreeNeEval, mul_neg, mul_one] at this ⊢
    rw [← neg_add]
    exact neg_ne_zero.mpr this
  have hcomImpl := E.toData.comapSubmoduleIdentity_5 (α := (1 : L)) (β := -x) (by simpa using onePointInfty_2) j
  rw [hkerImpl, ← hcomImpl]
  apply Subtype.ext
  change (E.sections (j + 1)).1 ⊓ Submodule.map _ ⊤ =
    Submodule.map _ (Submodule.comap _ (E.sections (j + 1)).1)
  rw [Submodule.map_comap_eq, Submodule.map_top, inf_comm]

end MapComapEqMapTopTheory
end ZeroFreeHalfPlane.Field
