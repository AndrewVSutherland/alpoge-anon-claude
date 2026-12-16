module
public import P.BombieriLangHeights.ExplicitHeights.Regular
public import P.BombieriLangHeights.DivisorialModels.PairBasis
public import P.BombieriLangHeights.ExplicitHeights.ExceptionalLeLogHeight2
public import P.BombieriLangHeights.ExplicitHeights.ExceptionalLeLogHeight

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights
open MvPolynomial LiftLangCondition

theorem hqAeval : LiftLangCondition := by
  intro G G' hL logHeightInProof_12 typCondition_2 logHeightInProof_16
  refine ⟨fun posLogInProof_3 => ?_, fun posLogInProof_3 => ?_⟩ <;>
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    obtain ⟨b, δ, hδ, hD, hjacImpl⟩ := matrixDetEqPair P T hB.1
    have hq' : ∀ i, q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i) := fun i => by
      rw [← hq i]
      field_simp
    first
      | exact exceptionalLeLogHeight_3 hL logHeightInProof_12 typCondition_2 logHeightInProof_16 posLogInProof_3 g (pairInProof_3 P b) T m k N _ p _ hD
          (pairGtPow hjacImpl hB) (pairGtPow_2 hjacImpl hF) hq' F y hy
      | exact exceptionalLeLogHeight_2 hL logHeightInProof_12 typCondition_2 logHeightInProof_16 posLogInProof_3 g (pairInProof_3 P b) T m k N _ p _
          hD
          (pairGtPow hjacImpl hB) (pairGtPow_2 hjacImpl hF) hq' F y hy

end Arithmetic.ExplicitHeights
