module

public import P.WittLinearExtension.TeichmullerFibres.HyPos
public import P.WittLinearExtension.TeichmullerWords.MatrixCondition
public import P.WittLinearExtension.TeichmullerWords.MatrixWittVector
public import P.WittLinearExtension.TeichmullerWords.Subfield
public import P.WittLinearExtension.TeichmullerWords.NilEventually
public import P.WittLinearExtension.TeichmullerWords.Epsilon
public import P.WittLinearExtension.ModuleRealization.LimOutWord
public import P.WittLinearExtension.ModuleRealization.FixLineLamHa
public import P.WittLinearExtension.ModuleRealization.LamHZ
public import P.WittLinearExtension.WittFrames.LamCondition
public import P.WittLinearExtension.WittFrames.GramNormalLimRule

@[expose] public section

namespace ArtinLSeries.WittLinearExtension
open ArtinLSeries.WittLinearExtension ArtinLSeries.WittLinearExtension.ModuleRealization

theorem lamGt_18 : PrimeNeZeroCondition_3 fun S U lam m => ∃ ξ, LamGamCondition S U lam m ξ := by
  intro p _ _ W _ D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.seven_le; omega
  have lines : PrimeSubfieldCondition_6 fun X => Nonempty (LineRealZMODConditionIntRuleData X) := fun p _ m Ω κ X h =>
    limOutWord hyPos hcongMatrix matrixWittVector_3 p m Ω κ X h
      (limEpsilon hyPos p m Ω κ X h (huToFinset p m Ω κ X h) (nilEventually p m Ω κ X h))
  obtain ⟨ξ, hξ⟩ := lamHZ hyPos fixLineLamHa lines p W D S U lam m hU hI ok
  have ex := S.exact hU hI ok (m + 1)
  exact ⟨ξ, hξ, gramNormalLimRule hyPos p _ _ _ ξ _ m.succ_pos odd ex hξ.1
    (lamCondition_2 hcongMatrix matrixWittVector_3 p _ _ _ ξ _ m.succ_pos odd ex hξ.1)⟩

end ArtinLSeries.WittLinearExtension
