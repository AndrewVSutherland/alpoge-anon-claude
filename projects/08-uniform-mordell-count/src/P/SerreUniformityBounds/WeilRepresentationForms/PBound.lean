module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition2
public import P.SerreUniformityBounds.WeilRepresentationForms.Discr

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Real UpperHalfPlane Corollaries

private theorem pBound_9 {p : ℕ} (hp : corollariesInProof_4 ≤ p) : 100 ≤ p := by
  have h := CorollariesCondition_36.powLeP hp
  have h2 : (100 : ℝ) ≤ p := le_trans (by norm_num) h
  exact_mod_cast h2

theorem pBound_5 : CorollariesCondition_380 := by
  intro hN hW p _ c τ hp hτ
  exact ⟨hN p c τ (pBound_9 hp) hτ,
    fun h => hW p c τ (CorollariesCondition_36.powLeP hp) hτ h⟩

end Arithmetic.Variants.ModularFormHeights
