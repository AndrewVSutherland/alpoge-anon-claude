import P.FixedDegreeWittMethod.InfinitePlaceShapes.NumberFieldFactorialCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.RelativeForm
open AbcStatement (ht)

theorem finrankCondition_2 : FinrankCondition_4 := by
  intro hend F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isIntegralInProof_181, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have hshapeImpl : ∀ κ, κ.ShiftCondition d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := hend F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.infinitePlaceInProof d.κ₁ S ch.shape
    (d.clsInfinitePlace ch) (d.clsMatrix ch) ch.l₁ e d.t isIntegralInProof_181.ne_zero hK
    (fun w => hshapeImpl _ (hK.2.1 w).1 _) (fun w => hshapeImpl _ (hK.2.2.1 w).1 _)
  have hJImpl : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left hJImpl hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end Arithmetic.FixedDegree
