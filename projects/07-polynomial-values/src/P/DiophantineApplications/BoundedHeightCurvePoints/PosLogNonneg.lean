module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ComputableRelativeAbcCondition

@[expose] public section

noncomputable section

namespace Arithmetic.HomogenizeDiscrTheory

open Real Module NumberField AbcStatement

namespace NumberFieldLogCondition_20

variable {L : Type} [Field L] [NumberField L]

theorem finrankEqLog (x : L) : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hpos.ne']

theorem multLeHeight (w : InfinitePlace L) (x : L) :
    (w.mult : ℝ) * log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v x) :=
    finsum_nonneg fun _ => posLog_nonneg
  have hinf : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

theorem logLeHeight_6 (σ : L →+* ℂ) (x : L) : log ‖σ x‖ ≤ Height.logHeight₁ x := by
  have h := multLeHeight (InfinitePlace.mk σ) x
  rw [InfinitePlace.apply] at h
  have differentiableOnEqExp : log ‖σ x‖ ≤ log⁺ ‖σ x‖ := by
    rw [posLog_apply]
    exact le_max_right _ _
  have hmult : log⁺ ‖σ x‖ ≤ ((InfinitePlace.mk σ).mult : ℝ) * log⁺ ‖σ x‖ :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  linarith

end NumberFieldLogCondition_20

theorem posLogNonneg : NumberFieldLogCondition_20 := by
  intro L _ _ σ x
  rw [NumberFieldLogCondition_20.finrankEqLog]
  exact NumberFieldLogCondition_20.logLeHeight_6 σ x

end Arithmetic.HomogenizeDiscrTheory
