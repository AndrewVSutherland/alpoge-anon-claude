module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth5
public import P.EffectiveHeightBounds.FormHeights.UnfoldLogNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem consFinrank : NumberFieldMaxCondition_2 := by
  classical
  intro F _ _ σ α
  set x : Fin 2 → F := Fin.cons 1 ![α] with hx
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : 1 ≤ relativeLogHeight x := relativeLogHeightCons_2 x 0 (by simp [x])
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * formHeight ![α]) = relativeLogHeight x := by
    unfold formHeight affineHeight
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log (by linarith)]
  rw [hE]
  have hI : ∀ w : InfinitePlace F, 1 ≤ infiniteNorm w x := fun w => by
    unfold infiniteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
  have hF : ∀ v : FinitePlace F, 1 ≤ finiteNorm v x := fun v => by
    unfold finiteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) 0 (by simp [x])
  set w := InfinitePlace.mk σ
  have hw : max 1 ‖σ α‖ ≤ infiniteNorm w x := by
    unfold infiniteNorm
    refine max_le ?_ ?_
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 1
        (by simp [x, w, InfinitePlace.apply])
  have hpowImpl : infiniteNorm w x ≤ infiniteNorm w x ^ w.mult :=
    le_self_pow₀ (hI w) InfinitePlace.mult_ne_zero
  have hrestImpl : 1 ≤ ∏ w' ∈ Finset.univ.erase w, infiniteNorm w' x ^ w'.mult :=
    Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w')
  have hprodImpl : infiniteNorm w x ^ w.mult ≤ ∏ w' : InfinitePlace F, infiniteNorm w' x ^ w'.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (zero_le_one.trans ((hI w).trans hpowImpl)) hrestImpl
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace F, finiteNorm v x := one_le_finprod hF
  unfold relativeLogHeight
  calc max 1 ‖σ α‖ ≤ ∏ w' : InfinitePlace F, infiniteNorm w' x ^ w'.mult := hw.trans (hpowImpl.trans hprodImpl)
    _ ≤ _ := le_mul_of_one_le_right
        (zero_le_one.trans (Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w'))) hfin

end Arithmetic.Roth.Subspace
