module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.PlaceEqZero
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.NumberFieldPlaceCondition
open NumberField Module Arithmetic.CompleteVarieties

variable {F : Type} [Field F] [NumberField F]

private lemma powIdentity_413 {ι : Type} [Finite ι] [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ⨆ i, f i ^ n = (⨆ i, f i) ^ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (ciSup_le fun i ↦ pow_le_pow_left₀ (hf i) (Finite.le_ciSup_of_le i le_rfl) n) ?_
  rw [← hj]
  exact Finite.le_ciSup_of_le j le_rfl

private lemma finitePlaceHasFiniteMulSupport {ι : Type} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : FinitePlace F ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have : Nonempty {j // x j ≠ 0} := ⟨⟨i₀, hi₀⟩⟩
  have H : (fun v : FinitePlace F ↦ ⨆ j : {j // x j ≠ 0}, v (x j)).HasFiniteMulSupport :=
    .iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2
  convert H using 2 with v
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
  by_cases h : x j = 0
  · rw [h, map_zero]
    exact Real.iSup_nonneg_of_nonnegHomClass ..
  · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl

theorem heightEqPlace {ι : Type} [Fintype ι] {x : ι → F} (hx : x ≠ 0) :
    Height.logHeight x = ∑ᶠ w : Place F, Real.log (⨆ i, w.norm (x i)) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin (v : FinitePlace F) : 0 < ⨆ i, v (x i) :=
    (FinitePlace.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have H := Height.mulHeight_ne_zero x
  rw [NumberField.mulHeight_eq hx] at H
  rw [sumEqInfinitePlace_2]
  · simp only [Place.norm]
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
      Real.log_mul (left_ne_zero_of_mul H) (right_ne_zero_of_mul H), Real.log_finprod hfin,
      Real.log_prod fun v _ ↦ (pow_pos ((v.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)) _).ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [powIdentity_413 (fun i ↦ apply_nonneg v (x i)) v.mult]
  · refine (finitePlaceHasFiniteMulSupport hx).subset fun v hvImpl ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hvImpl ⊢
    exact fun h ↦ hvImpl (by simp [Place.norm, h])
end Arithmetic.CompleteVarieties.NumberFieldPlaceCondition
