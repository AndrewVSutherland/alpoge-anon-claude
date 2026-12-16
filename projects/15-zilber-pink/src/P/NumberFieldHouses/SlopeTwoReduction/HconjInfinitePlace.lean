import P.NumberFieldHouses.SlopeTwoReduction.NumberFieldLogCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open NumberField

private lemma houseLeB {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma normInfinitePlace {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma finrankLeNorm_4 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) (hc : 1 ≤ finrankExp_3 F * c)
    (hx : InfinitePlaceFinrankExpCondition x c) :
    (finrankExp_3 F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * finrankExp_3 F * c) ^ Module.finrank ℚ F := by
  rw [normInfinitePlace, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem hconjInfinitePlace : NumberFieldHouseCondition_6 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * finrankExp_3 F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * finrankExp_3 F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have logMax_18 : house (x : F) ≤ 3 * finrankExp_3 F * c := houseLeB _ hB hconj
  obtain ⟨hlo, hhi⟩ := finrankLeNorm_4 x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have hlpImpl : Arithmetic.intLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [Arithmetic.intLogHeight, max_eq_right hN1]
  refine ⟨fun φ => ?_, logMax_18, ?_, ?_⟩
  · refine logMax_18.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [Arithmetic.AllDegreesForm.normFinrank, hlpImpl, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [Arithmetic.AllDegreesForm.normFinrank, hlpImpl, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
