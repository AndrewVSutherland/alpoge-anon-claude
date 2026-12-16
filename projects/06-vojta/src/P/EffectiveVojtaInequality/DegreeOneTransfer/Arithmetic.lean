import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg
import P.NumberFieldHouses.IdealNormBounds.FinrankFinrankPos2
import P.NumberFieldHouses.IdealNormBounds.FinrankFinrankPos
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open NumberField Module Arithmetic.modularFormCard Arithmetic.F AbcStatement

theorem oneNeZeroHspanLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ varLocalHeight x := by
  have h := finrankCastPos_2 F x 1 one_ne_zero
  have hspanImpl : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : normFinrank (1 : 𝓞 F) = 0 := by simp [normFinrank]
  rw [hspanImpl, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * varLocalHeight x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold varLocalHeight
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (houseBound_14 w _))
  rw [← Finset.sum_mul, infinitePlaceEqFinrank_4] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * varLocalHeight x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem normEqNormFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    intLogHeight (Algebra.norm ℤ x) = normFinrank x := by
  unfold intLogHeight normFinrank
  rw [max_eq_right (NormEqProdEmbeddingsHxyTheory.absNormBound x hx)]

theorem finrankFinrankPos : NumberFieldMaxCondition := by
  intro F _ _
  refine ⟨oneLeLogDiscr_2, fun x y => ?_⟩
  obtain ⟨hmul, haddImpl, hneg, hnn, hdivImpl, hnorm, -, hint⟩ := finrankBoundFinrankNonneg F x y
  refine ⟨hmul, haddImpl, hneg, hnn, hdivImpl, oneNeZeroHspanLe x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * varLocalHeight (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [intLogHeight] using this
    · rw [normEqNormFinrank x hx]
      exact (hnorm hx).2
  · intro hx
    rw [normEqNormFinrank x hx, infinitePlaceEqNormFinrank x hx]
  · intro L hL
    refine ⟨fun h w => ?_, lBound_8 hL⟩
    have h1 : w (x : F) ≤ Real.exp (varLocalHeight x) := by
      unfold varLocalHeight
      rw [Real.exp_log (by positivity)]
      exact (houseBound_14 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

theorem arithmeticInProof_57 : NumberFieldIdealCondition_15 := finrankFinrankPos_7

end Arithmetic.V.DegreeOneTransfer
