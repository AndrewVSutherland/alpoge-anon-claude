import P.NumberFieldHouses.SlopeTwoReduction.UseExt
import P.NumberFieldHouses.SlopeTwoReduction.ExpOneLeExp
import P.NumberFieldHouses.SlopeTwoReduction.FinrankBoundValueNonneg

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework NumberField modularFormCard Arithmetic.AllDegreesForm Module
open Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition.IdealBirationalCondition (houseBound houseLeB logBound_21)

namespace NumberFieldInfinitePlaceCondition_26

private lemma xLeExp_4 {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.posLog x) := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

end NumberFieldInfinitePlaceCondition_26

open NumberFieldInfinitePlaceCondition_26 in
theorem hfinCompHu : ArithmeticFlatCondition_10 := by
  intro hfinComp F _ _ Φ _ y u N b hu hb
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hb0Impl : 0 ≤ (Fintype.card Φ : ℝ) * b := by
    rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨f⟩⟩
    · simp
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have h0 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (y f : F)) :=
        Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have h1 := hb f
      exact le_of_mul_le_mul_left (by linarith : finrank ℚ F * (0 : ℝ) ≤ finrank ℚ F * b) hd
  set A : ℝ := varLocalHeight u + Fintype.card Φ * b with hAEqAdd
  have hA : 0 ≤ A := add_nonneg (modularFormCard.valueNonneg_7 u) hb0Impl
  set s : InfinitePlace F → ℝ := fun w => ∑ f, Real.posLog (w (y f : F)) with hsdef
  have hs : ∀ w, 0 ≤ s w := fun w => Finset.sum_nonneg fun f _ => Real.posLog_nonneg
  set rangeFilter : InfinitePlace F → ℝ := fun w => Real.exp (A - s w)
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * s w ≤ Fintype.card Φ * (finrank ℚ F * b) := by
    simp only [hsdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _f : Φ, finrank ℚ F * b := Finset.sum_le_sum fun f _ => hb f
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, rangeFilter w ^ w.mult := by
    have e : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
      rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
    have hexpImpl : ∏ w : InfinitePlace F, rangeFilter w ^ w.mult = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul]
    have hlinImpl : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w) =
        finrank ℚ F * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * s w := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    rw [e, hexpImpl, hlinImpl]
    calc ∏ w : InfinitePlace F, w (u : F) ^ w.mult ≤ ∏ w : InfinitePlace F, Real.exp (varLocalHeight u) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _) fun w _ => ?_
          refine pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) ?_ _
          rw [varLocalHeight, Real.exp_log (lt_max_of_lt_left one_pos)]
          exact (houseBound w _).trans (le_max_right _ _)
      _ = Real.exp (finrank ℚ F * varLocalHeight u) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : finrank ℚ F * A = finrank ℚ F * varLocalHeight u + Fintype.card Φ * (finrank ℚ F * b) := by
            rw [hAEqAdd]; ring
          linarith
  obtain ⟨t, ht, aevalInProof_80⟩ := hfinComp F I rangeFilter hI0 (fun w => Real.exp_pos _) hnorm (mixedEmbedding F (-(N : F)))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp ht
  set a : 𝓞 F := (N : 𝓞 F) + c * u
  have hw : ∀ w : InfinitePlace F, w (a : F) ≤ finrankExp F * rangeFilter w := by
    intro w
    have h := aevalInProof_80 w
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
    have e : (a : F) = -(-(N : F) - c • (u : F)) := by
      rw [Algebra.smul_def]
      change algebraMap (𝓞 F) F ((N : 𝓞 F) + c * u) =
        -(-(N : F) - algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F u)
      rw [map_add, map_mul, map_intCast]
      ring
    calc w (a : F) = w (-(N : F) - c • (u : F)) := by rw [e]; exact w.1.map_neg _
      _ ≤ _ := h
  obtain ⟨-, coeffFinsupp_4, -⟩ := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F
  have hμ : 0 < finrankExp F := by linarith
  have hB1 : 1 ≤ finrankExp F * Real.exp A := by
    have : 1 ≤ Real.exp A := Real.one_le_exp hA
    nlinarith
  have differentiableOnEqExp : Real.log (finrankExp F * Real.exp A) ≤ varLocalHeight u + Fintype.card Φ * b + Real.log (3 * finrankExp F) := by
    rw [Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (finrankExp F) ≤ Real.log (3 * finrankExp F) := Real.log_le_log hμ (by linarith)
    linarith
  have complexInProof_7 : ∀ w, rangeFilter w ≤ Real.exp A := fun w => Real.exp_le_exp.mpr (by linarith [hs w])
  refine ⟨c, ?_, fun f => ?_⟩
  · refine (logBound_21 hB1 (houseLeB fun w => ?_)).trans differentiableOnEqExp
    exact (hw w).trans (mul_le_mul_of_nonneg_left (complexInProof_7 w) hμ.le)
  · refine (logBound_21 hB1 (houseLeB fun w => ?_)).trans differentiableOnEqExp
    have e : ((a * y f : 𝓞 F) : F) = (a : F) * (y f : F) := by push_cast; ring
    rw [e, map_mul]
    have hy0 : 0 ≤ w (y f : F) := AbsoluteValue.nonneg _ _
    have hsfImpl : Real.posLog (w (y f : F)) ≤ s w :=
      Finset.single_le_sum (f := fun g => Real.posLog (w (y g : F))) (fun g _ => Real.posLog_nonneg)
        (Finset.mem_univ f)
    have h1 : rangeFilter w * w (y f : F) ≤ Real.exp A := by
      calc rangeFilter w * w (y f : F) ≤ Real.exp (A - Real.posLog (w (y f : F))) * Real.exp (Real.posLog (w (y f : F))) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (xLeExp_4 hy0) hy0 (Real.exp_pos _).le
        _ = Real.exp A := by rw [← Real.exp_add]; ring_nf
    calc w (a : F) * w (y f : F) ≤ finrankExp F * rangeFilter w * w (y f : F) :=
          mul_le_mul_of_nonneg_right (hw w) hy0
      _ = finrankExp F * (rangeFilter w * w (y f : F)) := by ring
      _ ≤ finrankExp F * Real.exp A := mul_le_mul_of_nonneg_left h1 hμ.le

end Arithmetic.Flat
