module

public import P.DiophantineApplications.ConsecutiveSquareValues.SquareValueTests
import P.DiophantineApplications.ConsecutiveSquareValues.RangeMemRange
import P.DiophantineApplications.ConsecutiveSquareValues.ValuationValuationLeOne
import P.DiophantineApplications.ConsecutiveSquareValues.HeightOneSpectrumPosLog
import P.DiophantineApplications.ConsecutiveSquareValues.HspanIdeal
import P.DiophantineApplications.ConsecutiveSquareValues.SeparableProdXSubCIffCastInjective
import P.DiophantineApplications.ConsecutiveSquareValues.FinrankModCast2
import P.DiophantineApplications.ConsecutiveSquareValues.FinrankModCast

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Module Polynomial AbcStatement Arithmetic.V.EffectiveForm

private theorem aevalNeZero_80 {F : Type} [Field F] [NumberField F] {p : ℤ[X]}
    {x : F} {J : ℕ} (hx : aeval x p = 0) (hp : ∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0) :
    aeval x (rangeInProof_14 J) ≠ 0 := by
  simp only [rangeInProof_14, map_prod, map_sub, aeval_X, map_natCast]
  refine Finset.prod_ne_zero_iff.mpr fun i hi h => hp i (Finset.mem_range.mp hi) ?_
  rw [sub_eq_zero] at h
  rw [h, aeval_def, eval₂_at_natCast, eq_intCast, Int.cast_eq_zero] at hx
  exact_mod_cast hx

private theorem infinitePlaceLeC {g J : ℕ} (hJImpl : J ≤ g) :
    ∑ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) * (g + 1) := by
  have hJ' : (J : ℝ) ≤ g := by exact_mod_cast hJImpl
  have htermImpl : ∀ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) + 1 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast (Finset.mem_range.mp hi).trans_le hJImpl
    have h₁ := Real.log_le_sub_one_of_pos (x := (i : ℝ) + 1) (by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
    linarith
  refine (Finset.sum_le_sum htermImpl).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr

private theorem addBound_587 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G g + g * (g + 1) ≤ G' g := by
  have h₀ : g ≤ G^[0] g := le_rfl
  have h₁ : G g ≤ G^[1] g := hG.1.powBoundInProof_4 h₀
  have h₂ : g * G g ≤ G^[2] g := hG.1.mulLeMax (hG.1.up h₀ (Nat.zero_le 1)) h₁
  have h₃ : G g + g * G g ≤ G^[3] g := hG.1.add_memInProof (hG.1.up h₁ (by norm_num)) h₂
  have h₄ : g * (g + 1) ≤ g * G g := Nat.mul_le_mul_left _ (hG.1.valuationStrictBound_2 g)
  exact hG.le (i := 3) (by omega) (by norm_num)

theorem finrankHcount : LiftRangeConditionCondition := by
  intro G G' hG isWeightedHomogeneous_33 g J F _ _ hd hJImpl p x D hD hdvd hx hp
  have hLogBound_36 := isWeightedHomogeneous_33 g (finrank ℚ F) J hd hJImpl F rfl x
    (aevalNeZero_80 hx fun i hi => (hp i hi).1)
  rw [(separableProdXSubCIffCastInjective J).2] at hLogBound_36
  have hcountImpl := SubmoduleConditionDetCondition.rangeMemRange heightOneSpectrumPosLog
    hspanIdeal_2 SubmoduleConditionDetCondition.valuationValuationLeOne F p x J D hD hdvd hx hp
  have hsum : ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2 ≤
      ∑ i ∈ Finset.range J, (ht x / 2 + (Real.log (i + 1) + Real.log 2) / 2) :=
    Finset.sum_le_sum fun i _ => by
      linarith [finrankModCast F x i, finrankModCast_2 F i]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hC : ((G g : ℕ) : ℝ) + g * (g + 1) ≤ G' g := by exact_mod_cast addBound_587 hG g
  have differentiableOnEqExp := infinitePlaceLeC (g := g) hJImpl
  linarith

end Corollaries.EffectiveNumberFieldBounds
