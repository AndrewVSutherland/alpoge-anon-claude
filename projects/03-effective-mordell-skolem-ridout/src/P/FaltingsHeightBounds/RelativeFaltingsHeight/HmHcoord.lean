module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Module

private lemma eRealIdentity_6 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma eRealIdentity_12 {n : ℝ} (hn : 0 ≤ n) (a : ℝ) (x : EReal) :
    (n : EReal) * -(x + (a : EReal)) = -((n : EReal) * x + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp
  induction x using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.neg_bot, EReal.coe_mul_bot_of_pos hn, EReal.bot_add, EReal.neg_bot,
      EReal.coe_mul_top_of_pos hn]
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn,
      EReal.coe_mul_top_of_pos hn, EReal.top_add_coe, EReal.neg_top]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring

variable {g : ℕ}

private lemma eRealEqLog {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : TopFormModel K E g) (hm : m.Regular) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.eNNReal s).toReal : ℝ) : EReal) := by
  rw [eRealIdentity_6]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

public theorem hmHcoord : ArithmeticAbelianHeightsCondition_238 := by
  intro isIntegralInProof_181 hGlobal supportRenameOfInjective g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hcoord hcoeff hExpBound_8
  have hfin : m'.eReal_4 = ((finrank K L : ℝ) : EReal) * m.eReal_4 :=
    hGlobal K L m.eReal_2 m'.eReal_2 fun w w' hw =>
      isIntegralInProof_181 g K L E E' φ hφ hE m m' hm hm' hcoord hcoeff w w' hw
  have hLogIdentity_316 : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.eNNReal s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.eNNReal s).toReal := by
    simp_rw [hExpBound_8]
    exact supportRenameOfInjective K L fun t => 1 / 2 * Real.log (m.eNNReal t).toReal
  unfold TopFormModel.eReal
  rw [eRealEqLog m hm, eRealEqLog m' hm', hLogIdentity_316, hfin,
    eRealIdentity_12 (Nat.cast_nonneg _)]

end Arithmetic.AbelianHeights
