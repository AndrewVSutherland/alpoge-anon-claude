module
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Module

private lemma eRealIdentity_7 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma eRealBound_3 {n : ℝ} (hn : 0 ≤ n) (a : ℝ) {x y : EReal}
    (h : y ≤ (n : EReal) * x) :
    (n : EReal) * -(x + (a : EReal)) ≤ -(y + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [EReal.coe_zero, zero_mul] at h ⊢
    simpa using EReal.neg_le_neg_iff.2 h
  induction x using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hn, le_bot_iff] at h
    rw [h, EReal.bot_add, EReal.neg_bot]
    exact le_top
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn]
    exact bot_le
  | coe x =>
    induction y using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.neg_bot]; exact le_top
    | top =>
      rw [← EReal.coe_mul] at h
      exact absurd h (not_le.2 (EReal.coe_lt_top _))
    | coe y =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      nlinarith

variable {g : ℕ}

private lemma eRealEqLog_2 {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : TopFormModel K E g) (hm : m.Regular) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.eNNReal s).toReal : ℝ) : EReal) := by
  rw [eRealIdentity_7]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

private lemma regularInProof_2 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : TopFormModel K E g)
    (m' : TopFormModel L E' g) (hm : m.Regular)
    (hExpBound_8 : ∀ s : L →+* ℂ, m'.eNNReal s = m.eNNReal (s.comp (algebraMap K L))) :
    m'.Regular := fun s => by
  rw [hExpBound_8]
  exact hm _

private lemma finrankLeEReal {K L E E' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']
    (hsum : NumberFieldAlgebraMapCondition_3) (m : TopFormModel K E g) (m' : TopFormModel L E' g)
    (hm : m.Regular)
    (hExpBound_8 : ∀ s : L →+* ℂ, m'.eNNReal s = m.eNNReal (s.comp (algebraMap K L)))
    (hF : m'.eReal_4 ≤ ((finrank K L : ℝ) : EReal) * m.eReal_4) :
    ((finrank K L : ℝ) : EReal) * m.eReal ≤ m'.eReal := by
  have hm' := regularInProof_2 m m' hm hExpBound_8
  unfold TopFormModel.eReal
  rw [eRealEqLog_2 m hm, eRealEqLog_2 m' hm']
  have hA : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.eNNReal s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.eNNReal s).toReal := by
    simp_rw [hExpBound_8]
    exact hsum K L fun t => 1 / 2 * Real.log (m.eNNReal t).toReal
  rw [hA]
  exact eRealBound_3 (Nat.cast_nonneg _) _ hF

public theorem hcoordHcoeff_3 : ArithmeticAbelianHeightsCondition_208 := by
  intro hBaseChangeIdentity_3 hsum hfin g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m hm
  obtain ⟨m', hcoord, hcoeff, hExpBound_8⟩ := hBaseChangeIdentity_3 g K L E E' φ hφ m
  have hm' := regularInProof_2 m m' hm hExpBound_8
  exact ⟨m', hm', finrankLeEReal hsum m m' hm hExpBound_8
    (hfin g K L E E' φ hφ hE m m' hm hm' hcoord hcoeff)⟩

end Arithmetic.AbelianHeights
