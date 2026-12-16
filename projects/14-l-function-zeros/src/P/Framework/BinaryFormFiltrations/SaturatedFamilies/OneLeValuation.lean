module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.LeISupIdemTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z z' : M.F} {R : ℕ}

theorem stepEqTop_5 (hz : IsIntegerStepWithin z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_unique (by rw [← hz.2.1]; exact z.anti (by exact_mod_cast hm))

theorem stepEqBot_7 (hz : IsIntegerStepWithin z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  eq_bot_iff.2 (by rw [← hz.2.2]; exact z.anti (by exact_mod_cast Int.add_one_le_iff.2 hm))

theorem ioiEqStep (hz : IsIntegerStepWithin z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    exact z.anti (Int.cast_le.2 (Int.le_ceil_iff.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])))
  · exact Set.mem_Ioi.2 (by push_cast; linarith [Int.ceil_lt_add_one a])

theorem subEqStep (hz : IsIntegerStepWithin z R) (m : ℤ) : z.rankMeasure {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have hs : z.step (m - 1 / 2) = z.step m := by
    rw [hz.1]; congr 2; exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, hs⟩
  have h0 : z.rankMeasure.real (Set.Ico ((m : ℝ) - 1 / 2) m) = 0 := by
    rw [← Set.Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      L2Filtration.rankMeasure_Ici_eq_val_step, L2Filtration.rankMeasure_Ici_eq_val_step, hs, sub_self]
  rw [measureReal_eq_zero_iff] at h0
  exact measure_mono_null (Set.singleton_subset_iff.2
    (show (m : ℝ) - 1 / 2 ∈ Set.Ico ((m : ℝ) - 1 / 2) m from ⟨le_rfl, by linarith⟩)) h0

private theorem xEqY_109 {x y c : M.Sub Unit} (hxy : x ≤ y) (hx : IsCompl x c) (hy : IsCompl y c) : x = y := by
  have v := RealValuedLattice.val_sup_add_val_inf x c
  have w := RealValuedLattice.val_sup_add_val_inf y c
  rw [hx.sup_eq_top, hx.inf_eq_bot] at v
  rw [hy.sup_eq_top, hy.inf_eq_bot] at w
  exact hxy.eq_of_not_lt fun hlt => (RealValuedLattice.strict hlt).ne (by linarith)

variable (h : L2Filtration.IsOpposite z z') (hz : IsIntegerStepWithin z R)
include h hz

theorem isComplStep (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) := by
  rw [← ioiEqStep hz a]; exact h.symm.isComplMemIoi a

theorem isComplStep_3 (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := isComplStep h hz ((1 - m : ℤ) : ℝ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

theorem ceilIntCastAnti : IsIntegerStepWithin z' R := by
  refine ⟨fun a => (xEqY_109 (z'.anti (Int.le_ceil a))
    (by simpa using isComplStep h hz (⌈a⌉ : ℤ)) (isComplStep h hz a)).symm, ?_, ?_⟩
  · simpa [hz.2.2] using (isComplStep_3 h hz (R + 1)).sup_eq_top
  · simpa [hz.2.1, add_comm] using (isComplStep_3 h hz (-R)).inf_eq_bot

omit h hz in
structure SubalgebraEndTopIntIdemData (z z' : M.F) (R : ℕ) (e : ℤ → M.toSubmoduleSystem.subalgebraEnd) : Prop where
  topInProof : L2Filtration.IsOpposite z z'
  int : IsIntegerStepWithin z R
  idem : ∀ m, e m * e m = e m
  evalDistinct : ∀ m : ℤ, subInProof_3 (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, subInProof_3 (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem existsIdemEvalDistinct : ∃ e, SubalgebraEndTopIntIdemData z z' R e := by
  choose e he using fun m : ℤ => SubmoduleSystem.mulEqSub (isComplStep_3 h hz m)
  exact ⟨e, h, hz, fun m => (he m).1, fun m => (he m).2.1, fun m => (he m).2.2⟩

omit h hz
def oneLeValuation (e : ℤ → M.toSubmoduleSystem.subalgebraEnd) (m : ℤ) : M.toSubmoduleSystem.subalgebraEnd := e m - e (m + 1)

private theorem iccEqAdd_4 (e : ℤ → M.toSubmoduleSystem.subalgebraEnd) (a : ℤ) :
    ∀ n : ℕ, ∑ m ∈ Finset.Icc a (a + n), oneLeValuation e m = e a - e (a + n + 1)
  | 0 => by simp [oneLeValuation]
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp), iccEqAdd_4 e a n, oneLeValuation]
    abel

namespace SubalgebraEndTopIntIdemData
variable {e : ℤ → M.toSubmoduleSystem.subalgebraEnd} (c : SubalgebraEndTopIntIdemData z z' R e)
include c

theorem mulEqSub_2 (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem topEqStep (m : ℤ) : subInProof_3 (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem mulIdentity_260 {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (SubmoduleSystem.Sub.subIffMul (c.idem l)).1 (by rw [c.evalDistinct, c.evalDistinct]; exact z.anti (Int.cast_le.2 hl))

theorem mulIdentity_627 {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have H := (SubmoduleSystem.Sub.subIffMul (f := 1 - e l) (c.mulEqSub_2 m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  calc _ = (1 - e m) * (1 - e l) - (1 - e m - e l) := by noncomm_ring
    _ = e m := by rw [H]; abel

theorem aEqZero {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  SubmoduleSystem.Sub.subIff_8.1 (by rw [c.evalDistinct]; exact stepEqBot_7 c.int hm)

theorem cEqOne {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (SubmoduleSystem.Sub.subIff_8.1
    (by rw [c.ker]; exact stepEqBot_7 (ceilIntCastAnti c.topInProof c.int) (by omega)))).symm

theorem mulIdentity_273 {l m : ℤ} (hl : l ≤ m) : e l * oneLeValuation e m = oneLeValuation e m := by
  rw [oneLeValuation, mul_sub, c.mulIdentity_260 hl, c.mulIdentity_260 (by omega : l ≤ m + 1)]

theorem mulEqZero_30 {l m : ℤ} (hl : m < l) : e l * oneLeValuation e m = 0 := by
  rw [oneLeValuation, mul_sub, c.mulIdentity_627 hl.le, c.mulIdentity_627 (by omega : m + 1 ≤ l), sub_self]

theorem mulIdentity_814 {l m : ℤ} (hl : l ≤ m) : oneLeValuation e m * e l = oneLeValuation e m := by
  rw [oneLeValuation, sub_mul, c.mulIdentity_627 hl, c.mulIdentity_627 (by omega : l ≤ m + 1)]

theorem mulEqZero_41 {l m : ℤ} (hl : m < l) : oneLeValuation e m * e l = 0 := by
  rw [oneLeValuation, sub_mul, c.mulIdentity_260 hl.le, c.mulIdentity_260 (by omega : m + 1 ≤ l), sub_self]

theorem mulIdentity_187 (m : ℤ) : oneLeValuation e m * oneLeValuation e m = oneLeValuation e m := by
  nth_rw 1 [oneLeValuation]
  rw [sub_mul, c.mulIdentity_273 le_rfl, c.mulEqZero_30 (lt_add_one m), sub_zero]

theorem mulEqZero_12 {l m : ℤ} (hl : l ≠ m) : oneLeValuation e l * oneLeValuation e m = 0 := by
  rw [oneLeValuation, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.mulIdentity_273 hl.le, c.mulIdentity_273 (by omega), sub_self]
  · rw [c.mulEqZero_30 hl, c.mulEqZero_30 (by omega), sub_zero]

theorem iccEqOne : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, oneLeValuation e m = 1 := by
  have := iccEqAdd_4 e (-R) (2 * R)
  rw [show -(R : ℤ) + ((2 * R : ℕ) : ℤ) = R by push_cast; ring] at this
  rw [this, c.cEqOne le_rfl, c.aEqZero (by omega), sub_zero]

theorem topEqStep_2 (m : ℤ) : subInProof_3 (oneLeValuation e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have h1 : oneLeValuation e m = e m * (1 - e (m + 1)) := by
    rw [oneLeValuation, mul_sub, mul_one, c.mulIdentity_260 (by omega)]
  rw [← c.evalDistinct m, ← c.topEqStep m, SubmoduleSystem.Sub.subIdentity_51 (c.idem m) (c.mulEqSub_2 (m + 1)) ?_, ← h1]
  rw [mul_sub, sub_mul, mul_one, one_mul, c.mulIdentity_260 (by omega : m ≤ m + 1), c.mulIdentity_627 (by omega : m ≤ m + 1)]

theorem subBound_50 {f : M.toSubmoduleSystem.subalgebraEnd} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → oneLeValuation e i * f = 0) :
    subInProof_3 f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (subInProof_3 (oneLeValuation e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.iccEqOne, Finset.sum_mul]
  refine SubmoduleSystem.Sub.sumLeB fun i _ => ?_
  by_cases hp : p i
  · exact le_iSup₂_of_le i hp (SubmoduleSystem.Sub.subBound_9 _ _)
  · rw [hf i hp, SubmoduleSystem.Sub.botIdentity]; exact bot_le

theorem stepEqSub_3 (m : ℤ) : z.step m = ⨆ i ≥ m, (subInProof_3 (oneLeValuation e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.evalDistinct m]; exact c.subBound_50 fun i hi => c.mulEqZero_41 (not_le.1 hi)
  · rw [c.topEqStep_2]; exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem stepEqSub_2 (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (subInProof_3 (oneLeValuation e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.topEqStep m]
    exact c.subBound_50 fun i hi => by rw [mul_sub, mul_one, c.mulIdentity_814 (by omega), sub_self]
  · rw [c.topEqStep_2]; exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem iffTopSubIff (S : M.Sub Unit) : L2Filtration.PairingsCancelAt z z' S ↔ ∀ m, S.subInProof_3 (e m) ≤ S := by
  have h' := ceilIntCastAnti c.topInProof c.int
  have key : ∀ m : ℤ, S.subInProof_3 (e m) ≤ S ↔ S = S ⊓ z.step m ⊔ S ⊓ z'.step (1 - m : ℤ) := fun m => by
    rw [SubmoduleSystem.subIff_10 (c.idem m), c.evalDistinct, c.ker]
  simp only [key, c.topInProof.sEqStep_2]
  refine ⟨fun H m => ?_, fun H a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · obtain ⟨h0, hs⟩ := subEqStep c.int m
    have := H _ h0
    rwa [hs, h'.1, show ⌈-((m : ℝ) - 1 / 2)⌉ = 1 - m from
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩] at this
  · have := (H (1 - ⌈-a⌉)).le
    rw [sub_sub_cancel, ← h'.1] at this
    exact this.trans (sup_le_sup_right (inf_le_inf_left _
      (z.anti (by push_cast; linarith [Int.ceil_lt_add_one (-a)]))) _)

theorem sEqStep_2 (S : M.Sub Unit) : L2Filtration.PairingsCancelAt z z' S ↔ ∀ m, S.subInProof_3 (oneLeValuation e m) ≤ S := by
  rw [c.iffTopSubIff]
  refine ⟨fun H m => (SubmoduleSystem.Sub.sBound_3 (e m) (e (m + 1)) S).trans (sup_le (H m) (H (m + 1))), fun H m => ?_⟩
  rw [← mul_one (e m), ← c.iccEqOne, Finset.mul_sum]
  refine SubmoduleSystem.Sub.sumLeB fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.mulIdentity_273 hi]; exact H i
  · rw [c.mulEqZero_30 hi, SubmoduleSystem.Sub.botIdentity]; exact bot_le
end SubalgebraEndTopIntIdemData

end BinaryForms.LeISupIdemTheory
end ArithmeticProofFramework
