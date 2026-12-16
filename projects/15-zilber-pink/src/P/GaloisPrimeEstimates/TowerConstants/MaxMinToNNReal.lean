module
public import P.GaloisPrimeEstimates.TowerConstants.MeasurableNNRealHbase
public import P.GaloisPrimeEstimates.ExponentialGrids.MaxMin

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

def maxMinToNNReal (η : ℝ) : ℝ → ℝ≥0 := fun x => (maxMin_3 η x).toNNReal

namespace AbsMaxSubMaxLeMaxAbsMinSubMinLeMaxTheory

theorem maxMinNonneg_3 {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ maxMin_3 η x := by
  unfold maxMin_3
  exact div_nonneg (le_max_left _ _) hη.le

theorem maxMinBound_3 {η : ℝ} (hη : 0 < η) (x : ℝ) : maxMin_3 η x ≤ 1 / 2 := by
  unfold maxMin_3
  rw [div_le_iff₀ hη]
  have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ η / 2 := by
    rcases le_total x 1 with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have h2 : max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) ≤ η / 2 := max_le (by linarith) h1
  linarith

theorem xMemIoo {η x : ℝ} (hη : 0 < η) (h : 0 < maxMin_3 η x) :
    x ∈ Set.Ioo (1 - η / 4) (1 + η / 2) := by
  unfold maxMin_3 at h
  have hm : 0 < min (1 + η / 2 - x) (2 * x - 2 + η / 2) := by
    by_contra hc
    push_neg at hc
    rw [max_eq_left hc, zero_div] at h
    exact lt_irrefl _ h
  have ha := lt_of_lt_of_le hm (min_le_left _ _)
  have hb := lt_of_lt_of_le hm (min_le_right _ _)
  constructor <;> linarith

theorem maxMinBound_4 {η x : ℝ} (hη : 0 < η) (hx : x ∈ Set.Icc (1 - η / 8) (1 + η / 8)) :
    1 / 4 ≤ maxMin_3 η x := by
  obtain ⟨h1, h2⟩ := hx
  unfold maxMin_3
  rw [le_div_iff₀ hη]
  have h3 : η / 4 ≤ min (1 + η / 2 - x) (2 * x - 2 + η / 2) := le_min (by linarith) (by linarith)
  have h4 := h3.trans (le_max_right 0 _)
  linarith

theorem maxMinLeMul {η : ℝ} (hη : 0 < η) (x y : ℝ) : |maxMin_3 η x - maxMin_3 η y| ≤ 2 / η * |x - y| := by
  unfold maxMin_3
  rw [← sub_div, abs_div, abs_of_pos hη, div_le_iff₀ hη]
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0
    (min (1 + η / 2 - y) (2 * y - 2 + η / 2))
  have h2 := abs_min_sub_min_le_max (1 + η / 2 - x) (2 * x - 2 + η / 2) (1 + η / 2 - y) (2 * y - 2 + η / 2)
  have e1 : |1 + η / 2 - x - (1 + η / 2 - y)| = |x - y| := by
    rw [show 1 + η / 2 - x - (1 + η / 2 - y) = -(x - y) by ring, abs_neg]
  have e2 : |2 * x - 2 + η / 2 - (2 * y - 2 + η / 2)| = 2 * |x - y| := by
    rw [show 2 * x - 2 + η / 2 - (2 * y - 2 + η / 2) = 2 * (x - y) by ring, abs_mul, abs_two]
  rw [sub_self, abs_zero] at h1
  rw [e1, e2] at h2
  have h3 : max |x - y| (2 * |x - y|) = 2 * |x - y| := max_eq_right (by linarith [abs_nonneg (x - y)])
  rw [h3] at h2
  have h4 : max 0 |min (1 + η / 2 - x) (2 * x - 2 + η / 2) - min (1 + η / 2 - y) (2 * y - 2 + η / 2)| ≤
      2 * |x - y| := max_le (by positivity) h2
  have h5 : 2 / η * |x - y| * η = 2 * |x - y| := by field_simp
  linarith [h1.trans h4]

theorem measurableNNRealEqMax (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (measurableNNReal k f μ : ℝ) = max ((f μ : ℝ) - max μ 0 / k) ((f μ : ℝ) / 2) := by
  unfold measurableNNReal
  simp only [NNReal.coe_max, NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast,
    NNReal.coe_ofNat]
  have h0 : (0 : ℝ) ≤ (f μ : ℝ) / 2 := by positivity
  rcases le_total ((f μ : ℝ) - max μ 0 / k) 0 with h | h
  · rw [max_eq_right h, max_eq_right h0, max_eq_right (h.trans h0)]
  · rw [max_eq_left h]

theorem measurableNNRealBound_2 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (measurableNNReal k f μ : ℝ) ≤ f μ := by
  rw [measurableNNRealEqMax]
  have h1 : 0 ≤ max μ 0 / k := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ f μ := NNReal.coe_nonneg _
  exact max_le (by linarith) (by linarith)

theorem maxLeMeasurableNNReal_2 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (f μ : ℝ) - max μ 0 / k ≤ measurableNNReal k f μ := by
  rw [measurableNNRealEqMax]
  exact le_max_left _ _

theorem measurableNNRealAbsMaxSubMaxLeMax (k : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) (x y : ℝ) :
    |(measurableNNReal k f x : ℝ) - measurableNNReal k f y| ≤ (C + 1 / k) * |x - y| := by
  rw [measurableNNRealEqMax, measurableNNRealEqMax]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have hk : |max x 0 / k - max y 0 / k| ≤ 1 / k * |x - y| := by
      rw [← sub_div, abs_div, Nat.abs_cast, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y 0) (Nat.cast_nonneg k)
    calc |(f x : ℝ) - max x 0 / k - ((f y : ℝ) - max y 0 / k)|
        = |((f x : ℝ) - f y) - (max x 0 / k - max y 0 / k)| := by congr 1; ring
      _ ≤ |(f x : ℝ) - f y| + |max x 0 / k - max y 0 / k| := abs_sub _ _
      _ ≤ C * |x - y| + 1 / k * |x - y| := add_le_add (hf x y) hk
      _ = (C + 1 / k) * |x - y| := by ring
  · rw [← sub_div, abs_div, abs_two]
    have h1 := hf x y
    have h2 : (0 : ℝ) ≤ 1 / k := div_nonneg zero_le_one (Nat.cast_nonneg k)
    have h3 := abs_nonneg (x - y)
    nlinarith

theorem measurableInProof_2 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (measurableNNReal k f) := by
  unfold measurableNNReal
  fun_prop

theorem measurableMeasurableNNReal (k n : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    Measurable ((measurableNNReal k)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurableInProof_2 k ih

theorem measurableNNRealBound (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : ((measurableNNReal k)^[n] f μ : ℝ) ≤ f μ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact (measurableNNRealBound_2 k _ μ).trans ih

theorem maxLeMeasurableNNReal (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f μ : ℝ) - n * (max μ 0 / k) ≤ (measurableNNReal k)^[n] f μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := maxLeMeasurableNNReal_2 k ((measurableNNReal k)^[n] f) μ
    have h2 : (((n + 1 : ℕ) : ℝ)) * (max μ 0 / k) = n * (max μ 0 / k) + max μ 0 / k := by push_cast; ring
    rw [h2]
    linarith

theorem measurableNNRealLeAdd (k n : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) :
    ∀ x y : ℝ, |((measurableNNReal k)^[n] f x : ℝ) - (measurableNNReal k)^[n] f y| ≤ (C + n * (1 / k)) * |x - y| := by
  induction n with
  | zero => intro x y; simpa using hf x y
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply']
    have hC' : 0 ≤ C + n * (1 / k) := by positivity
    have h1 := measurableNNRealAbsMaxSubMaxLeMax k hC' ih x y
    have h2 : C + ((n + 1 : ℕ) : ℝ) * (1 / k) = C + n * (1 / k) + 1 / k := by push_cast; ring
    rw [h2]
    exact h1

theorem maxMinIdentity_4 {η : ℝ} (hη : 0 < η) (x : ℝ) : (maxMinToNNReal η x : ℝ) = maxMin_3 η x :=
  Real.coe_toNNReal _ (maxMinNonneg_3 hη x)

end AbsMaxSubMaxLeMaxAbsMinSubMinLeMaxTheory

open AbsMaxSubMaxLeMaxAbsMinSubMinLeMaxTheory

theorem measurableInProof_5 (η : ℝ) : Measurable (maxMinToNNReal η) := by
  have h : Continuous fun x : ℝ => maxMin_3 η x := by
    unfold maxMin_3
    fun_prop
  exact h.measurable.real_toNNReal


theorem oneBound_34 {η : ℝ} (hη : 0 < η) (x : ℝ) : maxMinToNNReal η x ≤ 1 := by
  have h : (maxMinToNNReal η x : ℝ) ≤ 1 := by rw [maxMinIdentity_4 hη]; linarith [maxMinBound_3 hη x]
  exact_mod_cast h

theorem xBound_5 {η : ℝ} (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (x : ℝ) (hx : 0 ≤ x) :
    (maxMinToNNReal η x : ℝ) ≤ x := by
  rw [maxMinIdentity_4 hη]
  rcases le_or_gt (1 / 2) x with h | h
  · exact (maxMinBound_3 hη x).trans h
  · have h0 : maxMin_3 η x = 0 := by
      unfold maxMin_3
      have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [max_eq_left h1, zero_div]
    rw [h0]
    exact hx

theorem xMemIcc {η l : ℝ} (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hl : 2 ≤ l) (x : ℝ)
    (hx : maxMinToNNReal η x ≠ 0) : x ∈ Set.Icc (1 / l) 2 := by
  have hpos : 0 < maxMin_3 η x := by
    by_contra hle
    push_neg at hle
    exact hx (Real.toNNReal_eq_zero.mpr hle)
  obtain ⟨h1, h2⟩ := xMemIoo hη hpos
  have hx1 : 1 / 2 ≤ x := by linarith
  constructor
  · rw [div_le_iff₀ (by linarith)]
    calc (1 : ℝ) = 1 / 2 * 2 := by norm_num
      _ ≤ x * l := mul_le_mul hx1 hl (by norm_num) (by linarith)
  · linarith

theorem measurableInProof_9 (η L : ℝ) : Measurable (measurableNNRealHbase L (maxMinToNNReal η)) :=
  measurableMeasurableNNReal _ _ (measurableInProof_5 η)

theorem unfoldCeilPosGt {η L : ℝ} (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hL : 1 ≤ L) :
    ContDiffTsupportCondition η fun x => (measurableNNRealHbase L (maxMinToNNReal η) x : ℝ) := by
  have hlen : 0 < negOneSmul L := by
    unfold negOneSmul
    exact Nat.ceil_pos.mpr (by linarith)
  have infinitePlaceInProof_41 : (negOneSmul L : ℝ) * (1 / (hbaseInProof L : ℝ)) = 1 / 20 := by
    unfold hbaseInProof
    have h : (negOneSmul L : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
    push_cast
    field_simp
  have hle : ∀ x, (measurableNNRealHbase L (maxMinToNNReal η) x : ℝ) ≤ maxMin_3 η x := fun x => by
    have h := measurableNNRealBound (hbaseInProof L) (negOneSmul L) (maxMinToNNReal η) x
    rw [maxMinIdentity_4 hη] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply xMemIoo hη
    rcases (maxMinNonneg_3 hη x).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx
      exact le_antisymm ((hle x).trans h.symm.le) (NNReal.coe_nonneg _)
  · intro x
    exact NNReal.coe_nonneg _
  · intro x
    exact (hle x).trans (maxMinBound_3 hη x)
  · intro x y
    have h := measurableNNRealLeAdd (hbaseInProof L) (negOneSmul L) (f := maxMinToNNReal η) (C := 2 / η)
      (by positivity) (fun x y => by rw [maxMinIdentity_4 hη, maxMinIdentity_4 hη]; exact maxMinLeMul hη x y) x y
    rw [infinitePlaceInProof_41] at h
    show |(measurableNNRealHbase L (maxMinToNNReal η) x : ℝ) - measurableNNRealHbase L (maxMinToNNReal η) y| ≤ (2 / η + 1) * |x - y|
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro x hx
    have h := maxLeMeasurableNNReal (hbaseInProof L) (negOneSmul L) (maxMinToNNReal η) x
    rw [maxMinIdentity_4 hη] at h
    have hq := maxMinBound_4 hη hx
    obtain ⟨hx1, hx2⟩ := hx
    have hm : max x 0 = x := max_eq_left (by linarith)
    have he : (negOneSmul L : ℝ) * (max x 0 / hbaseInProof L) = x / 20 := by
      rw [hm, show (negOneSmul L : ℝ) * (x / hbaseInProof L) = x * ((negOneSmul L : ℝ) * (1 / hbaseInProof L)) by ring,
        infinitePlaceInProof_41]
      ring
    rw [he] at h
    show 1 / 8 ≤ (measurableNNRealHbase L (maxMinToNNReal η) x : ℝ)
    have h' : maxMin_3 η x - x / 20 ≤ (measurableNNRealHbase L (maxMinToNNReal η) x : ℝ) := h
    linarith

end ZeroFreeHalfPlane
