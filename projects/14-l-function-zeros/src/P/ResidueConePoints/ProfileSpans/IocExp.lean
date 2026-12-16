module

public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueConePoints.ProfileSpans.LabSpanRange

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IndicatorLeSelfExistsPropTheory

open ZeroFreeHalfPlane

def iocExp_4 (g : TendstoFinsetSumCondition) (lo hi : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp ((lo : ℝ) * g.η)) (g.β * Real.exp ((hi : ℝ) * g.η))

theorem iocExpIff {g : TendstoFinsetSumCondition} {lo hi i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) :
    μ ∈ iocExp_4 g lo hi ↔ lo ≤ i ∧ i < hi := by
  unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at hμ
  unfold iocExp_4
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  constructor
  · rintro ⟨h3, h4⟩
    constructor
    · by_contra hc
      have hc' : ((i : ℝ) + 1) ≤ lo := by exact_mod_cast (by omega : i + 1 ≤ lo)
      have : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((lo : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
    · by_contra hc
      have hc' : (hi : ℝ) ≤ i := by exact_mod_cast (by omega : hi ≤ i)
      have : Real.exp ((hi : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have hl : (lo : ℝ) ≤ i := by exact_mod_cast hlo
    have hh : (i : ℝ) + 1 ≤ hi := by exact_mod_cast (by omega : i + 1 ≤ hi)
    have e1 : Real.exp ((lo : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hη.le)
    have e2 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((hi : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hh hη.le)
    constructor <;> nlinarith

theorem iocExpSubsetIco (g : TendstoFinsetSumCondition) (lo L : ℕ) :
    iocExp_4 g lo (lo + L) ⊆ ⋃ k ∈ Finset.Ico lo (lo + L), g.tendstoGtElimDistinct k := by
  induction L with
  | zero =>
    intro μ hμ
    unfold iocExp_4 at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Nat.add_zero] at h2
    linarith
  | succ L ih =>
    intro μ hμ
    unfold iocExp_4 at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico]
    by_cases hPowEqPowLtPowLeft_3 : μ ≤ g.β * Real.exp (((lo + L : ℕ) : ℝ) * g.η)
    · have := ih ⟨h1, hPowEqPowLtPowLeft_3⟩
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact ⟨k, ⟨hk.1, by omega⟩, hk'⟩
    · refine ⟨lo + L, ⟨by omega, by omega⟩, ?_⟩
      unfold TendstoFinsetSumCondition.tendstoGtElimDistinct
      refine ⟨lt_of_not_ge hPowEqPowLtPowLeft_3, ?_⟩
      have : ((lo + (L + 1) : ℕ) : ℝ) = ((lo + L : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this] at h2
      exact h2

theorem measurableSetIocExp_2 (g : TendstoFinsetSumCondition) (lo hi : ℕ) : MeasurableSet (iocExp_4 g lo hi) := measurableSet_Ioc

theorem measurableConditionGt {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    MeasurableCondition m (Cone.coneInProof_2 m (I.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Cone.coneInProof_2
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold Cone.coneInProof_2
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
    · exact zero_le_one
  · unfold Cone.coneInProof_2
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · unfold Cone.coneInProof_2
    rw [if_neg (by omega)]

theorem coneLeOne_2 (I : Set ℝ) (m : ℕ) : ∀ j μ, Cone.coneInProof_2 m (I.indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
  intro j μ
  unfold Cone.coneInProof_2
  split_ifs
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
  · exact zero_le_one

theorem coneGt_7 (g : TendstoFinsetSumCondition) (m lo hi : ℕ) (hlh : lo ≤ hi) (hK : hi ≤ g.K) :
    g.LamCondition (Cone.coneInProof_2 m ((iocExp_4 g lo hi).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold Cone.coneInProof_2
    split_ifs
    · by_cases h : lo ≤ i ∧ i < hi
      · rw [Set.indicator_of_mem ((iocExpIff hμ).2 h), Set.indicator_of_mem ((iocExpIff hμ').2 h)]
      · rw [Set.indicator_of_notMem (fun h' => h ((iocExpIff hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((iocExpIff hμ').1 h'))]
    · rfl
  · unfold Cone.coneInProof_2
    split_ifs
    · apply Set.indicator_of_notMem
      intro hinImpl
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hlh
      have := iocExpSubsetIco g lo L hinImpl
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact hμ k (by omega) hk'
    · rfl

end ArtinLSeries.Filter.IndicatorLeSelfExistsPropTheory
