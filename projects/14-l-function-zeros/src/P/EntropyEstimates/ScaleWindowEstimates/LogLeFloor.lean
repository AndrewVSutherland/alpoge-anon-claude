module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IocDisjointIocIndicatorUnionOfTheory

open ZeroFreeHalfPlane

def logLeFloor (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) : TendstoFinsetSumCondition where
  β := β
  η := Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊
  K := ⌊T⌋₊
  hValuePos := hβ
  hValuePos_2 := by
    have hT0Impl : 0 < T := by linarith
    have hfl : (0 : ℝ) < ⌊T⌋₊ := by
      have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    refine div_pos (Real.log_pos ?_) hfl
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ hT0Impl]; linarith
    linarith
  hLe_3 := by
    have hT0Impl : 0 < T := by linarith
    have hfl : (100 : ℝ) ≤ ⌊T⌋₊ := by
      have : (100 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    have h4 : 0 ≤ 2 / T := by positivity
    have hx : 0 < 2 * (1 - 2 / T) := by
      have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ hT0Impl]; linarith
      linarith
    have hl := Real.log_le_sub_one_of_pos hx
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem expEqMul (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) :
    Real.exp ((logLeFloor β T hβ hT).K * (logLeFloor β T hβ hT).η) = 2 * (1 - 2 / T) := by
  have hT0Impl : 0 < T := by linarith
  have hfl : (0 : ℝ) < ⌊T⌋₊ := by
    have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hx : 0 < 2 * (1 - 2 / T) := by
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ hT0Impl]; linarith
    linarith
  show Real.exp ((⌊T⌋₊ : ℝ) * (Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊)) = _
  rw [mul_div_cancel₀ _ hfl.ne', Real.exp_log hx]

theorem iocIdentity_26 (g : TendstoFinsetSumCondition) (n : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range n, (g.tendstoGtElimDistinct j).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc g.β (g.β * Real.exp (n * g.η))).indicator (fun _ => (1 : ℝ≥0)) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hη := g.hValuePos_2
    have hb : g.β ≤ g.β * Real.exp (n * g.η) :=
      le_mul_of_one_le_right g.hValuePos.le (Real.one_le_exp (by positivity))
    have hc : g.β * Real.exp (n * g.η) ≤ g.β * Real.exp (((n : ℝ) + 1) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le))
        g.hValuePos.le
    have hd : Disjoint (Set.Ioc g.β (g.β * Real.exp (n * g.η)))
        (Set.Ioc (g.β * Real.exp (n * g.η)) (g.β * Real.exp (((n : ℝ) + 1) * g.η))) :=
      Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    push_cast
    rw [← Set.Ioc_union_Ioc_eq_Ioc hb hc, Set.indicator_union_of_disjoint hd]
    rfl

theorem iocIdentity_14 (g : TendstoFinsetSumCondition) :
    (fun μ => ∑ j ∈ Finset.range g.K, (g.tendstoGtElimDistinct j).indicator (1 : ℝ → ℝ≥0) μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0) :=
  funext fun μ => iocIdentity_26 g g.K μ

theorem measurableConditionGt_10 (n : ℕ) (a b : ℝ) :
    MeasurableCondition n (ZeroFreeHalfPlane.Cone.coneInProof_2 n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [ZeroFreeHalfPlane.Cone.coneInProof_2]
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · simp only [ZeroFreeHalfPlane.Cone.coneInProof_2]
    split_ifs
    · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
    · simp
  · simp only [ZeroFreeHalfPlane.Cone.coneInProof_2]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le _ | (exfalso; omega) | simp
  · simp only [ZeroFreeHalfPlane.Cone.coneInProof_2]
    rw [if_neg (by omega)]

theorem coneLeOne (n : ℕ) (a b : ℝ) (m : ℕ) (μ : ℝ) :
    ZeroFreeHalfPlane.Cone.coneInProof_2 n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0)) m μ ≤ 1 := by
  simp only [ZeroFreeHalfPlane.Cone.coneInProof_2]
  split_ifs
  · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
  · simp

theorem coneGt (g : TendstoFinsetSumCondition) (n : ℕ) :
    g.LamCondition (ZeroFreeHalfPlane.Cone.coneInProof_2 n ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0))) := by
  have hη := g.hValuePos_2
  have key : ∀ i < g.K, ∀ ν ∈ g.tendstoGtElimDistinct i,
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ≥0)) ν = 1 := by
    intro i hi ν hν
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hν
    apply Set.indicator_of_mem
    have hILeK : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    constructor
    · exact lt_of_le_of_lt (le_mul_of_one_le_right g.hValuePos.le (Real.one_le_exp (by positivity))) hν.1
    · exact hν.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hILeK hη.le)) g.hValuePos.le)
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [ZeroFreeHalfPlane.Cone.coneInProof_2]
    split_ifs
    · rw [key i hi μ hμ, key i hi μ' hμ']
    · rfl
  · simp only [ZeroFreeHalfPlane.Cone.coneInProof_2]
    split_ifs
    · rw [← iocIdentity_26 g g.K μ]
      exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi)) _
    · rfl

end ArtinLSeries.Filter.IocDisjointIocIndicatorUnionOfTheory
