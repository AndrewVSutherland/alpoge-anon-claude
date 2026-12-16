module
public import P.GaloisPrimeEstimates.DepthProfiles.LogBound
public import P.GaloisPrimeEstimates.DepthProfiles.IocLeLog
public import P.GaloisPrimeEstimates.DepthProfiles.MaxLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane.SumSubtypeEqSumFilterOneLtDivTheory
open ArithmeticProofFramework

private theorem iLeJ_2 {g : TendstoFinsetSumCondition} {i j : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) (hμ' : μ' ∈ g.tendstoGtElimDistinct j)
    (h : μ ≤ μ') : i ≤ j := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ hμ'
  have h1 : g.β * Real.exp (i * g.η) < g.β * Real.exp ((j + 1) * g.η) := by linarith [hμ.1, hμ'.2]
  have h2 : Real.exp (i * g.η) < Real.exp ((j + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.hValuePos.le
  rw [Real.exp_lt_exp] at h2
  have h3 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h2 g.hValuePos_2.le
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3)

private theorem existsIco {g : TendstoFinsetSumCondition} {μ : ℝ} (hμ : g.β < μ) : ∃ i : ℕ, μ ∈ g.tendstoGtElimDistinct i := by
  have hpos : 0 < Real.log (μ / g.β) / g.η :=
    div_pos (Real.log_pos ((one_lt_div g.hValuePos).mpr hμ)) g.hValuePos_2
  set x := Real.log (μ / g.β) / g.η with hx
  have hn : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⌈x⌉₊ - 1, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hlt : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hpos.le]
  have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have differentiableOnEqExp : Real.log (μ / g.β) = x * g.η := by rw [hx]; field_simp [g.hValuePos_2.ne']
  have hSingleEqFinsupp : μ = g.β * Real.exp (x * g.η) := by
    rw [← differentiableOnEqExp, Real.exp_log (div_pos (g.hValuePos.trans hμ) g.hValuePos)]; field_simp [g.hValuePos.ne']
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc, hcast]
  constructor
  · rw [hSingleEqFinsupp]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt g.hValuePos_2)) g.hValuePos
  · rw [hSingleEqFinsupp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ g.hValuePos_2.le))
      g.hValuePos.le
    linarith

private theorem unfoldTowerConstantsEq {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) {i : ℕ} {μ : ℝ} (hβ : g.β < μ)
    (hμ : μ ∈ g.tendstoGtElimDistinct i) : t.rangeIndicator μ = t.finiteTypeEqSpec i := by
  unfold TowerConstantsImpl.rangeIndicator
  simp only [show ¬μ ≤ g.β from not_le.mpr hβ, ↓reduceIte]
  by_cases hi : i < g.K
  · rw [Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hμ]
    · intro j _ hji
      have : μ ∉ g.tendstoGtElimDistinct j := fun hj =>
        hji (le_antisymm (iLeJ_2 hj hμ le_rfl) (iLeJ_2 hμ hj le_rfl))
      simp [Set.indicator_of_notMem this]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [t.zero i (not_lt.mp hi), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : μ ∉ g.tendstoGtElimDistinct j := fun hmem => by
      have := le_antisymm (iLeJ_2 hmem hμ le_rfl) (iLeJ_2 hμ hmem le_rfl)
      exact hi (this ▸ Finset.mem_range.mp hj)
    simp [Set.indicator_of_notMem this]

private theorem existsTowerConstantsAbsurd {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) (μ : ℝ) :
    ∃ i : ℕ, t.rangeIndicator μ = t.finiteTypeEqSpec i ∧ (g.β < μ → μ ∈ g.tendstoGtElimDistinct i) := by
  by_cases hβ : μ ≤ g.β
  · exact ⟨0, by simp [TowerConstantsImpl.rangeIndicator, hβ], fun h => absurd hβ (not_le.mpr h)⟩
  · obtain ⟨i, hi⟩ := existsIco (not_le.mp hβ)
    exact ⟨i, unfoldTowerConstantsEq t (not_le.mp hβ) hi, fun _ => hi⟩

theorem antitoneInProof_8 {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) : Antitone t.rangeIndicator := by
  intro μ μ' h
  obtain ⟨j, hj, hj'⟩ := existsTowerConstantsAbsurd t μ'
  rw [hj]
  by_cases hβ : μ ≤ g.β
  · rw [show t.rangeIndicator μ = t.finiteTypeEqSpec 0 by simp [TowerConstantsImpl.rangeIndicator, hβ]]
    exact_mod_cast t.anti (Nat.zero_le j)
  · have hβ' : g.β < μ := not_le.mp hβ
    obtain ⟨i, hi⟩ := existsIco hβ'
    rw [unfoldTowerConstantsEq t hβ' hi]
    exact_mod_cast t.anti (iLeJ_2 hi (hj' (hβ'.trans_le h)) h)

theorem valueNonneg_69 {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) (μ : ℝ) :
    0 ≤ t.rangeIndicator μ ∧ t.rangeIndicator μ ≤ t.n := by
  obtain ⟨i, hi, -⟩ := existsTowerConstantsAbsurd t μ
  rw [hi]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast t.anti (Nat.zero_le i)⟩

theorem valueEqZero_169 {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) {tA : ℕ} (htA : tA < g.K)
    (h0 : ∀ i, tA ≤ i → t.finiteTypeEqSpec i = 0) {μ : ℝ} (hμ : g.β * Real.exp (g.K * g.η) ≤ μ) : t.rangeIndicator μ = 0 := by
  have hK : 1 ≤ g.K := by omega
  have hβ : g.β < μ := by
    refine lt_of_lt_of_le ?_ hμ
    have : 1 < Real.exp (g.K * g.η) :=
      by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (mul_pos (by exact_mod_cast hK) g.hValuePos_2)
    nlinarith [g.hValuePos]
  obtain ⟨i, hi⟩ := existsIco hβ
  rw [unfoldTowerConstantsEq t hβ hi]
  have hi2Impl := hi.2
  have h2 : g.β * Real.exp (g.K * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.trans hi2Impl
  have h3 : Real.exp (g.K * g.η) ≤ Real.exp ((i + 1) * g.η) := le_of_mul_le_mul_left h2 g.hValuePos
  rw [Real.exp_le_exp] at h3
  have h4 : (g.K : ℝ) ≤ i + 1 := le_of_mul_le_mul_right h3 g.hValuePos_2
  have h5 : g.K ≤ i + 1 := by exact_mod_cast h4
  rw [h0 i (by omega), Nat.cast_zero]


theorem iccBound_2 (N : ℕ) {Z : ℝ} (hZImpl : 1 ≤ Z) :
    ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) ≤ 2 * Z ∧
      ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) / ((P : ℕ) : ℝ) ≤
        2 * Real.log Z + 2 := by
  have hsub : ((Finset.Icc N ⌊Z⌋₊).filter Nat.Prime) ⊆ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ)),
    Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))]
  constructor
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (iocLeMul (by linarith))
    intro p hp _
    exact Real.log_natCast_nonneg p
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (iocLeLog_2 hZImpl)
    intro p hp _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

theorem iicLeIcc {c m vr Z : ℝ} (hc : 0 < c) (hm : 1 ≤ m) (hVrEqExp : 0 < vr) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (regularizedLog (m ^ 2 / p) / m ^ 2 - regularizedLog (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) *
        (regularizedLog (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          regularizedLog (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := regularizedLog with hLogIdentity_6
  set N := ⌈8 * c * m⌉₊ with hN
  have hm2Impl : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have finsuppSingle_53 := iooLeLog (κ := κ)
    (fun y hy => ⟨maxNonneg_3 hy.le, maxBound_12 hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (Real.log_natCast_nonneg p)
      exact div_nonneg (maxNonneg_3 (by positivity)) (by positivity)
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (maxNonneg_3 (by positivity)) hm2Impl.le)
  linarith


end ZeroFreeHalfPlane.SumSubtypeEqSumFilterOneLtDivTheory
