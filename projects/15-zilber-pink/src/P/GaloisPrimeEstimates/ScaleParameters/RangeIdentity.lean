module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

private theorem indicatorIdentity_20 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) :
    elimEqMatrix j I m μ = if m < j then I.indicator 1 μ else 0 := by
  unfold elimEqMatrix
  split_ifs <;> rfl

private theorem TendstoFinsetSumCondition.expMembership_5 (g : TendstoFinsetSumCondition) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.tendstoGtElimDistinct i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) g.hValuePos
  nlinarith [g.hValuePos_2]

private theorem TendstoFinsetSumCondition.iEqJ_3 (g : TendstoFinsetSumCondition) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.tendstoGtElimDistinct i) (h' : μ ∈ g.tendstoGtElimDistinct i') :
    i = i' := by
  have key : ∀ {k l : ℕ}, k < l → μ ∈ g.tendstoGtElimDistinct k → μ ∈ g.tendstoGtElimDistinct l → False := by
    intro k l existsDenCast hk hl
    have hKlEqLog : ((k : ℝ) + 1) ≤ l := by exact_mod_cast existsDenCast
    have : g.β * Real.exp ((k + 1) * g.η) ≤ g.β * Real.exp (l * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKlEqLog g.hValuePos_2.le))
        g.hValuePos.le
    exact absurd (hk.2.trans this) (not_le.mpr hl.1)
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (key hlt h h').elim
  · exact heq
  · exact (key hgt h' h).elim

private theorem rangeEqMax_8 {b : ℕ → ℝ≥0} (hb : ∀ k, b (k + 1) ≤ b k) (m k : ℕ) :
    ∑ j ∈ Finset.range k, (b j - b (j + 1)) * (if m < j + 1 then (1 : ℝ≥0) else 0) =
      b m - b (max m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge k m with h | h
    · have h1 : ¬ m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_left h.le, max_eq_left (by omega : k + 1 ≤ m)]
      simp
    · have h1 : m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_right h, max_eq_right (by omega : m ≤ k + 1), mul_one]
      exact tsub_add_tsub_cancel (antitone_nat_of_succ_le hb h) (hb k)

theorem TendstoFinsetSumCondition.LamCondition.rangeIdentity_36 {g : TendstoFinsetSumCondition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hg : g.LamCondition a)
    (m : ℕ) (μ : ℝ) :
    a m μ = ∑ p ∈ Finset.range g.K ×ˢ Finset.range n,
      (a p.2 (g.β * Real.exp ((p.1 + 1) * g.η)) - a (p.2 + 1) (g.β * Real.exp ((p.1 + 1) * g.η))) *
        elimEqMatrix (p.2 + 1) (g.tendstoGtElimDistinct p.1) m μ := by
  rw [Finset.sum_product]
  by_cases hex : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i₀, hi₀, hμ⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · set R := g.β * Real.exp ((i₀ + 1) * g.η)
      have hR : R ∈ g.tendstoGtElimDistinct i₀ := g.expMembership_5 i₀
      have hvalImpl : ∀ j ∈ Finset.range n, (a j R - a (j + 1) R) * elimEqMatrix (j + 1) (g.tendstoGtElimDistinct i₀) m μ =
          (a j R - a (j + 1) R) * (if m < j + 1 then (1 : ℝ≥0) else 0) := by
        intro j _
        rw [indicatorIdentity_20, Set.indicator_of_mem hμ, Pi.one_apply]
      rw [Finset.sum_congr rfl hvalImpl, rangeEqMax_8 (b := fun k => a k R)
        (fun k => ha.2.2.1 k R), hg.1 m i₀ hi₀ μ hμ R hR]
      have hz : a (max m n) R = 0 := by rw [ha.2.2.2 (max m n) (le_max_right m n)]; rfl
      simp only [hz, tsub_zero]
    · intro i hi hNeInProof
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : μ ∉ g.tendstoGtElimDistinct i := fun h => hNeInProof (g.iEqJ_3 h hμ)
      rw [indicatorIdentity_20, Set.indicator_of_notMem hnot]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at hex
    rw [hg.2 m μ hex]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [indicatorIdentity_20, Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi))]
    simp

end ZeroFreeHalfPlane
