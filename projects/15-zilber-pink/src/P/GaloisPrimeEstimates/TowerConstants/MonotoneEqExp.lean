module
public import P.GaloisPrimeEstimates.TowerConstants.ExpMeasureTheory

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

namespace HddIcoEqEmptyOfLeTheory

theorem icoIoc {x : ℕ → ℝ} (hx : Monotone x) {a b : ℕ} (hab : a ≤ b) (μ : ℝ) :
    ∑ i ∈ Finset.Ico a b, (Set.Ioc (x i) (x (i + 1))).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc (x a) (x b)).indicator (1 : ℝ → ℝ≥0) μ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, ← Set.Ioc_union_Ioc_eq_Ioc (hx hab) (hx b.le_succ),
      Set.indicator_union_of_disjoint (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

end HddIcoEqEmptyOfLeTheory

namespace TowerConstantsImpl
variable {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L)

theorem cardBoundBound {i j : ℕ} (hij : i ≤ j) (hj : j < L) : t.cardBound_2 i ≤ t.cardBound_2 j := by
  unfold cardBound_2
  rw [t.flat i (lt_of_le_of_lt hij hj), t.flat j hj]
  exact Nat.sub_le_sub_left (t.anti (by omega)) _

theorem cardBoundBound_4 (i : ℕ) : t.cardBound_2 i ≤ t.n :=
  (Nat.sub_le _ _).trans (t.anti (Nat.zero_le i))

theorem cardBoundStrictBound (d : ℕ) : ∃ a ≤ L, ∀ i < L, (d < t.cardBound_2 i ↔ a ≤ i) := by
  classical
  have h : ∃ i, L ≤ i ∨ d < t.cardBound_2 i := ⟨L, Or.inl le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (Or.inl le_rfl), fun i hi => ⟨fun hd => Nat.find_min' h (Or.inr hd),
    fun hai => ?_⟩⟩
  rcases Nat.find_spec h with hL | hd
  · omega
  · exact lt_of_lt_of_le hd (t.cardBoundBound hai hi)

end TowerConstantsImpl

theorem TowerConstantsImpl.monotoneEqExp {g : TendstoFinsetSumCondition} {L : ℕ} (t : TowerConstantsImpl g L) {n' : ℕ} (hn : t.n ≤ n')
    (hL : L ≤ g.K) :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, ∃ i ≤ L, p d = g.β * Real.exp (i * g.η)) ∧
      p n' = g.expInProof_8 L ∧
      t.rangeCardBound L = ∑ d ∈ Finset.range n', elimEqMatrix (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  classical
  choose a hALeL ha using t.cardBoundStrictBound
  set x : ℕ → ℝ := fun i => g.β * Real.exp (i * g.η) with hxdef
  have hx : Monotone x := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.hValuePos_2.le)) g.hValuePos.le
  have hMonotoneEqBy : Monotone a := by
    intro d d' hdd'
    by_cases h : a d' < L
    · exact (ha d (a d') h).mp (lt_of_le_of_lt hdd' ((ha d' (a d') h).mpr le_rfl))
    · exact (hALeL d).trans (not_lt.mp h)
  have hatop : a n' = L := by
    refine le_antisymm (hALeL n') (not_lt.mp fun h => ?_)
    have h1 := (ha n' (a n') h).mpr le_rfl
    have h2 := t.cardBoundBound_4 (a n')
    omega
  have hpmImpl : Monotone fun d => x (a d) := hx.comp hMonotoneEqBy
  have topInProof_65 : ∀ i, g.tendstoGtElimDistinct i = Set.Ioc (x i) (x (i + 1)) := fun i => by
    simp [TendstoFinsetSumCondition.tendstoGtElimDistinct, x]
  refine ⟨fun d => x (a d), hpmImpl, fun d => ?_, fun d => ⟨a d, hALeL d, rfl⟩, ?_, ?_⟩
  · simpa [x] using hx (Nat.zero_le (a d))
  · show x (a n') = _
    rw [hatop]
    rfl
  · funext m μ
    have hL' : t.rangeCardBound L m μ = (Set.Ioc (x (a m)) (x L)).indicator (1 : ℝ → ℝ≥0) μ := by
      simp only [TowerConstantsImpl.rangeCardBound]
      rw [← Finset.sum_filter]
      have hs : (Finset.range L).filter (fun i => m < t.cardBound_2 i) = Finset.Ico (a m) L := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hi, hm⟩
          exact ⟨(ha m i hi).mp hm, hi⟩
        · rintro ⟨hai, hi⟩
          exact ⟨hi, (ha m i hi).mpr hai⟩
      rw [hs]
      simp only [topInProof_65]
      exact HddIcoEqEmptyOfLeTheory.icoIoc hx (hALeL m) μ
    rw [hL']
    simp only [Finset.sum_apply, elimEqMatrix, ite_apply, Pi.zero_apply]
    rw [← Finset.sum_filter]
    have hs : (Finset.range n').filter (fun d => m < d + 1) = Finset.Ico m n' := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hs]
    by_cases hmn : m ≤ n'
    · rw [HddIcoEqEmptyOfLeTheory.icoIoc hpmImpl hmn μ, hatop]
    · have ham : a m = L := le_antisymm (hALeL m) (hatop ▸ hMonotoneEqBy (by omega))
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, ham]
      simp

end ZeroFreeHalfPlane
