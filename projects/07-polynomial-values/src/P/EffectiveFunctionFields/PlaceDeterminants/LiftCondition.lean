module
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Filter Arithmetic.V.UltrafilterLogDerivatives

namespace PrimesSupportCondition

theorem elimIdentity_48 (maximalIdealEqLog : NumberFieldPlaceCondition) (N : ℝ) (w : Option Nat.Primes) :
    evalNeTop (surjectiveIffValuation w) N = w.elim N fun _ => 1 := by
  obtain ⟨hvalImpl, hna, -⟩ := maximalIdealEqLog
  cases w with
  | some q => simp [evalNeTop, hna q]
  | none =>
    unfold evalNeTop
    split_ifs with h
    · have h2 := h 1 1
      simp only [hvalImpl, elimPadicNorm, Option.elim] at h2
      norm_num at h2
    · rfl

theorem boundPos (𝒮 : UltrafilterTendstoTendstoCharZero) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 < bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_pos]

theorem logIdentity_6 (𝒮 : UltrafilterTendstoTendstoCharZero) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) :
    Real.log (bound 𝒮 μ i w) = w.elim (-μ * 𝒮.J i) fun _ => 0 := by
  cases w <;> simp [bound]

theorem infinitePlaceLeC (maximalIdealEqLog : NumberFieldPlaceCondition) (𝒮 : UltrafilterTendstoTendstoCharZero) (a a' : Option Nat.Primes → ℝ) (μ N : ℝ) (n : ℕ)
    (i : ℕ) (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧ elimPadicNorm w z * a w ≤ evalNeTop (surjectiveIffValuation w) N * bound 𝒮 μ i w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' w) := by
  have hSumBound_3 := maximalIdealEqLog
  obtain ⟨hvalImpl, -, hprodImpl⟩ := maximalIdealEqLog
  obtain ⟨hz1Impl, hz2, -⟩ := hprodImpl z hz
  classical
  set S : Finset (Option Nat.Primes) := insert none (ha.toFinset ∪ ha'.toFinset ∪ hz1Impl.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s3Impl : hz1Impl.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have e3Impl : ∑ w ∈ S, Real.log (elimPadicNorm w z) = 0 := by
    rw [← hz2]; exact (finsum_eq_sum_of_support_subset _ ((sub hz1Impl).trans (Finset.coe_subset.2 s3Impl))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have e4 : ∑ w ∈ S, Real.log (evalNeTop (surjectiveIffValuation w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [elimIdentity_48 hSumBound_3]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [elimIdentity_48 hSumBound_3]
  have e5 : ∑ w ∈ S, (n : ℝ) * Real.log (bound 𝒮 μ i w) = n * (-μ * 𝒮.J i) := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [logIdentity_6]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [logIdentity_6]
  have loc : ∀ w, Real.log (elimPadicNorm w z) + Real.log (a w) ≤
      Real.log (evalNeTop (surjectiveIffValuation w) N) + n * Real.log (bound 𝒮 μ i w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < elimPadicNorm w z := by rw [← hvalImpl]; exact (surjectiveIffValuation w).pos hz
    have hb := boundPos 𝒮 μ i w
    have hl : 0 < elimPadicNorm w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : evalNeTop (surjectiveIffValuation w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e3Impl, e4, e5] at hsum
  rw [e1, e2]
  linarith

end PrimesSupportCondition

open PrimesSupportCondition in
theorem liftCondition_41 : LiftCondition_53 := by
  intro values maximalIdealEqLog 𝒮 a a' x x' μ N n y hy hloc ha ha'
  have hNeInProof := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 y hy
  have hJImpl : ∀ᶠ i in (𝒮.U : Filter ℕ), 0 < 𝒮.J i := 𝒮.tendsto.eventually_gt_atTop 0
  have key : ∀ᶠ i in (𝒮.U : Filter ℕ), (∑ᶠ w, Real.log (a i w)) / 𝒮.J i ≤
      Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
    filter_upwards [hloc, hNeInProof, hJImpl] with i ⟨h1, h2, h3⟩ hi hJi
    have := infinitePlaceLeC maximalIdealEqLog 𝒮 (a i) (a' i) μ N n i _ hi h1 h2 h3
    have e : Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i =
        (Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right this hJi.le
  have hlim : Tendsto (fun i => Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i)
      (𝒮.U : Filter ℕ) (nhds (0 - n * μ + x')) :=
    ((tendsto_const_nhds.div_atTop 𝒮.tendsto).sub tendsto_const_nhds).add ha'
  have := le_of_tendsto_of_tendsto ha hlim key
  linarith

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
