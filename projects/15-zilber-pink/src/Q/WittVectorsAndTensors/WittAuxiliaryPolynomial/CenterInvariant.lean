module
public import Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace SiegelImpl

lemma sumEqPow_6 (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  set g : ℕ → ℝ≥0∞ := fun s => if d ≤ s then x ^ s else 0 with hg
  rw [← (ENNReal.summable (f := fun n => g (n + d))).sum_add_tsum_nat_add',
    Finset.sum_eq_zero fun i hi => by
      simp only [hg, Finset.mem_range] at hi ⊢
      exact if_neg (by omega),
    zero_add, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => by
    simp only [hg, if_pos (Nat.le_add_left d n), pow_add, mul_comm]
open Classical in
lemma centerInvariant {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left, mul_ite, mul_one, mul_zero]
  rw [ENNReal.tsum_comm]
  simp_rw [sumEqPow_6]
  rw [ENNReal.tsum_mul_right, mul_comm, ENNReal.tsum_mul_left]

private lemma sumEqEncard {B : Type*} (τ : B → ℕ) (s : ℕ) :
    ∑' b, (if τ b ≤ s then (1:ℝ≥0∞) else 0) = (({b | τ b ≤ s} : Set B).encard : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, tsum_subtype {b | τ b ≤ s} fun _ => (1:ℝ≥0∞)]
  exact tsum_congr fun b => by simp [Set.indicator_apply]
end SiegelImpl

theorem actionEqY {A C k : Type*} [Field k] (σ : A → ℕ) (subMembership : C → ℕ) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ subMembership c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → subMembership c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∑' c, (if subMembership c ≤ s then (1:ℝ≥0∞) else 0)
      < ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) := by
    by_contra hNeInProof
    push_neg at hNeInProof
    have h1 := ENNReal.tsum_le_tsum fun s => mul_le_mul' (le_refl (x ^ s)) (hNeInProof s)
    rw [SiegelImpl.centerInvariant, SiegelImpl.centerInvariant, ENNReal.mul_le_mul_iff_right (by simp)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne')] at h1
    exact h1.not_gt h
  rw [SiegelImpl.sumEqEncard, SiegelImpl.sumEqEncard, ENat.toENNReal_lt] at hs
  have hSC : ({c | subMembership c ≤ s} : Set C).Finite := Set.encard_lt_top_iff.1 (hs.trans_le le_top)
  set FC := hSC.toFinset
  rw [hSC.encard_eq_coe_toFinset_card] at hs
  obtain ⟨T, sumCondition_5, hT⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hs)
  have supportInProof_11 : T.Finite := Set.finite_of_encard_eq_coe (k := FC.card + 1) (by rw [hT]; push_cast; rfl)
  set SubmoduleCondition_4 := supportInProof_11.toFinset
  have hcard : SubmoduleCondition_4.card = FC.card + 1 := by
    have := supportInProof_11.encard_eq_coe_toFinset_card
    rw [hT] at this
    exact_mod_cast this.symm
  let L : (SubmoduleCondition_4 →₀ k) →ₗ[k] (FC → k) :=
    Finsupp.linearCombination k (fun a : SubmoduleCondition_4 => fun c : FC => M c.1 a.1)
  have hkerImpl : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_coe, hcard]
    omega)
  obtain ⟨v, hvImpl, hv0Impl⟩ := (Submodule.ne_bot_iff _).1 hkerImpl
  refine ⟨Finsupp.mapDomain Subtype.val v, fun h => hv0Impl ?_, fun c => ?_⟩
  · exact Finsupp.mapDomain_injective Subtype.val_injective (by rw [h, Finsupp.mapDomain_zero])
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  by_cases hc : c ∈ FC
  · have := congrFun (LinearMap.mem_ker.1 hvImpl) ⟨c, hc⟩
    simpa [L, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using this
  · simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha : σ a.1 ≤ s := sumCondition_5 (supportInProof_11.mem_toFinset.1 a.2)
    have hM0Impl : M c a.1 = 0 := by
      by_contra hNeInProof
      exact hc (hSC.mem_toFinset.2 ((hM c a.1 hNeInProof).trans ha))
    simp [hM0Impl]
end WittVectorDegrees
