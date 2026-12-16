module

public import P.Framework.DyadicCycleBound.MatchingTransfer.IntermediateFieldSubmoduleRangeData

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J submoduleSubmonoidEnd T T' : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype T']
  {A : matrixAddSubgroup x w} (IsOpenIsConnectedCondition : addSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : intermediateFieldMatrix x ↪ Fin w)
  (e : (Option (dEqAdd x) ⊕ intermediateFieldInProof_6 x) ⊕ T ↪ T')

def RangeRenamingElimCondition : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F), rangeRenaming (fun j k => c (j, k)) →
  ∀ z y, IsOpenIsConnectedCondition κ (Sum.elim (Sum.elim c z) y) * PrImpl y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * traceLePow_2 y b

lemma inlBound_6 {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {π : J → J} (h : IsAlgebraicInlIdentityCondition c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a a' : F, a ≠ 1 → a ≠ a' → a' = 1 := by decide
  have k' : ∀ a a' : F, a * a' = 1 ↔ a = 1 ∧ a' = 1 := by decide
  simp only [wt, k']
  rw [← card_filter_add_card_filter_not (fun j => c j (.inl false) = 1), filter_filter,
    filter_filter, two_mul, add_le_add_iff_left]
  refine card_le_card_of_injOn π (fun j hj => ?_) fun i _ j _ hij => by
    rw [← (h i).1, hij, (h j).1]
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
  have a : c j (.inl true) = 1 := not_not.1 fun n => absurd (hj.1.symm.trans (z j n)) (by decide)
  exact ⟨(e j) ▸ hj.1, k _ _ hj.2 ((h j).2.2 a).1⟩

variable {IsOpenIsConnectedCondition} {c : J → Bool ⊕ submoduleSubmonoidEnd → F} {m : J → intermediateFieldMatrix x → F} {Y : intermediateFieldInProof_6 x → submoduleInProof_75 J T x w → F}
  {f₁ f₂ : Bool × dualNumber J x → F}
lemma IntermediateFieldSubmoduleRangeData.inlLeCard_4 (h : IntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  rw [sumIdentity_79]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  simp only [sum_add_distrib, ← mul_sum, hvImpl, sumIdentity_79 (I := J), h.one, filterIdentityEqInl]
  gcongr
  · simp
  rw [mul_sum]
  exact sum_le_sum fun b _ => inlBound_6 (fderivIdentity_4 c h.vandermondeEqProd) (fun j n => congrFun ((h.ok j).1 n) _)
    fun j => congrFun (h.eq j) _

lemma IntermediateFieldSubmoduleRangeData.inlLeSum (h5 : RangeRenamingElimCondition IsOpenIsConnectedCondition) (h : IntermediateFieldSubmoduleRangeData IsOpenIsConnectedCondition c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤
      2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, hσ⟩ := h.tr
  simp only [h.two, sumIdentity_154]; rw [sum_comm, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  have v := (iffRangeRenamingMatrix_2 (L := Unit) (fderivIdentity_4 c h.vandermondeEqProd) fun j =>
    ⟨fun n => congrFun ((h.ok j).1 n) (.inr κ), congrFun (h.eq j) (.inr κ)⟩).1
  rw [mul_sum]
  refine Eq.trans_le ?_ (sum_le_sum fun b _ => h5 κ.2 _ v _ _ (hσ κ) b)
  simp only [submoduleMembership_15]; exact (sum_congr rfl fun j _ => sumIdentity_79 _).trans sum_comm

lemma rangeInclusionEqInl_2 (z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F) : wt (fun j => rangeInclusion etaleLam em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [inlIdentity_9, submoduleMembership_15, submoduleMembership_15, Fintype.sum_option]; rfl

lemma cardBound_101 (h1 : ElimCondition A) (h5 : RangeRenamingElimCondition IsOpenIsConnectedCondition) {N : ℕ} (hN : card J ≤ N) {z : addSubgroupInProof_5 J submoduleSubmonoidEnd T x w → F}
    (h : pImpl A IsOpenIsConnectedCondition z * PrImpl (rangeInclusion etaleLam em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, mvPolynomialInProof_4 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => rangeInclusion etaleLam em e z (j, .inl (.inl true))) * w / 4 +
      2 * (x + 2) * w * ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) +
        wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := inlGtInr_2 _ etaleLam em e h1 h
  have j1Impl := L.inlLeCard_4
  have j2Impl := L.inlLeSum h5
  have ha := eNNRealLeMul fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have hq : ((x : ℝ) + 2) * (N * w / (2 * (x + 2))) = N * w / 2 := by field_simp
  have finsuppStrictBound : (0 : ℝ) ≤ w := by positivity
  have p : 0 ≤ ∑ b, (wt fun j => z (.inl (.inr (.inr (b, j)))) : ℝ) := by positivity
  rify at j1Impl j2Impl ha hN
  rw [rangeInclusionEqInl_2]; push_cast
  simp only [mvPolynomialInProof_4, hq, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, ← sum_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at j1Impl j2Impl p ⊢
  nlinarith [mul_le_mul_of_nonneg_right j1Impl finsuppStrictBound,
    mul_le_mul_of_nonneg_right j2Impl (by positivity : (0 : ℝ) ≤ (x + 2) * w),
    mul_le_mul_of_nonneg_right ha finsuppStrictBound, mul_le_mul_of_nonneg_right hN finsuppStrictBound,
    mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) finsuppStrictBound,
    mul_nonneg finsuppStrictBound p, mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) finsuppStrictBound) p]
end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
