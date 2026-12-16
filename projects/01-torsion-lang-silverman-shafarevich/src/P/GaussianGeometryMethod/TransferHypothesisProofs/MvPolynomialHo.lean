import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

variable {n : ℕ} {σ : Type}

private theorem sumEqSub_4 {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem sumEqSub_3 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (cardIffValuationIdentity o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sumEqSub_4 ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cardIffValuationIdentity]
  split_ifs <;> simp

private theorem subMembershipIdentity_32 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    subMembership (fun j : Fin n => cardIffValuationIdentity o (α, j)) l = if l < o α then 1 else 0 := by
  rw [subMembership, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [cardIffValuationIdentity]; split_ifs <;> rfl,
    sumEqSub_4 ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem mulIdentity_698 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun j : Fin n => cardIffValuationIdentity o (α, j)) = o α * κ := by
  rw [Ultralimits.eNNRealLeMetric, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    sumEqSub_3 o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem minIdentity_9 [Fintype σ] [DecidableEq σ] {A : SubmoduleMaskElimMaskData} (S : SubReadSurjReadData A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    singleIdentityLeD S (fun q => (cardIffValuationIdentity o q : ℝ)) (fun q => (cardIffValuationIdentity o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [singleIdentityLeD, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (cardIffValuationIdentity o (α, i) : ℝ) * cardEqT σ n S.κ (α, i) (β, j) * cardIffValuationIdentity o' (β, j) =
        (cardIffValuationIdentity o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [cardEqT, Ne.symm hβ]) (by simp),
      ← sumEqSub_3 o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cardEqT, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    sumEqSub_3 o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem mvPolynomialHo : TypConditionCondition_7 := by
  intro A n S σ _ _ o ho
  have mvPolynomialInProof := S.hValueNonneg_3
  refine ⟨?_, ?_, fun α l => subMembershipIdentity_32 o (ho α) l, fun o' ho' => minIdentity_9 S ho ho', ?_⟩
  · simp only [valuationLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [minIdentity_9 S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (cardIffValuationIdentity o (α, i) : ℝ)).symm,
      sumEqSub_3 o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [subMembershipIdentity_32 o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [mulIdentity_698 o (ho _), univFilter_9, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
