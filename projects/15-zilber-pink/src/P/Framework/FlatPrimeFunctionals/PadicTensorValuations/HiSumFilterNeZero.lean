module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.TypePerm

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

abbrev hiInProof (s : FilteredColumnSystem BinaryIndex ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem iccLeExp {M : ℝ} (hM0Impl : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, GroundNumberFieldCondition_6 s τ r i) →
      ∑ i ∈ U, ∏ k, hiInProof s (r k) (i k) ≤ M)
    (a : Fin n → MoveCarrier_2 ρ κ I j) (W : Finset (MoveCarrier E → Fin n → MoveCarrier_2 ρ κ I j))
    (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(moveCarrier s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h0 : ∃ x ∈ W, moveCarrier s I E j n τ x ≠ 0
  · obtain ⟨x₀, hx₀, h₀⟩ := h0
    obtain ⟨r, i₀, ω, -, rfl⟩ := evalIdentityIdentity_5 h₀
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset_of_nonneg
      (t := (univ.filter (GroundNumberFieldCondition_6 s τ r)).image (evalIdentity_2 s E r · ω)) ?_
      fun _ _ _ => abs_nonneg _).trans ?_
    · intro x hx
      obtain ⟨hxW, hNeInProof⟩ := mem_filter.1 hx
      obtain ⟨r', i, ω', ho, rfl⟩ := evalIdentityIdentity_5 (Rat.cast_ne_zero.1 (abs_ne_zero.1 hNeInProof))
      obtain ⟨rfl, rfl⟩ := rIdentity ((hW _ hxW).trans (hW _ hx₀).symm)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ho⟩)
    rw [sum_image fun i _ i' _ h => (iIdentity_3 (congrFun h (.inl false))).1]
    refine (sum_congr rfl fun i hi => ?_).trans_le (hM r _ fun i hi => (mem_filter.1 hi).2)
    rw [(mem_filter.1 hi).2.evalIdentityEqProd]
    push_cast
    exact abs_prod _ _
  · push_neg at h0
    rw [sum_eq_zero fun x hx => by simp [h0 x hx]]
    exact hM0Impl

theorem inlLeExp_2 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), GroundNumberFieldCondition_6 s τ r₀ i₀ ∧ ∀ (a : Fin n → MoveCarrier_2 ρ κ I j)
      (W : Finset (MoveCarrier E → Fin n → MoveCarrier_2 ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(moveCarrier s I E j n τ x : ℝ)| ≤
        Real.exp (logNegMulLog_2 (hiInProof s) n (valuationLtOne_7 r₀ i₀) +
          Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r, i, -, ho⟩ := existsCMFieldProperties h
  obtain ⟨⟨r₀, i₀⟩, hm, hmax⟩ :=
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => GroundNumberFieldCondition_6 s τ p.1 p.2).exists_max_image
      (fun p => logNegMulLog_2 (hiInProof s) n (valuationLtOne_7 p.1 p.2)) ⟨(r, i), mem_filter.2 ⟨mem_univ _, ho⟩⟩
  refine ⟨r₀, i₀, (mem_filter.1 hm).2, fun a W hW =>
    iccLeExp (by positivity) (fun r U hU => ?_) a W hW⟩
  refine (sumLeCard_12 r U (fun i => ∏ k, hiInProof s (r k) (i k))
    (Real.exp_nonneg (logNegMulLog_2 (hiInProof s) n (valuationLtOne_7 r₀ i₀))) fun i hi => ?_).trans_eq ?_
  · refine (sumLeExp_3 (hiInProof s) hn r (valuationLtOne_7 r i) _ (fun i' hi' => (mem_filter.1 hi').2)
      fun i' hi' k => ?_).trans
      (Real.exp_le_exp.2 (hmax (r, i) (mem_filter.2 ⟨mem_univ _, hU i hi⟩)))
    exact abs_pos.2 (by exact_mod_cast (hU i' (mem_filter.1 hi').1).ne k)
  · rw [add_comm (logNegMulLog_2 _ _ _), Real.exp_add, mul_comm (_ * _ : ℝ) (Real.log _), Real.exp_mul,
      Real.exp_log (by positivity)]
    norm_cast

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
