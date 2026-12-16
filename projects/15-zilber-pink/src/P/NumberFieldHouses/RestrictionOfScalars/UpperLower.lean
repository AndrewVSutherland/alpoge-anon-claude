import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition
import P.NumberFieldHouses.RestrictionOfScalars.FinrankFinrankPos

namespace Arithmetic.AllDegreesForm
open InnerProductSpace Module Submodule

theorem upperLower : ClosedConditionSubConditionCondition := by
  intro mulLeCast upper lower _ E _ _ n b ρ ρ' hb hminImpl hSpanGtWithLp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, hspanImpl, hLogLeZ_2⟩ := mulLeCast E n b hb
  have hSpanIdentity_4 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), hspanImpl, span_span_of_tower]
  have hupImpl : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ hLogLeZ_2 fun y hy hy0 hy' => hSpanGtWithLp y (hSpanIdentity_4 ▸ hy) hy0 (hspanImpl ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have hLtOfLtOfLeIdentity_4 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact hminImpl _ (hspanImpl ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have hlowImpl : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ hLogLeZ_2 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, mulLeAdd, hcoord⟩ := clogBound b₁ (by positivity) hupImpl hlowImpl
  set L := span ℤ (Set.range b₁)
  have hZImpl : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := sumIdentity_54 L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span hZImpl) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply hZImpl i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, hspanImpl]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := mulLeAdd j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hcoord c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end Arithmetic.AllDegreesForm
