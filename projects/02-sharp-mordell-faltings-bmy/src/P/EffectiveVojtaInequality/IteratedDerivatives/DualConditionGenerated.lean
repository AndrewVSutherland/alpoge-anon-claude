module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
theorem sumIdentity_200 {K : Type} [Field K] [CharZero K] {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K)
    (x : K) : (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem linearIndependentInProof_2 {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K)
    (dual : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun E : Derivation ℚ K K => E (T j)) hg
  simp only [sumIdentity_200, Derivation.smul_apply, dual, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Derivation.zero_apply] at h
  exact h

theorem FieldCharZeroCharZeroData.verticalLinearIndependent (expansion : CharZeroIntermediateFieldCondition_6) {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) : X.SubmoduleSpanCondition_7 X.D := by
  refine ⟨⟨X.vertical, linearIndependentInProof_2 X.T X.D X.dual⟩, fun a b => ?_⟩
  have hSpanGtWithLp : DerivationCharZeroTheory.DetIdentityCondition X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hkill : ∀ x ∈ X.κ, ⁅X.D a, X.D b⁆ x = 0 := by
    intro x hx
    rw [Derivation.commutator_apply, X.vertical b x hx, X.vertical a x hx, map_zero, map_zero, sub_zero]
  rw [expansion X.K X.κ X.s X.T X.D X.basis hSpanGtWithLp _ hkill]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem dualConditionGenerated : DualConditionCondition_12 := by
  intro dualCondition dualConditionGenerated_2 generated expansion 𝒮
  refine ⟨fun y => ?_, fun X => FieldCharZeroCharZeroData.verticalLinearIndependent expansion X⟩
  obtain ⟨κ, hκ⟩ := dualConditionGenerated_2 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 𝒮.tendsto
  obtain ⟨K, submoduleZMod_8, toXInProof, ι, κ', s, T, hmem, hfg, hbasis, hrange⟩ := generated 𝒮.𝔸.L κ y
  obtain ⟨D, isLeftInProof_7, hSpanGtWithLp⟩ := dualCondition K κ' s T hbasis
  have hsetImpl : ((κ : Set 𝒮.𝔸.L) ∪ (y : Set 𝒮.𝔸.L)) = {x | 𝒮.𝔸.CharZeroCondition x} ∪ (y : Set 𝒮.𝔸.L) := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, hκ]
  refine ⟨{ K := K, field := submoduleZMod_8, charZero := toXInProof, ι := ι, κ := κ'
            mem_iff := fun x => (hmem x).trans (hκ _)
            gEqInl := fun z hz => ?_
            fg := hfg, s := s, T := T, basis := hbasis, D := D, vertical := isLeftInProof_7, dual := hSpanGtWithLp }, ?_⟩
  · have hz' : z ∈ ι.fieldRange := by
      rw [hrange]
      exact Subfield.subset_closure (Or.inl ((hκ z).2 hz))
    exact RingHom.mem_fieldRange.1 hz'
  · show ι.fieldRange = _
    rw [hrange, hsetImpl]

end Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
