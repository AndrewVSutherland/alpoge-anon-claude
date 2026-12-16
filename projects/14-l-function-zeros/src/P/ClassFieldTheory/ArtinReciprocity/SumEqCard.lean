import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {Q : Type*} [CommMonoid Q] [Finite Q] [IsCancelMul Q]

private theorem mulEqOne_29 (x : Q) : ∃ y, x * y = 1 := by
  have hinj : Function.Injective (fun y : Q => x * y) := fun a b h => mul_left_cancel h
  exact (Finite.injective_iff_surjective.mp hinj) 1

private theorem isUnitInProof_98 (x : Q) : IsUnit x := by
  obtain ⟨y, hy⟩ := mulEqOne_29 x
  exact ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩

private noncomputable def additiveInProof (R : Type*) [CommMonoid R] [Finite R] [IsCancelMul R] :
    Rˣ ≃* R :=
  MulEquiv.ofBijective (Units.coeHom R)
    ⟨fun _ _ h => Units.ext h, fun x => ⟨(isUnitInProof_98 x).unit, rfl⟩⟩

omit [IsCancelMul Q] in
private theorem ofInjectiveUnits : Finite Qˣ :=
  Finite.of_injective (fun u : Qˣ => (u : Q)) Units.val_injective

omit [IsCancelMul Q] in
private theorem hasEnoughRootsOfUnityMonoid_2 : HasEnoughRootsOfUnity ℂ (Monoid.exponent Qˣ) := by
  have := ofInjectiveUnits (Q := Q)
  have : NeZero ((Monoid.exponent Qˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

private theorem cardIdentity_139 : Nat.card Qˣ = Nat.card Q :=
  Nat.card_congr (additiveInProof Q).toEquiv

theorem dualNumberPerm : Finite (Q →* ℂˣ) := by
  have := ofInjectiveUnits (Q := Q)
  have := hasEnoughRootsOfUnityMonoid_2 (Q := Q)
  apply Nat.finite_of_card_ne_zero
  rw [Nat.card_congr ((additiveInProof Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, cardIdentity_139]
  exact Nat.card_pos.ne'

theorem cardIdentity_61 : Nat.card (Q →* ℂˣ) = Nat.card Q := by
  have := ofInjectiveUnits (Q := Q)
  have := hasEnoughRootsOfUnityMonoid_2 (Q := Q)
  rw [Nat.card_congr ((additiveInProof Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, cardIdentity_139]

theorem normEqOne_15 (χ : Q →* ℂˣ) (x : Q) : ‖(χ x : ℂ)‖ = 1 := by
  have := ofInjectiveUnits (Q := Q)
  have hu : (isUnitInProof_98 x).unit ^ Nat.card Qˣ = 1 := pow_card_eq_one'
  have hx : x ^ Nat.card Q = 1 := by
    rw [← cardIdentity_139 (Q := Q), ← (isUnitInProof_98 x).unit_spec, ← Units.val_pow_eq_pow_val, hu,
      Units.val_one]
  have h2 : (χ x : ℂ) ^ Nat.card Q = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hx, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Nat.card_pos.ne'

open scoped Classical in
theorem sumEqCard_9 (x : Q) :
    ∑ᶠ χ : Q →* ℂˣ, (χ x : ℂ) = if x = 1 then (Nat.card Q : ℂ) else 0 := by
  have := ofInjectiveUnits (Q := Q)
  have := hasEnoughRootsOfUnityMonoid_2 (Q := Q)
  have := dualNumberPerm (Q := Q)
  have : Fintype (Q →* ℂˣ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hx
  · subst hx
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, cardIdentity_61]
  · set u := (isUnitInProof_98 x).unit with starProjectionInProof
    have tendstoAtTop_26 : (u : Q) = x := (isUnitInProof_98 x).unit_spec
    have hu : u ≠ 1 := by
      intro h
      apply hx
      rw [← tendstoAtTop_26, h, Units.val_one]
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Qˣ ℂ hu
    set ψ : Q →* ℂˣ := φ.comp (additiveInProof Q).symm.toMonoidHom with coeffsInProof
    have hsymm : (additiveInProof Q).symm x = u := by
      rw [MulEquiv.symm_apply_eq]
      exact tendstoAtTop_26.symm
    have hψ : ψ x ≠ 1 := by
      simp only [coeffsInProof, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, hsymm]
      exact hφ
    have key : (ψ x : ℂ) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = ∑ χ : Q →* ℂˣ, (χ x : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ψ) _ _
        (fun χ => by simp [MonoidHom.mul_apply, Units.val_mul])
    have h0 : ((ψ x : ℂ) - 1) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (Units.val_eq_one.mp (sub_eq_zero.mp h)) hψ
    · exact h

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
