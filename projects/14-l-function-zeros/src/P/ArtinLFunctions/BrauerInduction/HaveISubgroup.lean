module

public import P.ArtinLFunctions.BrauerInduction.ArtinLSeriesCondition
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace ArtinLSeries

open scoped Classical IsMulCommutative

open Module

namespace ExistsApplyNeOneOfHasEnoughRootsOfTheory

variable {H : Type*} [Group H] [IsMulCommutative H] [Finite H]

theorem hasEnoughRootsOfUnityMonoid : HasEnoughRootsOfUnity ℂ (Monoid.exponent H) := by
  haveI : NeZero ((Monoid.exponent H : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

theorem cardIdentity_61 : Nat.card (H →* ℂˣ) = Nat.card H := by
  haveI := hasEnoughRootsOfUnityMonoid (H := H)
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity H ℂ

theorem dualNumberPerm : Finite (H →* ℂˣ) := by
  apply Nat.finite_of_card_ne_zero
  rw [cardIdentity_61]
  exact Nat.card_pos.ne'

theorem normIdentity_26 (ψ : H →* ℂˣ) (h : H) : ‖(ψ h : ℂ)‖ = 1 := by
  have hpowImpl : (ψ h : ℂ) ^ Nat.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpowImpl Nat.card_pos.ne'

theorem starRingEndEqMul_2 (ψ : H →* ℂˣ) (a b : H) :
    starRingEnd ℂ (ψ a : ℂ) * ψ b = (ψ (a⁻¹ * b) : ℂ) := by
  rw [← Complex.inv_eq_conj (normIdentity_26 ψ a), map_mul, Units.val_mul, map_inv,
    Units.val_inv_eq_inv_val]

theorem mulIdentity_82 (k : H) :
    ∑ᶠ ψ : H →* ℂˣ, (ψ k : ℂ) = if k = 1 then (Nat.card H : ℂ) else 0 := by
  haveI := hasEnoughRootsOfUnityMonoid (H := H)
  haveI := dualNumberPerm (H := H)
  letI := Fintype.ofFinite (H →* ℂˣ)
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hk
  · subst hk
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    rw [← Nat.card_eq_fintype_card, cardIdentity_61]
  · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity H ℂ hk
    have hs : ∑ ψ : H →* ℂˣ, (ψ k : ℂ) = (φ k : ℂ) * ∑ ψ : H →* ℂˣ, (ψ k : ℂ) := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft φ) _ _ fun ψ => by simp).symm
    have h1 : (φ k : ℂ) ≠ 1 := fun h => hφ (Units.ext h)
    have h2 : (1 - (φ k : ℂ)) * ∑ ψ : H →* ℂˣ, (ψ k : ℂ) = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1.symm)

theorem supportIdentity (s h : H) :
    ∑ᶠ ψ : H →* ℂˣ, starRingEnd ℂ (ψ s : ℂ) * ψ h =
      if h = s then (Nat.card H : ℂ) else 0 := by
  simp_rw [starRingEndEqMul_2]
  rw [mulIdentity_82]
  exact if_congr (inv_mul_eq_one.trans eq_comm) rfl rfl

end ExistsApplyNeOneOfHasEnoughRootsOfTheory

theorem univEqIsConj {G : Type*} [Group G] [Fintype G] (σ g : G) :
    ((Finset.univ.filter fun x : G => x⁻¹ * g * x = σ).card : ℂ) =
      if IsConj σ g then (Nat.card (Subgroup.centralizer {σ}) : ℂ) else 0 := by
  split_ifs with hc
  · obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    refine Finset.card_nbij' (fun x => c⁻¹ * x) (fun y => c * y) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      rw [Subgroup.mem_centralizer_singleton_iff]
      calc c⁻¹ * x * σ = c⁻¹ * x * (x⁻¹ * (c * σ * c⁻¹) * x) := by rw [hx]
        _ = σ * (c⁻¹ * x) := by group
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      rw [Subgroup.mem_centralizer_singleton_iff] at hy
      calc (c * y)⁻¹ * (c * σ * c⁻¹) * (c * y) = y⁻¹ * (σ * y) := by group
        _ = σ := by rw [← hy]; group
    · intro x _
      simp only [mul_inv_cancel_left]
    · intro y _
      simp only [inv_mul_cancel_left]
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hc (isConj_iff.mpr ⟨x, by rw [← hx]; group⟩)

theorem haveISubgroup_2 : SubgroupZpowersCondition_2 := by
  intro G _ _ σ g
  haveI : Finite (Subgroup.zpowers σ →* ℂˣ) := ExistsApplyNeOneOfHasEnoughRootsOfTheory.dualNumberPerm
  letI : Fintype (Subgroup.zpowers σ →* ℂˣ) := Fintype.ofFinite _
  have hn : (Nat.card (Subgroup.zpowers σ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have key : ∀ x : G, ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        (if hx : x⁻¹ * g * x ∈ Subgroup.zpowers σ then (ψ ⟨x⁻¹ * g * x, hx⟩ : ℂ) else 0) =
      if x⁻¹ * g * x = σ then (Nat.card (Subgroup.zpowers σ) : ℂ) else 0 := by
    intro x
    by_cases hx : x⁻¹ * g * x ∈ Subgroup.zpowers σ
    · simp only [dif_pos hx]
      have ho := ExistsApplyNeOneOfHasEnoughRootsOfTheory.supportIdentity (H := Subgroup.zpowers σ) ⟨σ, Subgroup.mem_zpowers σ⟩
        ⟨x⁻¹ * g * x, hx⟩
      rw [← finsum_eq_sum_of_fintype, ho]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (congrArg Subtype.val h1) h2
      · exact absurd (Subtype.ext h2) h1
      · rfl
    · simp only [dif_neg hx, mul_zero, Finset.sum_const_zero]
      rw [if_neg]
      intro h
      exact hx (h ▸ Subgroup.mem_zpowers σ)
  rw [finsum_eq_sum_of_fintype]
  simp only [artinLSeries_3, subtypeToMonoidHom]
  simp_rw [Finset.mul_sum, mul_left_comm (starRingEnd ℂ _) ((Nat.card _ : ℂ)⁻¹)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_left_comm, inv_mul_cancel₀ hn, mul_one, univEqIsConj]

end ArtinLSeries
