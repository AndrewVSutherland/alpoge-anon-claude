module

public import P.ArtinLFunctions.BrauerInduction.NontrivialSubmoduleCondition

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module

namespace CoeEquivMapOfInjectiveApplyMemMapTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def subtypeInProof_2 (H : Subgroup G) (K : Subgroup H) : K ≃* K.map H.subtype :=
  K.equivMapOfInjective H.subtype H.subtype_injective

theorem subtypeIdentity_13 (H : Subgroup G) (K : Subgroup H) (w : K) :
    ((subtypeInProof_2 H K w : K.map H.subtype) : G) = ((w : H) : G) := by
  first
    | rfl
    | simp [mapEquiv, Subgroup.coe_equivMapOfInjective_apply]

theorem sumIdentity_494 (H : Subgroup G) {ι : Type*} [Fintype ι] (c : ι → ℂ) (u : ι → H → ℂ)
    (g : G) : subtypeToMonoidHom H (fun h => ∑ i, c i * u i h) g = ∑ i, c i * subtypeToMonoidHom H (u i) g := by
  unfold subtypeToMonoidHom
  have hx : ∀ x : G, (if h : x⁻¹ * g * x ∈ H then ∑ i, c i * u i ⟨x⁻¹ * g * x, h⟩ else 0) =
      ∑ i, c i * (if h : x⁻¹ * g * x ∈ H then u i ⟨x⁻¹ * g * x, h⟩ else 0) := by
    intro x
    split_ifs <;> simp
  simp_rw [hx, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem subtypeIdentity_9 (H : Subgroup G) (K : Subgroup H) (φ : K → ℂ) (g : G) :
    subtypeToMonoidHom H (subtypeToMonoidHom K φ) g =
      subtypeToMonoidHom (K.map H.subtype) (fun z => φ ((subtypeInProof_2 H K).symm z)) g := by
  let F : G → ℂ := fun z =>
    if h : z ∈ K.map H.subtype then φ ((subtypeInProof_2 H K).symm ⟨z, h⟩) else 0
  have infinitePlaceInProof_45 : ∀ {z : G}, z ∈ K.map H.subtype → z ∈ H := by
    intro z hz
    obtain ⟨w, -, rfl⟩ := Subgroup.mem_map.mp hz
    exact w.2
  have hinner : ∀ x : G, (if h : x⁻¹ * g * x ∈ H then subtypeToMonoidHom K φ ⟨x⁻¹ * g * x, h⟩ else 0) =
      (Nat.card K : ℂ)⁻¹ * ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) := by
    intro x
    by_cases h : x⁻¹ * g * x ∈ H
    · rw [dif_pos h]
      unfold subtypeToMonoidHom
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcoImpl : ((y⁻¹ * ⟨x⁻¹ * g * x, h⟩ * y : H) : G) = (x * y)⁻¹ * g * (x * y) := by
        show (y : G)⁻¹ * (x⁻¹ * g * x) * y = (x * y)⁻¹ * g * (x * y)
        group
      by_cases hk : y⁻¹ * ⟨x⁻¹ * g * x, h⟩ * y ∈ K
      · have hm : (x * y)⁻¹ * g * (x * y) ∈ K.map H.subtype := by
          rw [← hcoImpl]
          exact Subgroup.mem_map_of_mem _ hk
        rw [dif_pos hk]
        simp only [F, dif_pos hm]
        congr 1
        rw [eq_comm, MulEquiv.symm_apply_eq]
        apply Subtype.ext
        rw [subtypeIdentity_13]
        exact hcoImpl.symm
      · have hm : (x * y)⁻¹ * g * (x * y) ∉ K.map H.subtype := by
          rw [← hcoImpl]
          intro hm'
          exact hk ((Subgroup.mem_map_iff_mem H.subtype_injective).mp hm')
        rw [dif_neg hk]
        simp only [F, dif_neg hm]
    · rw [dif_neg h]
      have hz : ∀ y : H, F ((x * y)⁻¹ * g * (x * y)) = 0 := by
        intro y
        have hm : (x * y)⁻¹ * g * (x * y) ∉ K.map H.subtype := by
          intro hm'
          apply h
          have hconj : x⁻¹ * g * x = (y : G) * ((x * y)⁻¹ * g * (x * y)) * (y : G)⁻¹ := by
            group
          rw [hconj]
          exact H.mul_mem (H.mul_mem y.2 (infinitePlaceInProof_45 hm')) (H.inv_mem y.2)
        simp only [F, dif_neg hm]
      rw [Finset.sum_congr rfl fun y _ => hz y]
      simp
  have hL : subtypeToMonoidHom H (subtypeToMonoidHom K φ) g =
      (Nat.card H : ℂ)⁻¹ * ∑ x : G, (Nat.card K : ℂ)⁻¹ * ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) := by
    show (Nat.card H : ℂ)⁻¹ *
        ∑ x : G, (if h : x⁻¹ * g * x ∈ H then subtypeToMonoidHom K φ ⟨x⁻¹ * g * x, h⟩ else 0) = _
    congr 1
    exact Finset.sum_congr rfl fun x _ => hinner x
  have hswap : ∑ x : G, ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) =
      (Nat.card H : ℂ) * ∑ z : G, F (z⁻¹ * g * z) := by
    rw [Finset.sum_comm]
    have hy : ∀ y : H, ∑ x : G, F ((x * y)⁻¹ * g * (x * y)) = ∑ z : G, F (z⁻¹ * g * z) :=
      fun y => Equiv.sum_comp (Equiv.mulRight (y : G)) (fun z => F (z⁻¹ * g * z))
    rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  have hcard : Nat.card (K.map H.subtype) = Nat.card K :=
    (Nat.card_congr (subtypeInProof_2 H K).toEquiv).symm
  have hR : subtypeToMonoidHom (K.map H.subtype) (fun z => φ ((subtypeInProof_2 H K).symm z)) g =
      (Nat.card K : ℂ)⁻¹ * ∑ z : G, F (z⁻¹ * g * z) := by
    show (Nat.card (K.map H.subtype) : ℂ)⁻¹ * ∑ z : G, F (z⁻¹ * g * z) = _
    rw [hcard]
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hL, hR, ← Finset.mul_sum, hswap, mul_left_comm, inv_mul_cancel_left₀ hH]

theorem subtypeIdentity_10 (H : Subgroup G) (K : Subgroup H) (ψ : K →* ℂˣ) (g : G) :
    subtypeToMonoidHom H (artinLSeries_3 K ψ) g =
      artinLSeries_3 (K.map H.subtype) (ψ.comp (subtypeInProof_2 H K).symm.toMonoidHom) g :=
  subtypeIdentity_9 H K (fun k => (ψ k : ℂ)) g

end CoeEquivMapOfInjectiveApplyMemMapTheory

theorem SubgroupCondition_5.subtypeToMonoidHom {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {f : H → ℂ}
    (hf : SubgroupCondition_5 f) : SubgroupCondition_5 (subtypeToMonoidHom H f) := by
  obtain ⟨ι, hι, K, ψ, n, hfK⟩ := hf
  refine ⟨ι, hι, fun i => (K i).map H.subtype,
    fun i => (ψ i).comp (CoeEquivMapOfInjectiveApplyMemMapTheory.subtypeInProof_2 H (K i)).symm.toMonoidHom, n, fun g => ?_⟩
  have hfunImpl : f = fun h => ∑ i, (n i : ℂ) * artinLSeries_3 (K i) (ψ i) h := funext hfK
  calc ArtinLSeries.subtypeToMonoidHom H f g
      = ArtinLSeries.subtypeToMonoidHom H (fun h => ∑ i, (n i : ℂ) * artinLSeries_3 (K i) (ψ i) h) g := by rw [hfunImpl]
    _ = ∑ i, (n i : ℂ) * ArtinLSeries.subtypeToMonoidHom H (artinLSeries_3 (K i) (ψ i)) g :=
        CoeEquivMapOfInjectiveApplyMemMapTheory.sumIdentity_494 H _ _ g
    _ = ∑ i, (n i : ℂ) * artinLSeries_3 ((K i).map H.subtype)
          ((ψ i).comp (CoeEquivMapOfInjectiveApplyMemMapTheory.subtypeInProof_2 H (K i)).symm.toMonoidHom) g :=
        Finset.sum_congr rfl fun i _ => by rw [CoeEquivMapOfInjectiveApplyMemMapTheory.subtypeIdentity_10]

end ArtinLSeries
