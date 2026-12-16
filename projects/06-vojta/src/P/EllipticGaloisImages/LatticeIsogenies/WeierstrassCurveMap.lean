module
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassPIdentity2
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP
public import P.EllipticGaloisImages.LatticeIsogenies.LEqWeierstrassP
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsLatticeCondition

@[expose] public section

namespace Corollaries

private theorem hsSumCoeSortEq (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : LatticeCondition L L' s) (hs'' : LatticeCondition M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [weierstrassPIdentity_2 hs'', weierstrassPIdentity_2 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [weierstrassPIdentity_3 hs'', weierstrassPIdentity_3 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

theorem weierstrassCurveMap (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) : NumberFieldWeierstrassCurveCondition_116 := by
  intro F _ _ W₁ W₂ σ α τ hΔ₁ hValueNeZero_20 ⟨L₁, L₂, hL₁, hL₂, hmul⟩
  have hHsInProof : (W₁.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ₁
  have hHsInProof_2 : (W₂.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hValueNeZero_20
  obtain ⟨M₁, hM₁⟩ := hU _ hHsInProof
  rcases eq_or_ne α 0 with rfl | hα
  · obtain ⟨M₂, hM₂⟩ := hU _ hHsInProof_2
    refine ⟨M₁, M₂, hM₁, hM₂, fun ω _ => ?_⟩
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', hLatticeIff_4, hMulIdentity_154, hHsInProof_12, -⟩ := latticeEqWeierstrassP L₂ hα
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω => (hLatticeIff_4 ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := existsLatticeCondition hle
  rw [← WeierstrassCurve.map_map] at hM₁
  obtain ⟨L'', s'', hs'', e, he⟩ := lEqWeierstrassP hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  have hEqInProof_51 : τ α ≠ 0 := (map_ne_zero _).2 hα
  have h₂ : M₁.g₂ = τ L₁.g₂ := by
    rw [hM₁.1, hL₁.1, WeierstrassCurve.map_c₄, map_div₀, map_ofNat]
    rfl
  have h₃ : M₁.g₃ = τ L₁.g₃ := by
    rw [hM₁.2, hL₁.2, WeierstrassCurve.map_c₆, map_div₀, map_ofNat]
    rfl
  obtain ⟨hHsInProof_11, hHsInProof_8⟩ := hsSumCoeSortEq (τ : ℂ →+* ℂ) hs hs'' e
    (fun t => (he t).1) h₂ h₃
  obtain ⟨M₂, hLInvNeZero, hLInvNeZero_2, hLInvNeZero_3, -⟩ := latticeEqWeierstrassP L'' (inv_ne_zero hEqInProof_51)
  rw [WeierstrassCurve.map_map] at hM₁
  refine ⟨M₁, M₂, hM₁, ⟨?_, ?_⟩, fun ω hω => ?_⟩
  · rw [hLInvNeZero_2, hHsInProof_11, hMulIdentity_154, hL₂.1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [hLInvNeZero_3, hHsInProof_8, hHsInProof_12, hL₂.2, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [hLInvNeZero, ← mul_assoc, inv_mul_cancel₀ hEqInProof_51, one_mul]
    exact hs''.1 hω

end Corollaries
