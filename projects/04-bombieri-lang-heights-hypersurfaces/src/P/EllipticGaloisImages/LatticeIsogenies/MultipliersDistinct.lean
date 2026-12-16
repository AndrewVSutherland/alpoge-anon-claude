module
public import P.EllipticGaloisImages.LatticeIsogenies.Multipliers
public import P.EllipticGaloisImages.LatticeIsogenies.LatticePos
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP

@[expose] public section

namespace Corollaries

theorem multipliersDistinct {L₁ L₂ : PeriodPair}
    (hend : ∀ γ : ℂ, (∀ ω ∈ L₁.lattice, γ * ω ∈ L₁.lattice) → ∃ n : ℤ, γ = n) {α : ℂ}
    (hα : α ∈ multipliersInProof L₁ L₂) (hα0 : α ≠ 0) :
    ∃ β₀ ∈ multipliersInProof L₁ L₂, β₀ ≠ 0 ∧ ∀ β ∈ multipliersInProof L₁ L₂, ∃ n : ℤ, β = n * β₀ := by
  obtain ⟨L', hL', -⟩ := latticeEqWeierstrassP L₂ hα0
  obtain ⟨n, hn, hltImpl⟩ := latticePos (L := L₁) (L' := L') fun ω hω ↦
    (hL' ω).mpr (hα ω hω)
  have hn0Impl : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set u : ℂ := α / n with hu
  have hu0 : u ≠ 0 := div_ne_zero hα0 hn0Impl
  have hint : ∀ β ∈ multipliersInProof L₁ L₂, ∃ k : ℤ, β = k * u := by
    intro β hβ
    obtain ⟨k, hk⟩ := hend (n * β / α) fun ω hω ↦ by
      have hmem : β * ω / α ∈ L'.lattice := (hL' _).mpr (by
        rw [mul_div_cancel₀ _ hα0]; exact hβ ω hω)
      have := hltImpl _ hmem
      rwa [show (n : ℂ) * β / α * ω = n * (β * ω / α) by ring]
    refine ⟨k, ?_⟩
    rw [← hk, hu]
    field_simp
  let f : ℤ →+ ℂ := (AddMonoidHom.mulRight u).comp (Int.castAddHom ℂ)
  have hf : ∀ k : ℤ, f k = k * u := fun k ↦ rfl
  obtain ⟨k₀, hk₀⟩ := Int.subgroup_cyclic ((multipliersInProof L₁ L₂).comap f)
  rw [← AddSubgroup.zmultiples_eq_closure] at hk₀
  have hMultipliersEqAddSubgroup : k₀ ∈ (multipliersInProof L₁ L₂).comap f := hk₀ ▸ AddSubgroup.mem_zmultiples k₀
  refine ⟨k₀ * u, by simpa [hf] using hMultipliersEqAddSubgroup, ?_, ?_⟩
  · refine mul_ne_zero ?_ hu0
    rintro h0
    have hMultipliersEqBy : (n : ℤ) ∈ (multipliersInProof L₁ L₂).comap f := by
      rw [AddSubgroup.mem_comap, hf]
      have : ((n : ℤ) : ℂ) * u = α := by rw [hu]; push_cast; field_simp
      rwa [this]
    rw [hk₀, Int.cast_eq_zero.mp h0, AddSubgroup.mem_zmultiples_iff] at hMultipliersEqBy
    obtain ⟨m, hm⟩ := hMultipliersEqBy
    simp at hm
    omega
  · intro β hβ
    obtain ⟨k, rfl⟩ := hint β hβ
    have hRangeEqMemRange : k ∈ (multipliersInProof L₁ L₂).comap f := by simpa [hf] using hβ
    rw [hk₀, AddSubgroup.mem_zmultiples_iff] at hRangeEqMemRange
    obtain ⟨m, rfl⟩ := hRangeEqMemRange
    exact ⟨m, by push_cast [smul_eq_mul]; ring⟩

end Corollaries
