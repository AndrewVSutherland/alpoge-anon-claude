module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def corollariesInProof_166 (Φ : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := Φ (γ • τ) - Φ τ

theorem gamma0MemZModLe {M N : ℕ} (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro γ hγ
  rw [Gamma0_mem] at hγ ⊢
  simpa using congrArg (ZMod.castHom h (ZMod M)) hγ

theorem gamma1MemH1Le {M N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro γ hγ
  rw [Gamma1_mem] at hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · have h1Impl := congrArg (ZMod.castHom h (ZMod M)) h1
    rwa [map_intCast, map_one] at h1Impl
  · have h2' := congrArg (ZMod.castHom h (ZMod M)) h2
    rwa [map_intCast, map_one] at h2'
  · simpa using congrArg (ZMod.castHom h (ZMod M)) h3

theorem mulEqAdd_27 {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, corollariesInProof_166 Φ γ τ = corollariesInProof_166 Φ γ τ') {γ₁ : SL(2, ℤ)} (h₁ : γ₁ ∈ Γ)
    (γ₂ : SL(2, ℤ)) (τ : ℍ) : corollariesInProof_166 Φ (γ₁ * γ₂) τ = corollariesInProof_166 Φ γ₁ τ + corollariesInProof_166 Φ γ₂ τ := by
  have h := hΦ γ₁ h₁ (γ₂ • τ) τ
  simp only [corollariesInProof_166, mul_smul] at h ⊢
  linear_combination h

theorem powEqMul_32 {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, corollariesInProof_166 Φ γ τ = corollariesInProof_166 Φ γ τ') {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (n : ℤ)
    (τ : ℍ) : corollariesInProof_166 Φ (γ ^ n) τ = n * corollariesInProof_166 Φ γ τ := by
  have hinv : corollariesInProof_166 Φ γ⁻¹ τ = -corollariesInProof_166 Φ γ τ := by
    have h := mulEqAdd_27 hΦ hγ γ⁻¹ τ
    rw [mul_inv_cancel, show corollariesInProof_166 Φ 1 τ = 0 by simp [corollariesInProof_166]] at h
    linear_combination -h
  induction n using Int.induction_on with
  | zero => simp [corollariesInProof_166]
  | succ k ih =>
    rw [zpow_add_one, mulEqAdd_27 hΦ (zpow_mem hγ _), ih]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, mulEqAdd_27 hΦ (zpow_mem hγ _), ih, hinv]
    push_cast
    ring

theorem sumIdentity_416 {Φ : ℍ → ℂ} {Γ H : Subgroup SL(2, ℤ)} (hH : H ≤ Γ)
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, corollariesInProof_166 Φ γ τ = corollariesInProof_166 Φ γ τ') {ι : Type*} (s : Finset ι)
    (g : ι → SL(2, ℤ)) (hg : ∀ i ∈ s, g i ∈ H) :
    ∃ g' ∈ H, ∀ τ : ℍ, corollariesInProof_166 Φ g' τ = ∑ i ∈ s, corollariesInProof_166 Φ (g i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem H, fun τ => by simp [corollariesInProof_166]⟩
  | @insert i s hi ih =>
    obtain ⟨g', hg', hτ⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hgi := hg i (Finset.mem_insert_self i s)
    refine ⟨g i * g', mul_mem hgi hg', fun τ => ?_⟩
    rw [mulEqAdd_27 hΦ (hH hgi), hτ, Finset.sum_insert hi]

end Corollaries
