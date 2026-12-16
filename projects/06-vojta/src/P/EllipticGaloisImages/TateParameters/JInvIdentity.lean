module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private noncomputable def latticeInProof_9 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) : M.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).1 l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).2 (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (by simp [hc])
  right_inv l := Subtype.ext (by simp [hc])

private lemma powIdentity_178 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (n : ℕ) :
    L.G n = (c ^ n)⁻¹ * M.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (latticeInProof_9 L M c hc h).tsum_eq, ← tsum_mul_left]
  congr 1 with l
  simp [latticeInProof_9, mul_pow]
  ring

private lemma periodPairIffLattice (Λ : PeriodPair) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hω : Λ.ω₂ ≠ 0) (x : ℂ) : x ∈ (periodPair_3 τ).lattice ↔ Λ.ω₂ * x ∈ Λ.lattice := by
  simp only [PeriodPair.mem_lattice, periodPair_3, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hτ]
    field_simp
    ring
  · rintro ⟨m, n, e⟩
    refine ⟨n, m, mul_left_cancel₀ hω ?_⟩
    rw [← e, hτ]
    field_simp
    ring


theorem jInvIdentity (hJImpl : PeriodPairCondition) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0)
    (Λ : PeriodPair) (hΛ : CorollariesCondition_2 W Λ) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    modularFormDiscriminant τ = jInv W := by
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := periodPairIffLattice Λ τ hτ hω
  have h4 := powIdentity_178 Λ (periodPair_3 τ) Λ.ω₂ hω h 4
  have h6Impl := powIdentity_178 Λ (periodPair_3 τ) Λ.ω₂ hω h 6
  obtain ⟨h2, h3⟩ := hΛ
  have hc4Impl : W.c₄ = (Λ.ω₂ ^ 4)⁻¹ * periodPair_6 τ := by
    have e : W.c₄ = 12 * Λ.g₂ := by rw [h2]; ring
    rw [e, PeriodPair.g₂, h4, periodPair_6, PeriodPair.g₂]
    ring
  have hc6Impl : W.c₆ = (Λ.ω₂ ^ 6)⁻¹ * periodPair_8 τ := by
    have e : W.c₆ = 216 * Λ.g₃ := by rw [h3]; ring
    rw [e, PeriodPair.g₃, h6Impl, periodPair_8, PeriodPair.g₃]
    ring
  have hD : W.Δ = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * periodPair_5 τ := by
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [W.c_relation, hc4Impl, hc6Impl, periodPair_5]
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  rw [← hJImpl τ, periodPair_7, jInv, hD, hc4Impl, mul_pow, mul_div_mul_left _ _ hk]

end Corollaries
