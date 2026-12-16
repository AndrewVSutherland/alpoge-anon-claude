module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma periodPairEqOne (τ : ℍ) : (periodPair_3 τ).ω₁ = 1 := rfl

private lemma periodPairIdentity_17 (τ : ℍ) : (periodPair_3 τ).ω₂ = τ := rfl

private lemma mulMemLattice_3 {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {ω : ℂ} (hω : ω ∈ L.lattice) : α * ω ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  have e : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ m h₁) (Submodule.smul_mem _ n h₂)

private lemma powIdentity_689 {L : PeriodPair} {α β : ℂ} (hαβ : α * β = 1)
    (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) (hβ : ∀ ω ∈ L.lattice, β * ω ∈ L.lattice)
    (n : ℕ) : L.G n = (α ^ n)⁻¹ * L.G n := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l
        rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l
        rw [← mul_assoc, hαβ, one_mul]) }
  calc L.G n = ∑' l : L.lattice, (((e l : L.lattice) : ℂ) ^ n)⁻¹ :=
        (e.tsum_eq fun l : L.lattice => ((l : ℂ) ^ n)⁻¹).symm
    _ = ∑' l : L.lattice, (α ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹ := by
        refine tsum_congr fun l => ?_
        change ((α * l) ^ n)⁻¹ = _
        rw [mul_pow, mul_inv]
    _ = (α ^ n)⁻¹ * L.G n := tsum_mul_left

private noncomputable def sqrtInProof_20 : ℍ :=
  ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, by
    change 0 < Real.sqrt 3 / 2
    positivity⟩

private lemma sqrtIdentity_22 : (sqrtInProof_20 : ℂ) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

private lemma sqrtIdentity_19 : (sqrtInProof_20 : ℂ) ^ 2 = -1 - sqrtInProof_20 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [sqrtIdentity_22, pow_two]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [sqrtIdentity_22, pow_two]
    ring

private lemma sqrtMemPeriodPair :
    ∀ ω ∈ (periodPair_3 sqrtInProof_20).lattice,
      (sqrtInProof_20 : ℂ) * ω ∈ (periodPair_3 sqrtInProof_20).lattice := fun _ hω =>
  mulMemLattice_3
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [periodPairEqOne, periodPairIdentity_17]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, -1, by
      rw [periodPairEqOne, periodPairIdentity_17]; push_cast
      linear_combination (-1 : ℂ) * sqrtIdentity_19⟩) hω

private lemma periodPairEqZero_9 : (periodPair_3 sqrtInProof_20).G 4 = 0 := by
  set ρ : ℂ := (sqrtInProof_20 : ℂ) with hMaxSqrtEqMax
  have hρ : ρ ^ 2 = -1 - ρ := sqrtIdentity_19
  have hβ : ∀ ω ∈ (periodPair_3 sqrtInProof_20).lattice,
      (-1 - ρ) * ω ∈ (periodPair_3 sqrtInProof_20).lattice := fun _ hω =>
    mulMemLattice_3
      (PeriodPair.mem_lattice.2 ⟨-1, -1, by rw [periodPairEqOne, periodPairIdentity_17]; push_cast; ring⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by
        rw [periodPairEqOne, periodPairIdentity_17]; push_cast
        linear_combination hρ⟩) hω
  have h := powIdentity_689 (α := ρ) (by linear_combination (-1 : ℂ) * hρ)
    sqrtMemPeriodPair hβ 4
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ sqrtInProof_20.ne_zero)] at h
  have h1 : ρ - 1 ≠ 0 := by
    intro h0
    have himImpl := congrArg Complex.im h0
    simp [hMaxSqrtEqMax, sqrtIdentity_22] at himImpl
  have h2 : (ρ - 1) * (periodPair_3 sqrtInProof_20).G 4 = 0 := by
    linear_combination h - (ρ ^ 2 - ρ) * (periodPair_3 sqrtInProof_20).G 4 * hρ
  exact (mul_eq_zero.1 h2).resolve_left h1

private lemma mulMemPeriodPair_2 :
    ∀ ω ∈ (periodPair_3 UpperHalfPlane.I).lattice,
      Complex.I * ω ∈ (periodPair_3 UpperHalfPlane.I).lattice := fun _ hω =>
  mulMemLattice_3
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [periodPairEqOne, periodPairIdentity_17]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, 0, by simp [periodPairEqOne, periodPairIdentity_17]⟩) hω

private lemma periodPairEqZero_8 : (periodPair_3 UpperHalfPlane.I).G 6 = 0 := by
  have hβ : ∀ ω ∈ (periodPair_3 UpperHalfPlane.I).lattice,
      (-Complex.I) * ω ∈ (periodPair_3 UpperHalfPlane.I).lattice := fun _ hω =>
    mulMemLattice_3
      (PeriodPair.mem_lattice.2 ⟨0, -1, by simp [periodPairEqOne, periodPairIdentity_17]⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by simp [periodPairEqOne, periodPairIdentity_17]⟩) hω
  have h := powIdentity_689 (α := Complex.I) (by simp) mulMemPeriodPair_2 hβ 6
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ Complex.I_ne_zero)] at h
  linear_combination (-1 / 2 : ℂ) * h + (1 / 2 : ℂ) * (periodPair_3 UpperHalfPlane.I).G 6 *
    (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq

private lemma addNeZero_20 (g : SL(2, ℤ)) (τ : ℍ) : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
  have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  intro h0
  have himImpl := congrArg Complex.im h0
  have hreImpl := congrArg Complex.re h0
  simp [τ.im_ne_zero] at himImpl hreImpl
  simp [himImpl] at hreImpl
  rw [himImpl, hreImpl] at hdetImpl
  simp at hdetImpl

private lemma addIdentity_810 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma periodPairIff_2 (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (periodPair_3 (g • τ)).lattice ↔
      ((g 1 0 : ℂ) * τ + g 1 1) * x ∈ (periodPair_3 τ).lattice := by
  have hdetImpl : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    exact_mod_cast h
  have hμ := addNeZero_20 g τ
  have hLamBound_5 := addIdentity_810 g τ
  simp only [PeriodPair.mem_lattice, periodPairEqOne, periodPairIdentity_17, hLamBound_5]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    push_cast
    field_simp
    ring
  · rintro ⟨m, n, h⟩
    refine ⟨m * g 0 0 - n * g 0 1, n * g 1 1 - m * g 1 0, ?_⟩
    have hx : x = (m * 1 + n * (τ : ℂ)) / ((g 1 0 : ℂ) * τ + g 1 1) := by
      rw [h]; field_simp
    rw [hx]
    push_cast
    field_simp
    linear_combination (m + n * (τ : ℂ)) * hdetImpl

private lemma sqrtNeUpperHalfPlane (g : SL(2, ℤ)) : g • sqrtInProof_20 ≠ UpperHalfPlane.I := by
  intro hg
  have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have h := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [addIdentity_810, UpperHalfPlane.coe_I] at h
  rw [div_eq_iff (addNeZero_20 g sqrtInProof_20)] at h
  have hreImpl := congrArg Complex.re h
  have himImpl := congrArg Complex.im h
  simp [sqrtIdentity_22] at hreImpl himImpl
  have hirr := (irrational_iff_ne_rational _).1 (by simpa using Nat.prime_three.irrational_sqrt)
  have hc : g 1 0 = 0 := by
    by_contra hc
    apply hirr (g 0 0 - 2 * g 0 1) (g 1 0) hc
    field_simp
    push_cast
    linarith
  have ha : g 0 0 = 0 := by
    by_contra ha
    apply hirr (2 * g 1 1 - g 1 0) (g 0 0) ha
    field_simp
    push_cast
    linarith
  rw [ha, hc] at hdetImpl
  simp at hdetImpl

private lemma sqrtEqZero (hJImpl : PeriodPairCondition) : modularFormDiscriminant sqrtInProof_20 = 0 := by
  rw [← hJImpl, periodPair_7, periodPair_6, PeriodPair.g₂, periodPairEqZero_9]
  simp

private lemma upperHalfPlaneIdentity (hF : CorollariesCondition) (hJImpl : PeriodPairCondition) : modularFormDiscriminant UpperHalfPlane.I = 1728 := by
  have hValueNeZero_19 : periodPair_8 UpperHalfPlane.I = 0 := by
    rw [periodPair_8, PeriodPair.g₃, periodPairEqZero_8]
    simp
  by_cases hc₄ : periodPair_6 UpperHalfPlane.I = 0
  · exfalso
    have h0 : modularFormDiscriminant sqrtInProof_20 = modularFormDiscriminant UpperHalfPlane.I := by
      rw [sqrtEqZero hJImpl, ← hJImpl, periodPair_7, hc₄]
      simp
    obtain ⟨g, hg⟩ := (hF.2 sqrtInProof_20 UpperHalfPlane.I).1 h0
    exact sqrtNeUpperHalfPlane g hg
  · rw [← hJImpl, periodPair_7, periodPair_5, hValueNeZero_19]
    field_simp
    ring

theorem periodPairNeN (hF : CorollariesCondition) (hJImpl : PeriodPairCondition) (τ : ℍ)
    (hj : modularFormDiscriminant τ = 0 ∨ modularFormDiscriminant τ = 1728) :
    ∃ α : ℂ, (∀ ω ∈ (periodPair_3 τ).lattice, α * ω ∈ (periodPair_3 τ).lattice) ∧ ∀ n : ℤ, α ≠ n := by
  obtain ⟨τ₀, α, isSymmInProof_32, hα, hPowBound_88⟩ : ∃ τ₀ : ℍ, ∃ α : ℂ, modularFormDiscriminant τ₀ = modularFormDiscriminant τ ∧
      (∀ ω ∈ (periodPair_3 τ₀).lattice, α * ω ∈ (periodPair_3 τ₀).lattice) ∧ ∀ n : ℤ, α ≠ n := by
    rcases hj with h | h
    · refine ⟨sqrtInProof_20, sqrtInProof_20, by rw [sqrtEqZero hJImpl, h],
        sqrtMemPeriodPair, fun n hn => ?_⟩
      have himImpl := congrArg Complex.im hn
      simp [sqrtIdentity_22] at himImpl
    · refine ⟨UpperHalfPlane.I, Complex.I, by rw [upperHalfPlaneIdentity hF hJImpl, h], mulMemPeriodPair_2, fun n hn => ?_⟩
      simpa using congrArg Complex.im hn
  obtain ⟨g, rfl⟩ := (hF.2 τ₀ τ).1 isSymmInProof_32
  refine ⟨α, fun ω hω => ?_, hPowBound_88⟩
  rw [periodPairIff_2] at hω ⊢
  rw [mul_left_comm]
  exact hα _ hω

end Corollaries
