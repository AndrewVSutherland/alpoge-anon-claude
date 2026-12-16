module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLogCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

open Complex

namespace PeriodPairPrimeCondition_2

lemma aIdentity_116 (Λ : PeriodPair) {a b : ℤ} (h : (a : ℂ) * Λ.ω₁ + b * Λ.ω₂ = 0) :
    a = 0 ∧ b = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (a : ℝ) (b : ℝ) (by simpa [Complex.real_smul] using h)
  exact_mod_cast this

lemma linearIndependentInProof_42 (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) {measureInProof_22 ν₁ α β : ℤ}
    (hdetImpl : measureInProof_22 * β - ν₁ * α = 1) :
    LinearIndependent ℝ ![(measureInProof_22 * Λ.ω₁ + ν₁ * Λ.ω₂) / p, α * Λ.ω₁ + β * Λ.ω₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hValueEqZero_17 : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hDetIdentity_5 : (measureInProof_22 : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast hdetImpl
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep (s / p * measureInProof_22 + t * α)
    (s / p * ν₁ + t * β) (by
      simp only [Complex.real_smul] at hst ⊢
      push_cast
      linear_combination hst)
  have hs : s / p = 0 := by linear_combination β * h₁ - α * h₂ - s / p * hDetIdentity_5
  refine ⟨by simpa [hValueEqZero_17] using hs, ?_⟩
  linear_combination measureInProof_22 * h₂ - ν₁ * h₁ - t * hDetIdentity_5

lemma addIffLattice_2 (Λ : PeriodPair) {p : ℕ} (hp : 0 < p) {measureInProof_22 ν₁ α β : ℤ}
    (hdetImpl : measureInProof_22 * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = measureInProof_22 * Λ.ω₁ + ν₁ * Λ.ω₂) (w : ℂ) :
    (∃ m n : ℤ, m * u + n * (α * Λ.ω₁ + β * Λ.ω₂) = w) ↔
      ∃ k < p, w - k * u ∈ Λ.lattice := by
  constructor
  · rintro ⟨m, n, rfl⟩
    have h₀ : 0 ≤ m % p := Int.emod_nonneg m (by omega)
    have h₁ : m % p < p := Int.emod_lt_of_pos m (by omega)
    have hm : m = m % p + p * (m / p) := by rw [Int.emod_def]; ring
    generalize m % p = r at h₀ h₁ hm
    generalize m / p = q at hm
    refine ⟨r.toNat, by omega, PeriodPair.mem_lattice.mpr ⟨q * measureInProof_22 + n * α, q * ν₁ + n * β, ?_⟩⟩
    have hr : ((r.toNat : ℕ) : ℂ) = r := by exact_mod_cast Int.toNat_of_nonneg h₀
    have hmC : (m : ℂ) = r + p * q := by exact_mod_cast hm
    rw [hr]
    push_cast
    linear_combination (-(q : ℂ)) * hu - u * hmC
  · rintro ⟨k, -, hmem⟩
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
    have hDetIdentity_3 : (measureInProof_22 : ℂ) * β - ν₁ * α = 1 := by exact_mod_cast hdetImpl
    refine ⟨k + p * (a * β - b * α), b * measureInProof_22 - a * ν₁, ?_⟩
    push_cast
    linear_combination (a * β - b * α : ℂ) * hu + (measureInProof_22 * β - ν₁ * α : ℂ) * hab +
      (w - k * u) * hDetIdentity_3

lemma kIdentity_13 (Λ : PeriodPair) {p : ℕ} {measureInProof_22 ν₁ α β : ℤ}
    (hdetImpl : measureInProof_22 * β - ν₁ * α = 1) {u : ℂ} (hu : (p : ℂ) * u = measureInProof_22 * Λ.ω₁ + ν₁ * Λ.ω₂)
    {k k' : ℕ} (hk : k < p) (hk' : k' < p) (hmem : ((k : ℂ) - k') * u ∈ Λ.lattice) : k = k' := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  obtain ⟨ha, hb⟩ := aIdentity_116 Λ (a := p * a - ((k : ℤ) - k') * measureInProof_22)
    (b := p * b - ((k : ℤ) - k') * ν₁) (by
      push_cast
      linear_combination (p : ℂ) * hab + ((k : ℂ) - k') * hu)
  have hdvd : (p : ℤ) ∣ (k : ℤ) - k' :=
    ⟨a * β - b * α, by linear_combination (-β) * ha + α * hb - ((k : ℤ) - k') * hdetImpl⟩
  have habs : |(k : ℤ) - k'| < p := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

lemma addEqNormSq (τ : ℂ) {measureInProof_22 ν₁ α β : ℤ} (hdetImpl : measureInProof_22 * β - ν₁ * α = 1)
    (hD : (measureInProof_22 : ℂ) + ν₁ * τ ≠ 0) :
    (((α : ℂ) + β * τ) / (measureInProof_22 + ν₁ * τ)).im = τ.im / normSq ((measureInProof_22 : ℂ) + ν₁ * τ) := by
  have hN : normSq ((measureInProof_22 : ℂ) + ν₁ * τ) ≠ 0 := normSq_eq_zero.not.mpr hD
  have hDetIdentity_5 : (measureInProof_22 : ℝ) * β - ν₁ * α = 1 := by exact_mod_cast hdetImpl
  rw [div_im]
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zero_mul, sub_zero,
    add_zero, zero_add]
  field_simp
  linear_combination τ.im * hDetIdentity_5

end PeriodPairPrimeCondition_2

open PeriodPairPrimeCondition_2 in
theorem neZeroFieldSimp : PeriodPairPrimeCondition_2 := by
  intro Λ p measureInProof_22 ν₁ α β hp hdetImpl
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set u : ℂ := (measureInProof_22 * Λ.ω₁ + ν₁ * Λ.ω₂) / p with starProjectionInProof
  have hu : (p : ℂ) * u = measureInProof_22 * Λ.ω₁ + ν₁ * Λ.ω₂ := by rw [starProjectionInProof]; field_simp
  refine ⟨⟨u, α * Λ.ω₁ + β * Λ.ω₂, linearIndependentInProof_42 Λ hp.ne_zero hdetImpl⟩, rfl, rfl,
    fun w => ?_, fun k hk k' hk' h => kIdentity_13 Λ hdetImpl hu hk hk' h, ?_⟩
  · rw [PeriodPair.mem_lattice]
    exact addIffLattice_2 Λ hp.pos hdetImpl hu w
  · have hω₁ : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
    set τ := Λ.ω₂ / Λ.ω₁ with hτ
    have hD : (measureInProof_22 : ℂ) + ν₁ * τ ≠ 0 := by
      intro h0
      have h' : (measureInProof_22 : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = 0 := by
        rw [hτ] at h0
        field_simp at h0
        linear_combination h0
      obtain ⟨h₀, h₁⟩ := aIdentity_116 Λ h'
      simp [h₀, h₁] at hdetImpl
    have infinitePlaceInProof_41 : (α * Λ.ω₁ + β * Λ.ω₂) / u = (p : ℝ) * (((α : ℂ) + β * τ) / (measureInProof_22 + ν₁ * τ)) := by
      rw [starProjectionInProof, hτ]
      rw [hτ] at hD
      push_cast
      field_simp
    have hN : 0 < normSq ((measureInProof_22 : ℂ) + ν₁ * τ) := normSq_pos.mpr hD
    change |((α * Λ.ω₁ + β * Λ.ω₂) / u).im| * ‖(measureInProof_22 : ℂ) + ν₁ * τ‖ ^ 2 = p * |τ.im|
    rw [infinitePlaceInProof_41, im_ofReal_mul, addEqNormSq τ hdetImpl hD, Complex.sq_norm, abs_mul, abs_div,
      abs_of_pos hN, Nat.abs_cast]
    field_simp

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory
