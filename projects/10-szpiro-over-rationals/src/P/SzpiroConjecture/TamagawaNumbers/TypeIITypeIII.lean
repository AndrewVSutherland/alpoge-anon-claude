module
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition2

public section

namespace Corollaries

open ConductorCount WeierstrassCurve

private lemma primeInProof_14 : Prime (3 : ℤ_[3]) := by
  simpa using PadicInt.prime_p (p := 3)

private lemma xDivisibility_4 {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) {x : ℤ_[3]}
    (h : (3 : ℤ_[3]) ∣ c * x) : (3 : ℤ_[3]) ∣ x := by
  refine (primeInProof_14.dvd_or_dvd h).resolve_left fun hc' => hc ?_
  have := (PadicInt.pow_p_dvd_int_iff (p := 3) 1 c).mp (by simpa using hc')
  simpa using this

private lemma mulEqPow_72 (W : WeierstrassCurve ℤ_[3]) :
    4 * W.Δ = -W.b₂ ^ 2 * (W.b₂ * W.b₆ - W.b₄ ^ 2) - 32 * W.b₄ ^ 3 - 108 * W.b₆ ^ 2 +
      36 * W.b₂ * W.b₄ * W.b₆ := by
  rw [Δ]
  linear_combination (-W.b₂ ^ 2) * W.b_relation

private lemma powDvdX_10 {W : WeierstrassCurve ℤ_[3]} {x : ℤ_[3]} {k e : ℕ}
    (h : 4 * W.Δ = 3 ^ k * x) (hΔ : (3 : ℤ_[3]) ^ (k + e) ∣ W.Δ) : (3 : ℤ_[3]) ^ e ∣ x := by
  rw [← mul_dvd_mul_iff_left (pow_ne_zero k primeInProof_14.ne_zero), ← pow_add, ← h]
  exact dvd_mul_of_dvd_right hΔ 4

private lemma powDivisibility_106 {β γ δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -3 * β ^ 2 * (β * δ - γ ^ 2) - 32 * γ ^ 3 - 36 * δ ^ 2 + 36 * β * γ * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨g, rfl⟩ : 3 ∣ γ := primeInProof_14.dvd_of_dvd_pow (n := 3) (xDivisibility_4
    (c := 32) (by norm_num) ⟨-β ^ 2 * (β * δ - γ ^ 2) - 12 * δ ^ 2 + 12 * β * γ * δ - 9 * k,
      by push_cast; linear_combination -hk⟩)
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 4 * δ ^ 2 + 12 * β * g * δ - 3 * k,
        mul_left_cancel₀ primeInProof_14.ne_zero (by linear_combination -hk)⟩
    exact primeInProof_14.dvd_of_dvd_pow ((primeInProof_14.dvd_or_dvd h).resolve_right hδ)
  refine hδ (primeInProof_14.dvd_of_dvd_pow (n := 2) (xDivisibility_4 (c := 4) (by norm_num)
    ⟨-3 * b ^ 3 * δ + 9 * b ^ 2 * g ^ 2 - 32 * g ^ 3 + 12 * b * g * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma powDivisibility_83 {β γ δ : ℤ_[3]} (hγ : ¬ 3 ∣ γ) :
    ¬ (3 : ℤ_[3]) ^ 4 ∣
      -9 * β ^ 3 * δ + 3 * β ^ 2 * γ ^ 2 - 32 * γ ^ 3 - 324 * δ ^ 2 + 108 * β * γ * δ := by
  rintro ⟨k, hk⟩
  exact hγ (primeInProof_14.dvd_of_dvd_pow (n := 3) (xDivisibility_4 (c := 32) (by norm_num)
    ⟨-3 * β ^ 3 * δ + β ^ 2 * γ ^ 2 - 108 * δ ^ 2 + 36 * β * γ * δ - 27 * k,
      by push_cast; linear_combination -hk⟩))

private lemma powDivisibility_87 {β g δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -β ^ 3 * δ + 3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 36 * δ ^ 2 + 36 * β * g * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨β ^ 2 * g ^ 2 - 32 * g ^ 3 - 12 * δ ^ 2 + 12 * β * g * δ - 9 * k,
        by linear_combination -hk⟩
    exact primeInProof_14.dvd_of_dvd_pow ((primeInProof_14.dvd_or_dvd h).resolve_right hδ)
  obtain ⟨h, rfl⟩ : 3 ∣ g := primeInProof_14.dvd_of_dvd_pow (n := 3) (xDivisibility_4
    (c := 32) (by norm_num) ⟨-3 * b ^ 3 * δ + 3 * b ^ 2 * g ^ 2 - 4 * δ ^ 2 + 12 * b * g * δ -
      3 * k, by push_cast; exact mul_left_cancel₀ primeInProof_14.ne_zero (by linear_combination -hk)⟩)
  refine hδ (primeInProof_14.dvd_of_dvd_pow (n := 2) (xDivisibility_4 (c := 4) (by norm_num)
    ⟨-b ^ 3 * δ + 9 * b ^ 2 * h ^ 2 - 96 * h ^ 3 + 12 * b * h * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma typeIIInProof_2 : WeierstrassCurveIsTateFormCondition 3 .typeII 6 := by
  intro W hW
  simp only [IsTateFormImpl, HasCuspAtOrigin, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨β, h₂⟩⟩, hHahnSeriesIdentity_4⟩ := hW
  have hδ : ¬ (3 : ℤ_[3]) ∣ 3 * x₃ ^ 2 + 4 * x₆ := by
    rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := xDivisibility_4 (c := 4) (x := x₆) (by norm_num)
      ⟨k - x₃ ^ 2, by push_cast; linear_combination hk⟩
    exact hHahnSeriesIdentity_4 ⟨m, by rw [h₆]; ring⟩
  exact fun hΔ => powDivisibility_106 (β := β) (γ := 2 * x₄ + W.a₁ * x₃) hδ
    (powDvdX_10 (k := 3) (by rw [mulEqPow_72, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma typeIIIInProof : WeierstrassCurveIsTateFormCondition 3 .typeIII 7 := by
  intro W hW
  simp only [IsTateFormImpl, HasCuspAtOrigin, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, hNormLtOne_3⟩ := hW
  have hγ : ¬ (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    rintro ⟨g, hg⟩
    have h₈ : 4 * W.b₈ = 3 ^ 3 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) := by
      rw [b_relation, b₄, b₆, h₂, h₃, h₄, h₆]
      linear_combination (-9 * (2 * x₄ + W.a₁ * x₃ + 3 * g)) * hg
    exact hNormLtOne_3 ⟨7 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) - W.b₈, by linear_combination 7 * h₈⟩
  exact fun hΔ => powDivisibility_83 (β := β) (δ := x₃ ^ 2 + 4 * y₆) hγ
    (powDvdX_10 (k := 3) (by rw [mulEqPow_72, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma typeIVInProof_2 : WeierstrassCurveIsTateFormCondition 3 .typeIV 8 := by
  intro W hW
  simp only [IsTateFormImpl, HasCuspAtOrigin, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, ⟨z, h₈⟩, hNormLtOne_2⟩ := hW
  have hPowIdentity_113 : W.b₆ = 9 * (x₃ ^ 2 + 4 * y₆) := by
    rw [b₆, h₃, h₆]
    ring
  have hδ : ¬ (3 : ℤ_[3]) ∣ x₃ ^ 2 + 4 * y₆ := fun ⟨m, hm⟩ =>
    hNormLtOne_2 ⟨m, by rw [hPowIdentity_113]; linear_combination 9 * hm⟩
  obtain ⟨g, hg⟩ : (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    refine primeInProof_14.dvd_of_dvd_pow (n := 2) ⟨β * (x₃ ^ 2 + 4 * y₆) - 4 * z, ?_⟩
    have := W.b_relation
    rw [b₄, hPowIdentity_113, h₂, h₃, h₄, h₈] at this
    exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination this)
  have hNormLtOne : W.b₄ = 9 * g := by
    rw [b₄, h₃, h₄]
    linear_combination 3 * hg
  exact fun hΔ => powDivisibility_87 (β := β) (g := g) hδ
    (powDvdX_10 (k := 5) (by rw [mulEqPow_72, hNormLtOne, hPowIdentity_113, h₂]; ring) hΔ)

theorem typeIITypeIII : TypeIITypeIIICondition :=
  ⟨typeIIInProof_2, typeIIIInProof, typeIVInProof_2⟩

end Corollaries
