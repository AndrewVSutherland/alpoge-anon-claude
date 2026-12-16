module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma weierstrassCurveEqMul (A B : ℤ) : (shortWeierstrass A B).c₄ = -48 * A := by
  simp [shortWeierstrass, c₄, b₂, b₄]
  ring

private lemma weierstrassCurveEqMul_6 (A B : ℤ) : (shortWeierstrass A B).c₆ = -864 * B := by
  simp [shortWeierstrass, c₆, b₂, b₄, b₆]
  ring

private lemma powIdentity_203 (A B : ℤ) : (shortWeierstrass A B).Δ = -16 * negCubicDiscr A B := by
  simp [shortWeierstrass, negCubicDiscr, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma normEqOne_46 (hp : 5 ≤ p) (a b : ℕ) :
    ‖((2 ^ a * 3 ^ b : ℕ) : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  exact .mul_right (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega)))
    (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_three).2 (by omega)))

private lemma normBoundInProof_161 {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)

private lemma powDvdX_9 {x : ℤ_[p]} {n : ℕ} (hx : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ_[p]) ^ n ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg,
    zpow_natCast, ← inv_pow]

private lemma powDvdK {k : ℤ} {n : ℕ} (hk : ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ) ^ n ∣ k := by
  rwa [← Padic.norm_int_le_pow_iff_dvd, zpow_neg, zpow_natCast, ← inv_pow]

private lemma uNePow {A B : ℤ} {W : WeierstrassCurve ℤ_[p]}
    (hW : IsModelOf W ((shortWeierstrass A B).baseChange ℚ_[p])) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ (W.c₄ : ℚ_[p]) = u ^ 4 * (-48 * A) ∧
      (W.c₆ : ℚ_[p]) = u ^ 6 * (-864 * B) ∧ (W.Δ : ℚ_[p]) = u ^ 12 * (-16 * negCubicDiscr A B) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨_, (C.u⁻¹).ne_zero, ?_, ?_, ?_⟩
  · have h := congrArg c₄ hC
    rw [variableChange_c₄, baseChange, baseChange, map_c₄, map_c₄, weierstrassCurveEqMul] at h
    simpa using h.symm
  · have h := congrArg c₆ hC
    rw [variableChange_c₆, baseChange, baseChange, map_c₆, map_c₆, weierstrassCurveEqMul_6] at h
    simpa using h.symm
  · have h := congrArg Δ hC
    rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ, powIdentity_203] at h
    simpa using h.symm

private lemma componentCountEqValuation (iffInProof_4 : PrimeWeierstrassCurveCondition_16) (hp : 5 ≤ p) {A B : ℤ}
    (hred : CorollariesConductorCountCondition p A B) (hD : negCubicDiscr A B ≠ 0) {W : WeierstrassCurve ℤ_[p]}
    {κ : KodairaSymbol} (hW : IsModelOf W ((shortWeierstrass A B).baseChange ℚ_[p]))
    (hκ : IsTateFormImpl W κ) : corollariesInProof_14 p A B + κ.componentCountImpl = W.Δ.valuation + 1 := by
  obtain ⟨u, hu, hc₄, hValueNeZero_19, hΔ⟩ := uNePow hW
  have weierstrassCurve_32 : W.Δ ≠ 0 := fun h ↦ by simp [h, hu, hD] at hΔ
  have hNormIdentity_24 : ‖(48 : ℚ_[p])‖ = 1 := by simpa using normEqOne_46 hp 4 1
  have hNormIdentity_44 : ‖(864 : ℚ_[p])‖ = 1 := by simpa using normEqOne_46 hp 5 3
  have hNormIdentity_42 : ‖(16 : ℚ_[p])‖ = 1 := by simpa using normEqOne_46 hp 4 0
  have hNormIdentity_40 : ‖(W.c₄ : ℚ_[p])‖ = ‖u‖ ^ 4 * ‖(A : ℚ_[p])‖ := by simp [hc₄, hNormIdentity_24]
  have hNormIdentity_41 : ‖(W.c₆ : ℚ_[p])‖ = ‖u‖ ^ 6 * ‖(B : ℚ_[p])‖ := by simp [hValueNeZero_19, hNormIdentity_44]
  have hPowBound_105 : ‖(W.Δ : ℚ_[p])‖ = ‖u‖ ^ 12 * ‖(negCubicDiscr A B : ℚ_[p])‖ := by simp [hΔ, hNormIdentity_42]
  obtain ⟨-, h₀, h₁, h₂⟩ := iffInProof_4 p hp W κ weierstrassCurve_32 hκ
  rcases lt_trichotomy ‖u‖ 1 with hlt | heq | hgt
  · have hu' := normBoundInProof_161 hlt
    refine absurd ⟨powDvdX_9 ?_, powDvdX_9 ?_⟩ (iffInProof_4 p hp W κ weierstrassCurve_32 hκ).1
    · rw [hNormIdentity_40]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one A)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 4)
    · rw [hPowBound_105]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 12)
  · have hMvPolynomialIdentity_20 : (p : ℤ_[p]) ∣ W.Δ ↔ (p : ℤ) ∣ negCubicDiscr A B := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, hPowBound_105, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have hBaseChangeIff : (p : ℤ_[p]) ∣ W.c₄ ↔ (p : ℤ) ∣ A := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, hNormIdentity_40, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h₅ : ¬ p < 5 := by omega
    simp only [corollariesInProof_14, h₅, ↓reduceIte]
    split_ifs with hAdjoinMembership hLamMembership
    · exact h₂ (hMvPolynomialIdentity_20.2 hAdjoinMembership) (hBaseChangeIff.2 hLamMembership)
    · exact h₁ (hMvPolynomialIdentity_20.2 hAdjoinMembership) (mt hBaseChangeIff.1 hLamMembership)
    · exact (zero_add _).trans (h₀ (mt hMvPolynomialIdentity_20.1 hAdjoinMembership))
  · have hu' : ‖u⁻¹‖ ≤ (p : ℝ)⁻¹ :=
      normBoundInProof_161 (by simpa using inv_lt_one_of_one_lt₀ hgt)
    have hbound {x : ℚ_[p]} {y : ℤ} {n : ℕ} (hx : ‖x‖ ≤ 1) (h : ‖x‖ = ‖u‖ ^ n * ‖(y : ℚ_[p])‖) :
        ‖(y : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
      have : ‖(y : ℚ_[p])‖ = ‖u⁻¹‖ ^ n * ‖x‖ := by
        rw [h, norm_inv, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hu))]
      rw [this]
      exact (mul_le_of_le_one_right (by positivity) hx).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' n)
    exact (hred ⟨powDvdK (hbound (PadicInt.norm_le_one W.c₄) hNormIdentity_40),
      powDvdK (hbound (PadicInt.norm_le_one W.c₆) hNormIdentity_41)⟩).elim

theorem primeKey : PrimeConditionCondition_29 := by
  intro hcovInProof_2 iffInProof_4 p hp hPBound A B hred hD
  have : Fact p.Prime := ⟨hp⟩
  have key {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol} :=
    componentCountEqValuation (W := W) (κ := κ) iffInProof_4 hPBound hred hD
  have hE : ((shortWeierstrass A B).baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [baseChange, map_Δ, powIdentity_203]
    simpa using hD
  obtain ⟨W, κ, hW, hκ⟩ := hcovInProof_2 p _ hE
  have hmem : corollariesInProof_14 p A B ∈ oggValues ((shortWeierstrass A B).baseChange ℚ_[p]) :=
    ⟨W, κ, hW, hκ, key hW hκ⟩
  obtain ⟨W', κ', hW', hκ', hf⟩ := Nat.sInf_mem ⟨_, hmem⟩
  simp only [primeHaveI, hp, ↓reduceDIte]
  exact Nat.add_right_cancel (hf.trans (key hW' hκ').symm)

end Corollaries.ConductorCount
