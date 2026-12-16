module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma minDiscOrdEqZero {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hint : IntegralAt v W) (h : v.valuation F W.Δ = 1) : minDiscOrd v W = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
    simp only [DivAt, h, not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega⟩)

private lemma divAtIffWithZero {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (n : ℕ) :
    ¬ DivAt v x n ↔ -(n : ℤ) < WithZero.log (v.valuation F x) := by
  rw [DivAt, not_le, WithZero.lt_log_iff_exp_lt ((Valuation.ne_zero_iff _).2 hx)]

private lemma isModelAtDivAt_2 {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (hint : IntegralAt v W) :
    {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}.Nonempty := by
  refine ⟨(-WithZero.log (v.valuation F W.Δ)).toNat, W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, ?_⟩
  rw [divAtIffWithZero hΔ]
  omega

theorem condExpMinDiscOrd : NumberFieldHeightOneSpectrum_90 := by
  intro F _ _ v W hΔ hint h
  rcases h with h | h
  · simp [condExp, minDiscOrdEqZero hint h]
  by_cases hm : minDiscOrd v W = 0
  · simp [condExp, hm]
  obtain ⟨W', ⟨⟨C, rfl⟩, hint'⟩, hValueNeZero_15⟩ : minDiscOrd v W ∈
      {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} :=
    Nat.sInf_mem (isModelAtDivAt_2 hΔ hint)
  have hc₄ : ¬ DivAt v (C • W).c₄ 1 := by
    intro hdivImpl
    have hu : v.valuation F ((C.u⁻¹ : Fˣ) : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    have hAevalIdentity_24 : v.valuation F W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
    rw [DivAt, variableChange_c₄, map_mul, map_pow, h, mul_one,
      ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hu), WithZero.log_pow] at hdivImpl
    rw [variableChange_Δ, divAtIffWithZero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ),
      map_mul, map_pow, WithZero.log_mul (pow_ne_zero _ hu) hAevalIdentity_24, WithZero.log_pow] at hValueNeZero_15
    have hle : minDiscOrd v W ≤ minDiscOrd v W - 1 := Nat.sInf_le
      ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
        rw [divAtIffWithZero hΔ]
        simp only [nsmul_eq_mul] at hdivImpl hValueNeZero_15
        omega⟩
    omega
  have hex : ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 :=
    ⟨C • W, ⟨⟨C, rfl⟩, hint'⟩, hValueNeZero_15, hc₄⟩
  simp [condExp, hm, hex]

end Corollaries.WeierstrassCurveBaseChangeTheory
