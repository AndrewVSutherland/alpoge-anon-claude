module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem frameEqPow (E : LocalResolutionData L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.frameInProof ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ih, E.frob, ← pow_mul, ← pow_succ']

theorem powIdentity_300 (E : LocalResolutionData L) {f : ℕ} (hf : E.frameInProof ^ f = 1) (hf1 : 1 ≤ f) (a : 𝓞 L)
    {e₁ e₂ : ℕ} (h : (f : ℤ) ∣ (e₂ : ℤ) - e₁) :
    E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₁) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₂) := by
  have key : ∀ n e : ℕ, E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ (e + f * n)) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e) := by
    intro n e
    have h1 : (E.p.1.P : ℕ) ^ (e + f * n) = (E.p.1.P : ℕ) ^ (f * n) * (E.p.1.P : ℕ) ^ e := by
      rw [pow_add, mul_comm]
    rw [h1, pow_mul (E.p.1.ι a), ← frameEqPow, pow_mul E.frameInProof, hf, one_pow, one_smul]
  obtain ⟨t, ht⟩ := h
  have hfacInProof : (0 : ℤ) < f := by exact_mod_cast hf1
  rcases le_total e₁ e₂ with hle | hle
  · have subIff_4 : 0 ≤ t := by nlinarith
    have he : e₂ = e₁ + f *     t.toNat := by
      zify; rw [Int.toNat_of_nonneg subIff_4]; linarith
    rw [he, key]
  · have subIff_4 : 0 ≤ -t := by nlinarith
    have he : e₁ = e₂ + f * (-t).toNat := by
      zify; rw [Int.toNat_of_nonneg subIff_4]; linarith
    rw [he, key]

theorem logEqK (E : LocalResolutionData L) {f : ℕ} (hf : E.frameInProof ^ f = 1) (τ : L ≃ₐ[ℚ] L) (c j j' : ℕ)
    (hj : j < E.intermediateFieldAlgebraicClosure) (hj' : j' < E.intermediateFieldAlgebraicClosure) (h : ((f * E.m₁ : ℕ) : ℤ) ∣ (j : ℤ) - j' - c * E.m₁) :
    E.logInProof_8 (τ, j) = E.logInProof_8 (E.frameInProof ^ c * τ, j') := by
  obtain ⟨t, ht⟩ := h
  push_cast at ht
  have hm := E.hOneBound_2
  have h1 := Nat.div_add_mod (E.intermediateFieldAlgebraicClosure - 1 - j) E.m₁
  have h2 := Nat.div_add_mod (E.intermediateFieldAlgebraicClosure - 1 - j') E.m₁
  have r1 := Nat.mod_lt (E.intermediateFieldAlgebraicClosure - 1 - j) (by omega : 0 < E.m₁)
  have r2 := Nat.mod_lt (E.intermediateFieldAlgebraicClosure - 1 - j') (by omega : 0 < E.m₁)
  have e1 : ((E.intermediateFieldAlgebraicClosure - 1 - j : ℕ) : ℤ) = (E.intermediateFieldAlgebraicClosure : ℤ) - 1 - j := by omega
  have e2 : ((E.intermediateFieldAlgebraicClosure - 1 - j' : ℕ) : ℤ) = (E.intermediateFieldAlgebraicClosure : ℤ) - 1 - j' := by omega
  unfold LocalResolutionData.logInProof_8
  simp only [Prod.mk.injEq]
  generalize (E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁ = k₁ at h1 ⊢
  generalize (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ = k₂ at h2 ⊢
  generalize (E.intermediateFieldAlgebraicClosure - 1 - j) % E.m₁ = s₁ at h1 r1
  generalize (E.intermediateFieldAlgebraicClosure - 1 - j') % E.m₁ = s₂ at h2 r2
  have hA1 : (E.m₁ : ℤ) * k₁ + s₁ = (E.intermediateFieldAlgebraicClosure : ℤ) - 1 - j := by rw [← e1, ← h1]; push_cast; ring
  have hA2 : (E.m₁ : ℤ) * k₂ + s₂ = (E.intermediateFieldAlgebraicClosure : ℤ) - 1 - j' := by rw [← e2, ← h2]; push_cast; ring
  have hs : (s₁ : ℤ) = s₂ := by
    have hd : (E.m₁ : ℤ) ∣ (s₁ : ℤ) - s₂ :=
      ⟨(k₂ : ℤ) - k₁ - c - f * t, by linear_combination hA1 - hA2 - ht⟩
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  have hk : (k₂ : ℤ) - k₁ = c + f * t := by
    have h0 : (E.m₁ : ℤ) * ((k₂ : ℤ) - k₁ - c - f * t) = 0 := by
      linear_combination hA2 - hA1 + ht + hs
    rcases mul_eq_zero.1 h0 with h0 | h0
    · omega
    · linarith
  constructor
  · rw [← mul_assoc]
    congr 1
    have e : ∀ k : ℕ, E.frameInProof⁻¹ ^ k = E.frameInProof ^ (-(k : ℤ)) := fun k => by rw [zpow_neg, zpow_natCast, inv_pow]
    rw [e, e, ← zpow_natCast E.frameInProof c, ← zpow_add, zpow_eq_zpow_iff_modEq]
    refine Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one hf)) ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-t, by linear_combination (-1 : ℤ) * hk⟩
  · zify
    linear_combination hA1 - hA2 - hs

theorem chainLengthLeFinrank (E : LocalResolutionData L) {m r : ℕ} {F : ℕ → MvPolynomialSubringCondition L} (hC : E.SubmoduleLenCondition m r F) (σ : L ≃ₐ[ℚ] L)
    (j a b : ℕ) (hab : a ≤ b) (hb : b ≤ r) : F a σ j ≤ F b σ j := by
  classical
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨τ, i, -, hstepImpl⟩ := hC.2.1 n (by omega)
    refine le_trans (ih (by omega)) ?_
    rw [hstepImpl]
    by_cases hσ : σ = τ
    · subst hσ
      rw [Function.update_self]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hji]
    · rw [Function.update_of_ne hσ]

end ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory

end
