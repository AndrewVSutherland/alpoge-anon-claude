module
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Module AbcStatement Filter Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition

theorem mvPolynomialAeval_16 (𝒮 : UltrafilterTendstoTendstoCharZero) : 0 ≤ 𝒮.η := by
  obtain ⟨i, hJImpl, hm⟩ := ((𝒮.tendsto.eventually_gt_atTop 0).and 𝒮.mass).exists
  have hS : 0 ≤ ∑ q ∈ 𝒮.E i, Real.log (q : ℕ) :=
    Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  by_contra h
  nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) hJImpl]

theorem derivationInProof_91 (dichotomy : SubmoduleCondition_12) (mono : DerivationCondition_6) (step : EtaleCoordinatesPrimesCondition_3)
    (cardMembership : DerivationLamCondition) (space : DerivationCondition_2) (𝒮 : UltrafilterTendstoTendstoCharZero) :
    ∀ (r : ℕ) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K),
      X.CharZeroCondition_2 Φ → X.SubmoduleSpanCondition_7 v → X.integralIdentityCoeffIdentity Φ v ≤ 𝒮.η := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro X Φ v hΦ hvImpl
  by_contra hle
  have hlt := not_le.mp hle
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨lam, lamInProof_115⟩ : ∃ lam : ℝ, lam = (X.integralIdentityCoeffIdentity Φ v - 𝒮.η) / (4 * ((r : ℝ) + 1)) := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [lamInProof_115]; exact div_pos (by linarith) (by positivity)
  have hint : X.AlgebraicIndependentCondition v := by
    refine cardMembership 𝒮 X Φ r v lam hlam hΦ hvImpl ?_
    intro Φ' latticeInProof_18 hsub
    rcases dichotomy 𝒮 X Φ' r v (-2 * lam) latticeInProof_18 hvImpl.1 lam hlam with hform | hbasis
    · exfalso
      obtain ⟨X'', hGt_14, r'', v'', rInProof_3, hHrHv, hv'', hex⟩ := step 𝒮 X Φ' r v (-2 * lam) latticeInProof_18 hvImpl hform
      have h1 := ih r'' rInProof_3 X'' hGt_14 v'' hHrHv hv''
      have h2 := mono 𝒮 X Φ Φ' r v hΦ latticeInProof_18 hsub hvImpl.1
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h3 : ((r : ℝ) + 1) * (-2 * lam) ≤ min (-2 * lam) ((r : ℝ) * (-2 * lam)) :=
        le_min (by nlinarith [mul_nonneg hr0 hlam.le]) (by nlinarith)
      have h4 : ((r : ℝ) + 1) * (-2 * lam) = -((X.integralIdentityCoeffIdentity Φ v - 𝒮.η) / 2) := by
        rw [lamInProof_115]; field_simp; ring
      linarith
    · have h : -2 * lam + lam = -lam := by ring
      rwa [h] at hbasis
  exact hle (space 𝒮 X Φ r v hΦ hvImpl.1 hint)

theorem fderivIdentityDichotomy : SubmoduleConditionDerivation := by
  intro fderivIdentity_2 dichotomy mono step cardMembership space 𝒮 X Φ hΦ ε hε
  have hη := mvPolynomialAeval_16 𝒮
  have hD : X.SubmoduleSpanCondition_7 X.D := (fderivIdentity_2 𝒮).2 X
  rcases dichotomy 𝒮 X Φ X.s X.D (𝒮.η + ε / 2) hΦ hD.1 (ε / 2) (by positivity) with hform | hbasis
  · exfalso
    obtain ⟨X', Φ', r', v', hr', latticeInProof_18, hv', hex⟩ := step 𝒮 X Φ X.s X.D _ hΦ hD hform
    have h1 := derivationInProof_91 dichotomy mono step cardMembership space 𝒮 r' X' Φ' v' latticeInProof_18 hv'
    have h0 : X.integralIdentityCoeffIdentity Φ X.D = 0 := by simp [FieldCharZeroCharZeroData.integralIdentityCoeffIdentity]
    have hs : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have hminImpl : min (𝒮.η + ε / 2) ((X.s : ℝ) * (𝒮.η + ε / 2)) = 𝒮.η + ε / 2 :=
      min_eq_left (by nlinarith)
    rw [h0, hminImpl] at hex
    linarith
  · have h : 𝒮.η + ε / 2 + ε / 2 = 𝒮.η + ε := by ring
    rwa [h] at hbasis

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
