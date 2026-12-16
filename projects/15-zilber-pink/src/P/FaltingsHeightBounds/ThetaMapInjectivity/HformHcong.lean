module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition6

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

private lemma lamIdentity_67 {g N M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}
    {ε : CharZeroDerivationRankGermData g M → ℂ} {κ lam : ℂ} (hκ : κ ≠ 0)
    (hAevalIdentity_7 : ∀ c c', ArithmeticAbelianHeightsCondition_10 M N c c' → ε c = ε c')
    (hnz : ∀ c, ∃ c', ArithmeticAbelianHeightsCondition_10 M N c c' ∧ expInProof M τ c' ≠ 0)
    (hform : ∀ c, expInProof M τ' c = κ * ε c * expInProof M τ c)
    (hprop : expInProof M τ' = lam • expInProof M τ) (c : CharZeroDerivationRankGermData g M) :
    ε c = lam / κ := by
  obtain ⟨c', hMaxEqLeMaxLeft, hNeInProof⟩ := hnz c
  have h1 := hform c'
  rw [hprop, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : lam = κ * ε c' := mul_right_cancel₀ hNeInProof h1
  rw [hAevalIdentity_7 c c' hMaxEqLeMaxLeft, h2, mul_div_cancel_left₀ _ hκ]

theorem hformHcong : ArithmeticAbelianHeightsCondition_94 := by
  intro hform hnz g N hN
  obtain ⟨K, hK, hKM⟩ := hform g N hN
  refine ⟨K, hK, fun M hM hcongHprop hNormalCoreEqBy γ τ hγ hcong hτ hprop => ?_⟩
  obtain ⟨ε, -, hAevalIdentity_7, hκ⟩ := hKM M hM hcongHprop hNormalCoreEqBy γ hγ hcong
  obtain ⟨lam, hlam, hLamHprop⟩ := hprop
  obtain ⟨κ, hValueNonneg_22, hPowEqSqrtNonneg_2⟩ := hκ τ hτ
  have hWittVectorIdentity_2 : ∀ c, ε c = lam / κ := lamIdentity_67 hValueNonneg_22 hAevalIdentity_7
    (fun c => hnz g N M τ c hN hM hNormalCoreEqBy hτ) hPowEqSqrtNonneg_2 hLamHprop
  refine ⟨hγ, fun σ hσ => ?_⟩
  obtain ⟨hHcong_2, hHcong_3, hHcong_4⟩ := hκ σ hσ
  refine ⟨hHcong_2 * (lam / κ), mul_ne_zero hHcong_3 (div_ne_zero hlam hValueNonneg_22), ?_⟩
  funext c
  rw [hHcong_4 c, hWittVectorIdentity_2 c, Pi.smul_apply, smul_eq_mul]

end Arithmetic.AbelianHeights
