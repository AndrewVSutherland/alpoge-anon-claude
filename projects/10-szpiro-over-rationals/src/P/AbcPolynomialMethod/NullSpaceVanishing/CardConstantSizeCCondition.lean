import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

theorem oneLeConstantSizeC (k : ℕ) : 1 ≤ constantSizeC k := Nat.one_le_two_pow

def CardConstantSizeCCondition_2 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List FinDecDepRulesData, (∀ T ∈ 𝒯, T.ArithmeticBoundConditionCondition ∧ k < T.k ∧ T.k ≤ constantSizeC k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → EvalPairwiseCondition s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧
          ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.RulesSumCondition_2 p N y (fun v l => intLogHeight (y v l) / J) → NullSubfieldCondition n s k p z ρ u g τ γ

theorem constantSizeCInProof_5 (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), CardConstantSizeCCondition_2 ι κ φ n s k) :
    CardConstantSizeCCondition constantSizeC := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Impl
  obtain ⟨𝒯, hwf, flagInProof⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 h6Impl
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M hJImpl hz hρ hu hM lamInProof_80
  have hPowEqOneLePow_4 := oneLeConstantSizeC k
  have hConstantSizeCEqBy : J₀ ≤ (J₀ + Q + 1) * constantSizeC k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) hPowEqOneLePow_4
    omega
  have hConstantSizeCEqMulLeMulRight : (Q + 1) * constantSizeC k ≤ (J₀ + Q + 1) * constantSizeC k := Nat.mul_le_mul_right _ (by omega)
  have hJ0Impl : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast hConstantSizeCEqBy) hJImpl
  have isCoprimeIdeal_4 : (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast hConstantSizeCEqMulLeMulRight) hJImpl
  have hLeTransIdentity_72 : (0 : ℝ) ≤ J := le_trans (by positivity) isCoprimeIdeal_4
  obtain ⟨T, hT, y, hV, hK⟩ := flagInProof Q J z ρ u g τ γ isCoprimeIdeal_4 ⟨hz, hρ, hu⟩
  obtain ⟨_, hkT, _⟩ := hwf T hT
  have hMulIdentity_354 : intLogHeight M ≤ T.k * J :=
    le_trans lamInProof_80 (mul_le_mul_of_nonneg_right (by exact_mod_cast hkT.le) hLeTransIdentity_72)
  obtain ⟨p, hp, N, hPDvdM, hPowEqPolynomial, hN, hPowBound_4, hr⟩ := hH T hT J hJ0Impl y hV M hM hMulIdentity_354
  exact ⟨p, hp, hPDvdM, lt_trans hkT hPowEqPolynomial, hK p N hPowEqPolynomial hN hPowBound_4 hr⟩

end Arithmetic.ConstantTuple
