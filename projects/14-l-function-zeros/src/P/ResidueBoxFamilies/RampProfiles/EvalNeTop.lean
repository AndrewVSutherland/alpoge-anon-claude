module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowLeRpowOfExponentLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.ProjectiveLineCones

open Classical

theorem evalNeTop (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.AtTopMeasureCondition sc Q₁ ((MatrixInProof.matrixInProof_42 (g a)).of_applyInProof h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      3 * (100 / ((Real.toNNReal (2 / 5 * h)) : ℝ)) ≤ 2 / 5 * (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨max 1 (⌈A⌉₊ + 2), ?_⟩⟩⟩
  intro c hc Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hE hS
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hNeInProof
  intros
  haveI := hNeInProof
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hZeroLtIffIdentity : 0 < Θ := by linarith
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
  have hCNotMemAdjoin : ⌈A⌉₊ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hExpBound_12 : Θ ^ c ≤ sc.T := hS.pow_le
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneStrictBound_2) hExpBound_12
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hh : Θ ^ c ≤ h := hExpBound_12.trans (isPreconnectedInProof_12.trans hE.hPowLeH)
  have hasCompactSupportInProof_5 : A + 2 ≤ (c : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast hCNotMemAdjoin
    push_cast at h2
    linarith
  have hpowImpl : Θ ^ (A + 2) ≤ h := by
    calc Θ ^ (A + 2) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hasCompactSupportInProof_5
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ h := hh
  have ha0 : 0 < Θ ^ A := Real.rpow_pos_of_pos hZeroLtIffIdentity A
  have hTBound_3 : (10000 : ℝ) ≤ Θ ^ 2 := by
    calc (10000 : ℝ) = 100 ^ 2 := by norm_num
      _ ≤ Θ ^ 2 := by gcongr
  have hh' : Θ ^ A * 10000 ≤ h := by
    rw [Real.rpow_add hZeroLtIffIdentity, Real.rpow_two] at hpowImpl
    exact (mul_le_mul_of_nonneg_left hTBound_3 ha0.le).trans hpowImpl
  have hLtOfLtOfLeIdentity_3 : 0 < h := lt_of_lt_of_le (by positivity) hh'
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
  rw [Real.coe_toNNReal _ (by linarith), Real.rpow_neg hZeroLtIffIdentity.le]
  have hinv : 10000 ≤ (Θ ^ A)⁻¹ * h := by
    rw [le_inv_mul_iff₀ ha0]
    exact hh'
  have hiposImpl : 0 < (Θ ^ A)⁻¹ := inv_pos.2 ha0
  have key : 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := by
    rw [show 3 * (100 / (2 / 5 * h)) = 750 / h by field_simp; ring, div_le_iff₀ hLtOfLtOfLeIdentity_3]
    calc (750 : ℝ) ≤ 2 / 5 * 10000 := by norm_num
      _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * h) := by gcongr
      _ = 2 / 5 * (Θ ^ A)⁻¹ * h := by ring
  calc 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := key
    _ = 2 / 5 * ((Θ ^ A)⁻¹ * 1) := by ring
    _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by gcongr

end ArtinLSeries.RampProfiles.PowLeRpowLeRpowOfExponentLeTheory
