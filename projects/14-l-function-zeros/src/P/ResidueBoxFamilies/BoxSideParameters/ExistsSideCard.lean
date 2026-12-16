module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.SideLePow
public import P.ResidueBoxFamilies.BoxSideParameters.SideN
public import P.ResidueBoxFamilies.BoxSideParameters.PowBound
public import P.ResidueBoxFamilies.BoxSideParameters.ToFunInvFun
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixMatrixLeCard
public import P.ResidueBoxFamilies.BoxSideParameters.LeTransMaxBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem existsSideCard (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ cp : ℝ, 0 < cp →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N₀ κ : ℕ) (E ρ o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → 1 ≤ x → sc.n = n → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → AddMonoidAlgebraCondition η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) → ((N₀ * κ : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side →
    side * Real.log 2 ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side →
    η ≤ (side * Real.log 2) ^ (-3 : ℝ) → 0 ≤ E →
    ((N₀ * κ : ℕ) : ℝ) * (h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) +
      h * (Fintype.card Λ * (m + 1)) * E) ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ArtinLSeriesCondition_4 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (NeZeroMvPolynomialMatrixBoxData w sc h η ((DerivationParCondition m r Λ × Fin N₀) × Fin κ) (fun α => artinLSeries_20 f α.1.1) (2 ^ side)
      (h * (∑ α : (DerivationParCondition m r Λ × Fin N₀) × Fin κ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α.1.1)) η m 0 (logInProof_3 η)) *
          (side * Real.log 2) +
        h * Fintype.card ((DerivationParCondition m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε)
      (Θ ^ C * ((N₀ * κ : ℕ) : ℝ)) (sqrtInProof_7 N₀ κ sc.T o) (C * ε + ResidueFamilyEstimates.oneInProof sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + ResidueFamilyEstimates.oneInProof sc 9)) := by
  obtain ⟨naturalInProof_34, hK⟩ := ArtinLSeries.RampProfiles.sideLePow hH
  refine ⟨naturalInProof_34, fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK2⟩ := hK cp hcp
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  obtain ⟨c₁, subgroupInProof_124⟩ := hK2 ce hce
  refine ⟨max c₁ 1, fun c hc => ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N₀ κ E ρ o ε U δ hs hx hn hS logInProof_162 hHnext hrm hmn hW hf hSqrtEqBy cardInProof_125
    he hqHbalanced hY hη hE hSubringIdentityNeValuation hρ hε0 hSubMemPow hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl psumInProof
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hOneLeC_3 : (c₁ : ℝ) ≤ c := by exact_mod_cast hc1
  have hcone : 1 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨hTBound_2, intermediateFieldInProof_131, -, -, -⟩ := oneLeLog_19 hs hS hcone
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBound_2
  have hh1Impl : (1 : ℝ) ≤ h := le_trans coefficientNormInProof intermediateFieldInProof_131
  have listHeightLog : (0 : ℝ) ≤ h := le_trans zero_le_one hh1Impl
  have hhT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.ge
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogIdentity_118 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hhT
  have hs₁ := ArtinLSeries.CutOutInWeightImpl.PostCarrier.leTransMaxBound hx hc1 hs
  have hS₁ := etaArithmeticPos hS hc1 le_rfl ((pow_le_pow_right₀ hOneStrictBound_2 hc1).trans hS.pow_le) hS.names
  have hLogEqLeTrans_12 : (c₁ : ℝ) * Real.log (h * sc.T) ≤ n := le_trans (mul_le_mul_of_nonneg_right hOneLeC_3 hLogIdentity_118) logInProof_162
  have hCoeffMemExpBound_2 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₁ ≤ 2 ^ side :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hhT hc1)
      (pow_nonneg (le_trans zero_le_one (oneBound_40 hs)) _)) hY
  have hMatrixMatrixIdentity : (((N₀ * κ : ℕ) : ℝ)) * matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (ArtinLSeries.RampProfiles.CeilNonnegPowLeTheory.matrixMatrixLeCard f E listHeightLog hS.subringMembershipIdentity hS.arithmeticPos he)
      (Nat.cast_nonneg _)) hSubringIdentityNeValuation
  obtain ⟨S⟩ := subgroupInProof_124 Θ B x w sc h η n m r Λ f e₀ side (N₀ * κ) E ρ o ε U δ hs₁ hn hS₁ hLogEqLeTrans_12 hHnext hrm hmn hW hf
    hSqrtEqBy cardInProof_125 he hqHbalanced hCoeffMemExpBound_2 hη hE hMatrixMatrixIdentity hρ hε0 hSubMemPow hONonneg_2 hPrimrecSuccIdentity hδ extInProof hU2Impl psumInProof
  let e : (DerivationParCondition m r Λ × Fin N₀) × Fin κ ≃ DerivationParCondition m r Λ × Fin (N₀ * κ) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)
  obtain ⟨S'⟩ := hcardSqrtGt e S
  have hsum : ∑ α : (DerivationParCondition m r Λ × Fin N₀) × Fin κ, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f α.1.1)) η m 0 (logInProof_3 η) =
      ∑ β : DerivationParCondition m r Λ × Fin (N₀ * κ), MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f β.1)) η m 0 (logInProof_3 η) :=
    Equiv.sum_comp e (fun β : DerivationParCondition m r Λ × Fin (N₀ * κ) => MatrixInProof.wt (MatrixInProof.matrixInProof_42 (artinLSeries_20 f β.1)) η m 0 (logInProof_3 η))
  have hQ : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  have hcard : (Fintype.card ((DerivationParCondition m r Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (r + 1) * N₀ * κ := by
    simp only [Fintype.card_prod, Fintype.card_fin, cardIdentity_62 m r Λ hrm]
    push_cast
    ring
  have hZModEqBy_3 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have hX : C₁ * h * Fintype.card (Λ × Fin (m + 1)) * ((N₀ * κ : ℕ) : ℝ) *
        (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * Fintype.card ((DerivationParCondition m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε := by
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    have hrhs : h * Fintype.card ((DerivationParCondition m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε =
        C * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
      rw [hcard]
      unfold X₁
      field_simp
    rw [hrhs, hZModEqBy_3]
    push_cast
    have hnn : 0 ≤ h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
      positivity
    calc _ = C₁ * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hnn
  have hR : Θ ^ C₁ * ((N₀ * κ : ℕ) : ℝ) ≤ Θ ^ C * ((N₀ * κ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 hC) (Nat.cast_nonneg _)
  have ho : Real.sqrt ((N₀ * κ : ℕ) : ℝ) * o + sc.T ^ (-(9 / 10 : ℝ)) ≤ sqrtInProof_7 N₀ κ sc.T o := by
    unfold sqrtInProof_7
    push_cast
    exact le_rfl
  have polynomialInProof_120 : C₁ * ε + ResidueFamilyEstimates.oneInProof sc 9 ≤ C * ε + ResidueFamilyEstimates.oneInProof sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hε0) le_rfl
  have hMem_35 : C₁ * δ + ResidueFamilyEstimates.oneInProof sc 9 ≤ C * δ + ResidueFamilyEstimates.oneInProof sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hδ) le_rfl
  have hU : U - side * Real.log 2 - c * Real.log sc.T ≤ U - side * Real.log 2 - c₁ * Real.log sc.T :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hOneLeC_3 hLogBound_37)
  exact hsMvPolynomial S' (by rw [hsum]; first | exact add_le_add le_rfl hX | linarith [hX]) hR ho polynomialInProof_120 hU hMem_35

end ArtinLSeries.RampProfiles.NSideTheory
