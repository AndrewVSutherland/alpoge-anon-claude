module
public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.SqrtDistanceBounds.LogBound
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvPowRpowInvNatCastTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

theorem existsNeZeroLogCondition_2 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 → LogCondition_3 β r sc envInProof US FixMemMvPolynomialSymplecticGroup Q →
    ∀ (J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (Φ := Φ) (β := β) (r := r) h η k₀ x).of_applyInProof h η))
      (labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup (dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      CondSuccCondition (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)
          ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) →
      ∀ i : Fin 3, CoeffCondition_3 (setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 i)) Q
        (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (sc.G ^ 2) (2 * ResidueFamilyEstimates.oneInProof sc 5) := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q _ _ hN hR hS J labOfApply valuationAlgebraMap_5 i
  have hT := hR.env.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hβ := hN.hValuePos
  have hValuationIdentity_6 := hN.hLe_12
  have hCastNonnegIdentity_10 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hByIdentity_125 : 1200 * (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have hc : 60 * (r : ℝ) / β ≤ artinLSeriesCutOutInWeight β r := Nat.le_ceil _
    have h1 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have hDominantModulusEqLtOfLeOfNe : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
    unfold artinLSeriesCutOutInWeight_2
    push_cast
    linarith
  have hFrameIdentity_4 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ Θ := hR.realInProof_8
  have hPowBound_3 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have hLeTransIdentity_183 : 0 ≤ Θ := le_trans hCastNonnegIdentity_10 hFrameIdentity_4
    have h1 : Θ ^ 2000 ≤ sc.T := hR.env.hPowBound_10
    calc Θ = (Θ ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hLeTransIdentity_183 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hLeTransIdentity_183 _) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have hEquivIdentity : (3 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : (3 : ℝ) ^ 2000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 10) 2000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (3 : ℝ) ^ 2000 ≤ sc.T := le_trans h0 hT.1
    calc (3 : ℝ) = ((3 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have hs2Impl : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hρ : (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (artinLSeriesCutOutInWeight β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hinv : (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ hDominantModulusEqLtOfLeOfNe
    have hAddNeZero : ((2 * r : ℝ≥0) : ℝ) = 2 * r := by push_cast; ring
    rw [hAddNeZero, hs2Impl]
    have hss := mul_le_mul_of_nonneg_right hEquivIdentity (le_trans (by norm_num) hEquivIdentity)
    linarith
  have hvImpl : ∀ u : ℤ, some (onePointZMod_3 i) = some u → |u| ≤ 2 := by
    intro u hu
    cases hu
    fin_cases i <;> simp [onePointZMod_3]
  have hQ' : ∀ _α : SubringOrderExponentTestData Φ β r, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (Q : ℝ) := by
    intro _
    have h1 := hS.2.2.2.2
    have hAlgebraMapIdentity_16 : 0 ≤ sc.τ * (Q : ℝ) := mul_nonneg sc.valuePos_2.le (Nat.cast_nonneg _)
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have hTT : sc.T ≤ sc.T ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left     hTT (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hy)
      linarith
    · nlinarith
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hleInProof : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := by
    have a1 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by linarith
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have hk := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    exact le_trans (le_mul_of_one_le_left hQPos.le hk) hS.1
  have differentiableOnEqExp : ∀ _α : SubringOrderExponentTestData Φ β r, Real.log FixMemMvPolynomialSymplecticGroup + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    linarith [hS.2.2.2.1, Real.log_le_log hQPos hleInProof]
  have hnm : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans hR.card_le (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have hE := ShiftedCoefficientFamilies.coeffConditionFam (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r) (Q := fun _ => FixMemMvPolynomialSymplecticGroup) (Q' := fun _ => Q) hT
    (some (onePointZMod_3 i)) hvImpl (2 * r : ℝ≥0) ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) hρ labOfApply hQ' differentiableOnEqExp hnm
  have hn1 := ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 i)) (2 * r : ℝ≥0) valuationAlgebraMap_5
  have hn2 := FamilyOperations.CondSuccCondition.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) hn1
  have hMBound_13 : Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) ≤ sc.T ^ (1 / 200000 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hR.card_le
    rw [Real.sqrt_eq_rpow (sc.T ^ (1 / 100000 : ℝ)), ← Real.rpow_mul hT0Impl] at h1
    calc Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) ≤ sc.T ^ ((1 / 100000 : ℝ) * (1 / 2)) := h1
      _ = sc.T ^ (1 / 200000 : ℝ) := by norm_num
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))
        ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T ^ (1 / 200000 : ℝ) :=
          mul_le_mul_of_nonneg_left hMBound_13 (Real.rpow_nonneg hT0Impl _)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 200000) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hcancelImpl : (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 *
      Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) = ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    field_simp
  intro X hX
  obtain ⟨u, hu, hdu⟩ := hE X hX
  refine ⟨u, hu, ?_⟩
  have hd := hn2 X hX
  rw [hcancelImpl] at hd
  calc dist u ((setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 i)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)
      ≤ dist u ((FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 i)) (2 * r : ℝ≥0)
          (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply))).Y X) +
        dist ((FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 i)) (2 * r : ℝ≥0)
          (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply))).Y X)
          ((setoidInProof (Φ := Φ) (β := β) (r := r) (some (onePointZMod_3 i)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X) :=
        dist_triangle _ _ _
    _ ≤ ResidueFamilyEstimates.oneInProof sc 5 + ResidueFamilyEstimates.oneInProof sc 5 := by
        rw [dist_comm] at hd
        exact add_le_add hdu (le_trans hd hErrBound)
    _ = 2 * ResidueFamilyEstimates.oneInProof sc 5 := by ring

end ArtinLSeries.CutOutInWeightImpl.EnvPowRpowInvNatCastTheory
