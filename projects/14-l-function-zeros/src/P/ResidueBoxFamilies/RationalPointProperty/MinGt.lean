module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.UniformVariables.FoundationsLemmas
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.NeZeroCard
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard
public import P.ResidueBoxFamilies.UniformVariables.PowLeLog2
public import P.ResidueBoxFamilies.UniformVariables.ZModGtFamZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem neZeroLeLog {T : ℝ} (hT : 1 ≤ T) (Q : σ → ℕ) [∀ α, NeZero (Q α)] (k : ℕ) :
    ∃ Q' : σ → ℕ, (∀ α, NeZero (Q' α)) ∧ (∀ α, (Q α : ℝ) * T ^ k ≤ Q' α) ∧
      ∀ α, Real.log (Q' α) ≤ Real.log (Q α) + k * Real.log T + 1 := by
  have h1 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine ⟨fun α => ⌈(Q α : ℝ) * T ^ k⌉₊, fun α => ⟨?_⟩, fun α =>
    (ArtinLSeries.RpowAddOneIooSubsetIccSelfTheory.powLeLog_9 (h1 α) hT k).1, fun α =>
    (ArtinLSeries.RpowAddOneIooSubsetIccSelfTheory.powLeLog_9 (h1 α) hT k).2⟩
  have := (ArtinLSeries.RpowAddOneIooSubsetIccSelfTheory.powLeLog_9 (h1 α) hT k).1
  have hp : (0 : ℝ) < ⌈(Q α : ℝ) * T ^ k⌉₊ :=
    lt_of_lt_of_le (mul_pos (by linarith [h1 α]) (by positivity)) this
  exact_mod_cast hp.ne'

private theorem addBound_547 (hT : TendstoNhdsCondition sc) : 3 * oneInProof sc 1 + 2 * oneInProof sc 3 ≤ oneInProof sc 4 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  unfold oneInProof
  have hAddEqValuation : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h5 : (5 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have h10Impl : (5 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ (2 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (5 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
        _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * (2 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h10Impl.trans (Real.rpow_le_rpow (by positivity) hT.1 (by norm_num))
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (2 / 81 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := by
    rw [← Real.rpow_add hT0Impl]
    norm_num
  rw [hsplit]
  have hp : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := Real.rpow_nonneg hT0Impl.le _
  nlinarith

theorem minGt_4 (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {θ : ℝ≥0} (hθ : θ ≤ 1) (hValuePos_26 : (sc.T)⁻¹ ≤ θ)
    (hp : ∀ α m μ, p α m μ ≤ 1) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hLogLeU : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : FamImpl w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (q' α) (fun m μ => p α m μ - θ), NeZeroSubmoduleZModData ζ)
    (h : AlgebraMapCondition_2 sc p y lo U δ) :
    AlgebraMapCondition_2 sc (fun α m μ => min (p α m μ) θ) (famZMod_2 θ q' y) lo (U - 10 * Real.log sc.T)
      (δ + oneInProof sc 4) := by
  intro Q _ hQq negYInProof Jm
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_37 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hT0Impl]
    have := Real.exp_one_lt_d9
    linarith [sc.tEqLeSelfPowLe]
  have hPowEqLeTrans_2 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpos : ∀ (X : σ → ℕ) [∀ α, NeZero (X α)] (α : σ), (0 : ℝ) < X α := fun X _ α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hupImpl : ∀ (X X' : σ → ℕ) (k : ℕ), (∀ α, (X α : ℝ) * sc.T ^ k ≤ X' α) → ∀ α, (X α : ℝ) ≤ X' α :=
    fun X X' k h α => le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)) (h α)
  obtain ⟨Q₀, hNodes_6, hPowIdentity_372, hLogIdentity_171⟩ := neZeroLeLog coefficientNormInProof Q 4
  obtain ⟨Q₁, hCoefficientNorm_8, hCoefficientNorm_5, hCoefficientNorm_17⟩ := neZeroLeLog coefficientNormInProof Q₀ 10
  obtain ⟨Q₂, hCoefficientNorm_4, hCoefficientNorm_18, hCoefficientNorm_13⟩ := neZeroLeLog coefficientNormInProof Q₁ 10
  have hRpowLeRpowOfExponentLe := hupImpl _ _ _ hPowIdentity_372
  have hRpowLeRpowOfExponentLe_3 := hupImpl _ _ _ hCoefficientNorm_5
  have hRpowLeRpowOfExponentLe_2 := hupImpl _ _ _ hCoefficientNorm_18
  have logInProof_156 : ∀ α, Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => (negYInProof α).2
  have hLogIdentity_274 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    push_cast at hLogIdentity_171; linarith [hLogIdentity_171 α, logInProof_156 α]
  have hLogIdentity_90 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    push_cast at hLogIdentity_171 hCoefficientNorm_17 hCoefficientNorm_13; linarith [hLogIdentity_171 α, hCoefficientNorm_17 α, hCoefficientNorm_13 α, logInProof_156 α]
  have hLogIdentity_337 : ∀ α, Real.log (Q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₁ α) (hRpowLeRpowOfExponentLe_2 α)).trans (hLogIdentity_90 α)
  have hLogIdentity_377 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₀ α) (hRpowLeRpowOfExponentLe_3 α)).trans (hLogIdentity_337 α)
  have hLogIdentity_133 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (negYInProof α).1.trans (Real.log_le_log (hpos Q α) (hRpowLeRpowOfExponentLe α))
  have hLogIdentity_318 : ∀ α, lo ≤ Real.log (Q₁ α) := fun α =>
    (hLogIdentity_133 α).trans (Real.log_le_log (hpos Q₀ α) (hRpowLeRpowOfExponentLe_3 α))
  have hLogIdentity_214 : ∀ α, lo ≤ Real.log (Q₂ α) := fun α =>
    (hLogIdentity_318 α).trans (Real.log_le_log (hpos Q₁ α) (hRpowLeRpowOfExponentLe_2 α))
  have hLogLeIffLeExp : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (hRpowLeRpowOfExponentLe α)
  have hDvdMulRightIdentity : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₁ α := fun α => (hLogLeIffLeExp α).trans (hRpowLeRpowOfExponentLe_3 α)
  have hDvdMulLeftIdentity : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => (hDvdMulRightIdentity α).trans (hRpowLeRpowOfExponentLe_2 α)
  have hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [logInProof_156 α]
  have logInProof_167 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogIdentity_377 α]
  have hLogIdentity_177 : ∀ α, Real.log (Q₁ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogIdentity_337 α]
  have hLogLePow_18 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogIdentity_90 α]
  have StrictMonoUnivCondition := hex Q hQq (fun α => ⟨(negYInProof α).1, by linarith [logInProof_156 α]⟩)
  have E₀ := hex Q₀ hLogLeIffLeExp (fun α => ⟨hLogIdentity_133 α, hLogIdentity_377 α⟩)
  have E₁ := hex Q₁ hDvdMulRightIdentity (fun α => ⟨hLogIdentity_318 α, hLogIdentity_337 α⟩)
  have E₂ := hex Q₂ hDvdMulLeftIdentity (fun α => ⟨hLogIdentity_214 α, hLogIdentity_90 α⟩)
  let hGt_54 : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (p α) := fun α => Classical.choice (E₀ α).1
  let minInProof_22 : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (fun m μ => min (p α m μ) θ) := fun α => Classical.choice (E₀ α).2.1
  choose ζ hζ using fun α => existsOneDivInvAnti hT (logInProof_167 α) (hGt_54 α)
  choose hMinGt hPowEqOne using fun α => existsOneDivInvAnti hT (logInProof_167 α) (minInProof_22 α)
  choose minInProof_14 minInProof_15 using fun α => existsOneDivInvAnti hT (logInProof_167 α) (Classical.choice (E₀ α).2.2.1)
  choose minInProof_12 minInProof_13 using fun α => existsOneDivInvAnti hT (hLogLePow_11 α) (Classical.choice (StrictMonoUnivCondition α).2.2.1)
  choose minInProof_17 minInProof_16 using fun α => existsOneDivInvAnti hT (logInProof_167 α) (Classical.choice (E₀ α).2.2.2.1)
  choose minInProof_18 minInProof_19 using fun α => existsOneDivInvAnti hT (logInProof_167 α) (Classical.choice (E₀ α).2.2.2.2.1)
  choose minInProof_20 minInProof_21 using fun α => existsOneDivInvAnti hT (logInProof_167 α) (Classical.choice (E₀ α).2.2.2.2.2)
  have valuationAlgebraMap_5 := neZeroCard hValuePos_26 hθ hT hσ ζ hMinGt minInProof_12 minInProof_14 (fun α => (hζ α).2) (fun α => (hPowEqOne α).2)
    (fun α => (minInProof_13 α).2) (fun α => (minInProof_15 α).2) minInProof_17 minInProof_18 minInProof_20 (fun α => (minInProof_16 α).2) (fun α => (minInProof_19 α).2)
    (fun α => (minInProof_21 α).2) hPowIdentity_372 hCoefficientNorm_5 hLogIdentity_177 (fun α => ⟨(E₁ α).1, (E₁ α).2.1, (E₁ α).2.2.1⟩)
    (fun α => ⟨(E₁ α).2.2.2.1, (E₁ α).2.2.2.2.1, (E₁ α).2.2.2.2.2⟩) Q₂ hCoefficientNorm_18 hLogLePow_18 (fun α => (E₂ α).2.1)
  have hIsHomogeneousEqEventuallyAll : (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) = FamImpl.productSubmodules fun α => (hGt_54 α).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
    congr 1; funext α; exact (hζ α).1
  have em : (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) = FamImpl.productSubmodules fun α => (minInProof_22 α).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
    congr 1; funext α; exact (hPowEqOne α).1
  rw [hIsHomogeneousEqEventuallyAll, em] at valuationAlgebraMap_5
  have hST : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => logInProof_167 α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg hT0Impl.le _)
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add hT0Impl]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have hLogLePow_14 : (Fintype.card σ : ℝ) ≤ sc.T := hσ.trans hPowEqLeTrans_2
    have coefficientNormMvPolynomial : sc.T ≤ sc.T ^ 3 := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 3 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
      rw [this]; nlinarith [sc.tEqLeSelfPowLe]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have realInProof_98 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    (hq α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)) (hQq α))
  have hPowIdentity_983 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (Nat.cast_nonneg _)) (hQq α)
  have hJ₀ := h Q₀ hLogLeIffLeExp (fun α => ⟨hLogIdentity_133 α, hLogIdentity_274 α⟩) hGt_54
  have hle := ArtinLSeries.ProdSubtypeFstEquivSubtypeProdCardTheory.zModGtFamZMod hT hσ logInProof_167 hGt_54 y hST hτ1 hq realInProof_98 θ hJ₀
  have hle2 := actInProof_3 hle valuationAlgebraMap_5
  have hb := ArtinLSeries.ValAddOfLtValCastOfLtTheory.sqrtLeAdd hT (M := (Fintype.card σ : ℝ)) (by positivity) hσ (by positivity) le_rfl
    hT0Impl.le le_rfl
  have hA : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.valuePos])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hB : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * binEntropyBound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.valuePos])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have h₀ : Le zMod_2 (FamImpl.productSubmodules fun α => (minInProof_22 α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (famZMod_2 θ q' y)
      ((δ + oneInProof sc 1 + 2 * oneInProof sc 3) * √(Fintype.card σ)) := actInProof hle2 (by nlinarith)
  have hd := ArtinLSeries.ResidueFamilyEstimates.actInProof_5 hT hσ (famZMod_2 θ q' y) logInProof_167 minInProof_22 h₀ hPowIdentity_983 hPowIdentity_372 Jm
  refine actInProof hd ?_
  have := addBound_547 hT
  have hOneLeSM := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  nlinarith

end ArtinLSeries.ResidueFamilyEstimates
