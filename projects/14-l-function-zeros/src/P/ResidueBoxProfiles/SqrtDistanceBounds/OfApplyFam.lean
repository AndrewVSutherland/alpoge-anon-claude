module
public import P.ResidueBoxProfiles.SqrtDistanceBounds.LogBound
public import P.ResidueBoxProfiles.SqrtDistanceBounds.SqrtLeMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.SqrtBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem injFinCasesLe (v : Fin 3) : ∀ u : ℤ, (some (onePointZMod_3 v) : SpecAlgebraicClosureCarrier) = some u → |u| ≤ 2 := by
  intro u hu
  obtain rfl := Option.some.inj hu
  fin_cases v <;> simp [onePointZMod_3]

theorem oneBound_111 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) : 1 ≤ artinLSeriesCutOutInWeight β r := by
  unfold artinLSeriesCutOutInWeight
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  rw [Nat.ceil_eq_zero] at h0
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have : 0 < 60 * (r : ℝ) / β := div_pos (by linarith) hN.hValuePos
  linarith

theorem cardBound_57 {Φ : Type} [Fintype Φ] [Nonempty Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) :
    (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) ∧
      (artinLSeriesCutOutInWeight β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by
  have h1 := oneBound_111 hN
  have hΦ : 1 ≤ Fintype.card Φ := Fintype.card_pos
  have hc : Fintype.card (SubringOrderExponentTestData Φ β r) = Fintype.card Φ * (r + 1) * (artinLSeriesCutOutInWeight β r + 1) := by
    simp [SubringOrderExponentTestData, Fintype.card_prod, Fintype.card_fin]
  have hc' : Fintype.card (Φ × Fin (r + 1)) = Fintype.card Φ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  constructor
  · rw [hc, hc']
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · have hn : artinLSeriesCutOutInWeight β r + 2 * r ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by
      rw [hc]
      have : (r + 1) * (artinLSeriesCutOutInWeight β r + 1) ≤ Fintype.card Φ * (r + 1) * (artinLSeriesCutOutInWeight β r + 1) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hΦ
      nlinarith
    have : ((2 * r : ℝ≥0) : ℝ) = ((2 * r : ℕ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hn

set_option maxHeartbeats 800000 in
theorem ofApplyFam {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [Nonempty Φ] {k₀ : ℤ} {FixMemMvPolynomialSymplecticGroup Q : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (hM : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η))
    (labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((HcLeDsimpTheory.matrixInProof_441 h η β r k₀ x).of_applyInProof h η)) {δ : ℝ}
    (valuationAlgebraMap_5 : CondSuccCondition (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply) δ)
    (hQ : 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup) (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q)
    (differentiableOnEqExp : Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ)) (v : Fin 3) (X : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)
    (hX : IsUniformLocal X) :
    Real.sqrt (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) -
        ResidueFamilyEstimates.oneInProof sc 5 / (artinLSeriesCutOutInWeight_2 β r : ℝ) - δ / (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤
      radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X) := by
  obtain ⟨hnm, hρ⟩ := cardBound_57 (Φ := Φ) hN
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by
    have h10Impl : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h10Impl.trans hscImpl.1
  have hPowBound_80 : 3 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ FixMemMvPolynomialSymplecticGroup := by
    refine le_trans ?_ hQ
    have ltTransPolynomialIdentityLt : (3 : ℝ) ^ artinLSeriesCutOutInWeight β r ≤ 4 ^ artinLSeriesCutOutInWeight β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [ltTransPolynomialIdentityLt, hp]
  have hl := sqrtLeMatrix (w := w) (Φ := Φ × Fin (r + 1)) (m := artinLSeriesCutOutInWeight β r) (Q := FixMemMvPolynomialSymplecticGroup) (Q' := Q) hscImpl
    (some (onePointZMod_3 v)) (injFinCasesLe v) (2 * r : ℝ≥0) (hρ.trans hM) labOfApply hPowBound_80 hQ' differentiableOnEqExp hM X hX
  have hsum : (∑ α : SubringOrderExponentTestData Φ β r, ((((artinLSeriesCutOutInWeight β r - (α.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) : ℝ≥0) : ℝ) ^ 2 *
      rangeIoi sc.n ((HcLeDsimpTheory.matrixInProof_441 h η β r k₀ α).of_applyInProof h η) ((HcLeDsimpTheory.matrixInProof_441 h η β r k₀ α).of_applyInProof h η)) =
      (artinLSeriesCutOutInWeight_2 β r : ℝ) ^ 2 * ∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)
        ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← rangeIoiIdentity_7, ← HcLeDsimpTheory.ofApplyIdentity_2, HcLeDsimpTheory.matrixIdentity_477 hN x, HcLeDsimpTheory.ofApplyIdentity_2, rangeIoiIdentity_7]
    simp
  rw [hsum] at hl
  have kInProof : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := by
    have := oneBound_111 hN
    unfold artinLSeriesCutOutInWeight_2
    exact_mod_cast (by omega : 0 < artinLSeriesCutOutInWeight β r + 2 * r)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq kInProof.le] at hl
  have hE := ShiftedCoefficientFamilies.evalIdentity_33 (q' := fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0) valuationAlgebraMap_5 X hX
  have htriImpl := dist_triangle ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
      (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)).Y X)
    ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
      (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X) 0
  rw [dist_comm] at hE
  have hValueNeZero_21 : radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X) =
      (artinLSeriesCutOutInWeight_2 β r : ℝ)⁻¹ * radius ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
        (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X) := by
    change radius (((artinLSeriesCutOutInWeight_2 β r : ℝ≥0))⁻¹ • _) = _
    rw [valuationIdentity_3]
    simp
  rw [hValueNeZero_21]
  unfold radius at hl ⊢
  rw [div_eq_inv_mul, div_eq_inv_mul]
  have hinv : 0 < (artinLSeriesCutOutInWeight_2 β r : ℝ)⁻¹ := inv_pos.2 kInProof
  have key : (artinLSeriesCutOutInWeight_2 β r : ℝ) * Real.sqrt (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)
      ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) - ResidueFamilyEstimates.oneInProof sc 5 - δ ≤
      dist ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
        (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X) 0 := by linarith
  have := mul_le_mul_of_nonneg_left key hinv.le
  rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ kInProof.ne', one_mul] at this
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.SqrtBoxTheory
