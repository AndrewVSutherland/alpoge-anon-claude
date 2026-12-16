module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.LogConditionGtCore
public import P.ResidueBoxProfiles.RampProfileBounds.CoreMembership
public import P.ResidueBoxProfiles.RampProfileBounds.MatrixConditionBound
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixBound2
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ValuePosDivPos
public import P.ResidueBoxProfiles.SqrtDistanceBounds.Matrix2
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueConePoints.TransvectionCones.Reindex
public import P.LogMeasureWeights.WeightFamilyBounds.DistEqFinrankZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.ToListSingletonEnvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

theorem ofApplyIdentity_21 (h η : ℝ) (r : ℕ) (k₀ : ℤ) :
    matrixOfApply_4 h η r k₀ = (EnvBoxTheory.matrixInProof_481 η r k₀).of_applyInProof h η := by
  unfold matrixOfApply_4
  congr 1
  funext j k
  simp only [EnvBoxTheory.matrixInProof_481, RangeSubmoduleCondition]
  by_cases h1 : j < r <;> by_cases h2 : k₀ ≤ k <;> by_cases h3 : k < logInProof_13 η <;> simp [h1, h2, h3]

theorem measurableCondition_56 (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : MeasurableCondition n (matrixOfApply_4 h η r k₀) := by
  rw [ofApplyIdentity_21]
  exact ZeroFreeHalfPlane.Cone.CoeMaxCoeMinTheory.measurableCondition_4 (MatrixInProof.measurableConditionOfApply (EnvBoxTheory.matrixInProof_478 η r k₀) h η) hrn

theorem matrixCore_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n m : ℕ} {s : ℕ → ℝ → ℝ≥0}
    (hs : MeasurableCondition n s) {E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n (fun _ : Unit => fun _ : Fin (m + 1) => s) E (some 0) =
      Cone.lNeCard (w.sys P h7) n (fun _ => s) E := by
  unfold ShiftedCoefficientFamilies.coreInProof_5
  rw [dif_pos h7]
  have prodMulDistribHprod : ∀ u : Unit → (w.core P).W'.M.F, boxSum Finset.univ u = u () := by
    intro u
    unfold boxSum
    rw [Finset.univ_unique, Finset.toList_singleton]
    simp [RadialMetricAction.boxEqTop]
  rw [prodMulDistribHprod]
  show coneAevalIdentity (w.sys P h7) n (fun _ : Fin (m + 1) => s) (fun o l => E o ((), l)) 0 = _
  unfold coneAevalIdentity
  have hZModIdentity_7 : (fun ω => aevalIdentity_6 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (m + 1) => E ω ((), l))) =
      fun ω l => E ω ((), l) := by
    funext ω
    rw [Int.cast_zero]
    unfold aevalIdentity_6
    rw [matrixEqOne_7, Matrix.one_mulVec]
  rw [hZModIdentity_7]
  let e : Fin (m + 1) ≃ Unit × Fin (m + 1) :=
    { toFun := fun l => ((), l), invFun := fun x => x.2, left_inv := fun _ => rfl,
      right_inv := fun x => by cases x; rfl }
  exact ZeroFreeHalfPlane.Cone.coneIdentity_12 (w.sys P h7) e (a := fun _ => s) (fun _ => hs) hE

theorem powIdentity_372 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    ∃ c : ℝ, 5 / 2 ≤ c ∧ c ^ 10935 = T ∧ ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = c ^ k := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  refine ⟨T ^ (1 / 10935 : ℝ), ?_⟩
  have hCardEqPowNonneg : ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = (T ^ (1 / 10935 : ℝ)) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; congr 1; ring
  have hcTImpl : (T ^ (1 / 10935 : ℝ)) ^ 10935 = T := by
    rw [← hCardEqPowNonneg 10935]; norm_num
  refine ⟨?_, hcTImpl, hCardEqPowNonneg⟩
  have h1 : (10 : ℝ) ^ (5000 / 10935 : ℝ) ≤ T ^ (1 / 10935 : ℝ) := by
    calc (10 : ℝ) ^ (5000 / 10935 : ℝ) = ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 10935 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 10935 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (10 : ℝ) ^ (2 / 5 : ℝ) ≤ (10 : ℝ) ^ (5000 / 10935 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (5 / 2 : ℝ) ≤ (10 : ℝ) ^ (2 / 5 : ℝ) := by
    have h5 : ((10 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt
    push_neg at hlt
    have h6Impl := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : (5 : ℕ) ≠ 0)
    rw [h5] at h6Impl
    norm_num at h6Impl
  linarith

theorem powBoundInProof_1068 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1 / 4 := by
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨c, hc, -, hCardEqPowNonneg⟩ := powIdentity_372 hT
  have e6 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le, ← hCardEqPowNonneg 15]; norm_num
  rw [e6]
  have depInProof_131 : (44 : ℝ) ≤ c ^ 15 := by
    have := pow_le_pow_left₀ (by norm_num) hc 15
    norm_num at this
    linarith
  have hPowIdentity_924 : 0 < c ^ 15 := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hPowIdentity_924]
  linarith

theorem sqrtLePow_5 {T K lq e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hK1 : 1 ≤ K) (hK : K ≤ T ^ (1 / 100000 : ℝ))
    (hLqNonneg : 0 ≤ lq) (hlq : lq ≤ T ^ (1 / 1000 : ℝ)) (he : e ≤ T ^ (-20 : ℝ)) :
    (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
        Real.sqrt (K * lq) + 1000 * 1 * e * T * K ≤ T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  obtain ⟨c, hc, hcTImpl, hCardEqPowNonneg⟩ := powIdentity_372 hT
  have hc0 : 0 < c := by linarith
  have e6 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le, ← hCardEqPowNonneg 15]; norm_num
  have e7Impl : T ^ (-((1 / 3 : ℝ) ^ 7)) = (c ^ 5)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le, ← hCardEqPowNonneg 5]; norm_num
  have e1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ (c ^ 15)⁻¹ := by
    rw [← e6]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hKc : K ≤ c := by
    refine hK.trans ?_
    have h1 := hCardEqPowNonneg 1
    rw [pow_one] at h1
    rw [← h1]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowEqBy_725 : K * lq ≤ (c ^ 6) ^ 2 := by
    rw [← pow_mul, ← hCardEqPowNonneg 12]
    calc K * lq ≤ T ^ (1 / 100000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul hK hlq hLqNonneg (Real.rpow_nonneg hT0Impl.le _)
      _ = T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add hT0Impl _ _).symm
      _ ≤ T ^ (((6 * 2 : ℕ) : ℝ) / 10935) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hs : Real.sqrt (K * lq) ≤ c ^ 6 :=
    (Real.sqrt_le_sqrt hPowEqBy_725).trans_eq (Real.sqrt_sq (by positivity))
  have hsK : Real.sqrt K ≤ c := Real.sqrt_le_iff.mpr ⟨hc0.le, by nlinarith⟩
  have isPreconnectedInProof_12 : c ^ 20 ≤ T := by
    rw [← hcTImpl]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hC2Nonneg : 0 < c ^ 20 := by positivity
  have hEBound : e * T ≤ T⁻¹ := by
    have h1 : T ^ (-20 : ℝ) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have h2 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by rw [Real.rpow_neg hT0Impl.le]; norm_num
    calc e * T ≤ (T ^ 2)⁻¹ * T := mul_le_mul_of_nonneg_right (he.trans (h1.trans h2.le)) hT0Impl.le
      _ = T⁻¹ := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hT0Impl.ne', mul_one]
  have t3Impl : 1 * Real.sqrt K / T ≤ (c ^ 15)⁻¹ := by
    rw [one_mul, div_le_iff₀ hT0Impl]
    calc Real.sqrt K ≤ c := hsK
      _ ≤ c ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (c ^ 15)⁻¹ * c ^ 20 := by field_simp; try ring
      _ ≤ (c ^ 15)⁻¹ * T := mul_le_mul_of_nonneg_left isPreconnectedInProof_12 (by positivity)
  have hb1 : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T ≤
      16 * (c ^ 15)⁻¹ := by
    rw [e6]; linarith [e1, t3Impl]
  have hCoefBound : (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
      Real.sqrt (K * lq) ≤ 16 * (c ^ 15)⁻¹ * c ^ 6 :=
    mul_le_mul hb1 hs (Real.sqrt_nonneg _) (by positivity)
  have hMonomialIdentity_2 : 1000 * 1 * e * T * K ≤ 1000 * (c ^ 19)⁻¹ := by
    have hTi : T⁻¹ ≤ (c ^ 20)⁻¹ := inv_anti₀ hC2Nonneg isPreconnectedInProof_12
    calc 1000 * 1 * e * T * K = 1000 * (e * T) * K := by ring
      _ ≤ 1000 * (c ^ 20)⁻¹ * c :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hEBound.trans hTi) (by norm_num)) hKc (by linarith)
            (by positivity)
      _ = 1000 * (c ^ 19)⁻¹ := by field_simp; try ring
  have key : 16 * c ^ 10 + 1000 ≤ c ^ 14 := by
    have h4 : (39 : ℝ) ≤ c ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hc 4
      norm_num at this
      linarith
    have h10Impl : (9000 : ℝ) ≤ c ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num) hc 10
      norm_num at this
      linarith
    have hPowEqPowLePowRight_27 : c ^ 14 = c ^ 10 * c ^ 4 := by ring
    nlinarith
  have hfin : 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ ≤ (c ^ 5)⁻¹ := by
    have hPowIdentity_507 : 0 < c ^ 19 := by positivity
    calc 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ = (16 * c ^ 10 + 1000) / c ^ 19 := by
          field_simp; try ring
      _ ≤ c ^ 14 / c ^ 19 := div_le_div_of_nonneg_right key hPowIdentity_507.le
      _ = (c ^ 5)⁻¹ := by field_simp; try ring
  rw [e7Impl]
  linarith [hCoefBound, hMonomialIdentity_2, hfin]

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.ToListSingletonEnvTheory

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ToListSingletonEnvTheory

theorem existsElimNeZero : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q]
    [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 → LogCondition_3 β r sc envInProof US FixMemMvPolynomialSymplecticGroup Q →
    envInProof ≤ Real.log Q → sc.T ^ C * elimInProof_9 ≤ Q → zc ≤ Real.log elimInProof_9 →
    ∀ (labOfApply : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup (dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1))
      (B' : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod Q) (Z : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod elimInProof_9),
      IsUniformLocal (fun o => (B' o, Z o)) →
      conePairing ((detEqFromCols h η β r k₀ Q labOfApply α).Y fun o => zMod_2 (B' o) (Z o)) (entropyFiltration w.A.toGaussianGeometry B') ≤ ResidueFamilyEstimates.oneInProof sc 7 := by
  obtain ⟨c₁, h₁⟩ := logConditionGtCore
  obtain ⟨c₂, h₂⟩ := coreMembership
  obtain ⟨c₃, h₃⟩ := matrixConditionBound
  refine ⟨max c₁ (max c₂ c₃), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q elimInProof_9 _ _ _ hquotInProof_2 invLeInv elimInProof_182 hUBound_6 hElimEqLeTrans hzcImpl labOfApply α B' Z hBZ
  have hR₁ := ParWidthFactorialBoundTestData.mono (le_max_left _ _) invLeInv
  have hR₂ := ParWidthFactorialBoundTestData.mono ((le_max_left _ _).trans (le_max_right _ _)) invLeInv
  have hMonoIdentity_6 := ParWidthFactorialBoundTestData.mono ((le_max_right _ _).trans (le_max_right _ _)) invLeInv
  have hEnvIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := invLeInv.env.subfieldIdentity_2
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hEnvIdentity.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hCardEqFinrank : Fintype.card (Unit × Fin (artinLSeriesCutOutInWeight β r + 1)) = artinLSeriesCutOutInWeight β r + 1 := by simp
  have hcard1 : (1 : ℝ) ≤ Fintype.card (Unit × Fin (artinLSeriesCutOutInWeight β r + 1)) := by
    rw [hCardEqFinrank]; push_cast; linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r)]
  have hCardEqCardLeOfInjective : (Fintype.card (Unit × Fin (artinLSeriesCutOutInWeight β r + 1)) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) := by
    refine le_trans ?_ invLeInv.card_le
    exact_mod_cast Fintype.card_le_of_injective
      (fun b : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => ((α, b.2) : SubringOrderExponentTestData Φ β r)) fun x y hxy => by
        obtain ⟨⟨⟩, i⟩ := x
        obtain ⟨⟨⟩, j⟩ := y
        simp only [Prod.mk.injEq] at hxy
        rw [hxy.2]
  have hσ : (Fintype.card (Unit × Fin (artinLSeriesCutOutInWeight β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hCardEqCardLeOfInjective.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have hS' := elimInProof_182
  obtain ⟨hOneLeMul_3, -, hHS_8, hHS_3, hScEqBy_3⟩ := hS'
  have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hElimEqCastPos : (0 : ℝ) < elimInProof_9 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne elimInProof_9))
  have hK1 : (1 : ℝ) ≤ (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r)]))
      (one_le_pow₀ coefficientNormInProof)
  have hLeTransIdentity_37 : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := le_trans (le_mul_of_one_le_left hAevalGtElim.le hK1) hOneLeMul_3
  have hLogEqLogNonneg_8 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  have hLogEqLogLeLog_4 : Real.log Q ≤ Real.log FixMemMvPolynomialSymplecticGroup := Real.log_le_log hAevalGtElim hLeTransIdentity_37
  have hLogIdentity_193 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogIdentity_235 : Real.log Q ≤ US := hLogEqLogLeLog_4.trans hHS_8
  have hQMembership_3 : (elimInProof_9 : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hElimEqLeTrans
    linarith
  have hElimEqLeTrans_6 : (elimInProof_9 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hElimEqCastPos.le (one_le_pow₀ coefficientNormInProof)) hQMembership_3
  have hLogEqLogLeLog_47 : Real.log elimInProof_9 ≤ US := (Real.log_le_log hElimEqCastPos hElimEqLeTrans_6).trans hLogIdentity_235
  have hsup := invLeInv.logInProof_10 (EnvBoxTheory.matrixInProof_481 η r k₀) (EnvBoxTheory.matrixInProof_478 η r k₀)
  rw [← ofApplyIdentity_21] at hsup
  obtain ⟨J0Impl⟩ := hsup.1 Q hUBound_6 hLogIdentity_235
  obtain ⟨ζ, -⟩ := hsup.2 elimInProof_9 hzcImpl hLogEqLogLeLog_47
  have hs : MeasurableCondition sc.n (matrixOfApply_4 h η r k₀) := measurableCondition_56 h η k₀ invLeInv.r_le
  have hsh := (h₁ hquotInProof_2 hR₁ elimInProof_182 labOfApply α).1
  have hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ),
      ∀ E : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
        conePairing (coreInProof_34 h η β r k₀ w sc.n (α.2 : ℕ) P E) (entropyFiltration (w.core P).W' B') ≤
          1 * conePairing (Cone.lNeCard (w.sys P h7) sc.n (fun _ => matrixOfApply_4 h η r k₀) E) (entropyFiltration (w.core P).W' B') +
            4 * ResidueFamilyEstimates.oneInProof sc 1 * radius (entropyFiltration (w.core P).W' B') := by
    intro P errInProof_14 h7 E hE
    haveI : (w.core P).W'.IsDense := (w.core P).dense
    obtain ⟨-, hEmptyEqBy, eqvInProof_55, memStabilizerIff⟩ := h₂ hquotInProof_2 hR₂ P errInProof_14 (α.2 : ℕ)
    obtain ⟨u₀, minimalPeriodInProof, hMinimalPeriod⟩ := h₃ hquotInProof_2 hMonoIdentity_6 P errInProof_14 (α.2 : ℕ)
    have hle : DistSubmoduleCondition (ResidueFamilyEstimates.oneInProof sc 1) (coreInProof_34 h η β r k₀ w sc.n (α.2 : ℕ) P)
        (fun E => Cone.lNeCard (w.sys P h7) sc.n (fun _ => matrixOfApply_4 h η r k₀) E) := by
      intro E₁ E₂ h12
      have h2 := hEmptyEqBy E₁ E₂ h12
      beta_reduce at h2 ⊢
      rwa [matrixCore_4 P h7 hs (ExportDependsOnTheory.submoduleHASubmodule h12)] at h2
    have hV : Loc B' := (ExportDependsOnTheory.submoduleSubmoduleHA (E := B') (E' := Z) hBZ).1
    have key := matrixBound_187 (w.sys P h7) hs eqvInProof_55 memStabilizerIff hle minimalPeriodInProof
      (fun E hE => (matrixConditionIffPolynomialIff _).1 (hMinimalPeriod E hE).1) (fun E hE => (hMinimalPeriod E hE).1) (fun E hE => (hMinimalPeriod E hE).2.1)
      (fun E hE => (hMinimalPeriod E hE).2.2) hE hV
    linarith [key]
  have hε0 : 0 ≤ 11 * ResidueFamilyEstimates.oneInProof sc 6 := mul_nonneg (by norm_num) (Real.rpow_nonneg hT0Impl.le _)
  have hε : 11 * ResidueFamilyEstimates.oneInProof sc 6 ≤ 1 / 4 := powBoundInProof_1068 hT
  have hValueNonneg : 0 ≤ 4 * ResidueFamilyEstimates.oneInProof sc 1 := mul_nonneg (by norm_num) (Real.rpow_nonneg hT0Impl.le _)
  have hmainImpl := MulNegOfNegOfPosSubLeIffLeAddTheory.matrixLeSqrt_2 hEnvIdentity hσ (fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => J0Impl) ζ hQMembership_3 hLogIdentity_193
    hScEqBy_3 hsh hε0 hε zero_le_one hValueNonneg hBZ hP
  refine hmainImpl.trans ?_
  unfold ResidueFamilyEstimates.oneInProof
  exact sqrtLePow_5 hT hcard1 hCardEqCardLeOfInjective hLogEqLogNonneg_8 hLogIdentity_193 hEnvIdentity.2.2

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

end
