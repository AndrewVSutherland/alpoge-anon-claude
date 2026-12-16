module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.FamSmul
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory.CoeInjLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' Q : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]

def eqvFam {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc Q a) (c : ℝ≥0) (hc : c ≤ 1) : w.AtTopMeasureCondition sc Q (c • a) where
  Y X := c • J.Y X
  eqv := (FamImpl.smul c J.toNeZeroSubmoduleZModDigitsData.toFamImpl).eqv
  mean := (FamImpl.smul c J.toNeZeroSubmoduleZModDigitsData.toFamImpl).mean
  fix := (FamImpl.smul c J.toNeZeroSubmoduleZModDigitsData.toFamImpl).fix
  approx X hX := w.valueNonnegFin (J.approx X hX) hc (by linarith [sc.tEqLeSelfPowLe, sc.maxBound])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [ArithmeticGaussianGeometry.resIdentity]
    show dist (c • w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n (fun m μ => c * a m μ) E) ≤ sc.e
    rw [w.coneIdentity_14 P J.of_applyInProof c hE.1, RadialMetricAction.distIdentity]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  of_applyInProof := J.of_applyInProof.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [Pi.smul_apply, Pi.smul_apply, h0, _root_.smul_zero])
  hat := J.hat
  hCardBound := J.hCardBound

theorem famIdentity_15 (c : ℝ≥0) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, FamImpl w (Γ α))
    (X : MixedSampleSpace → ∀ α, Γ α) : (FamImpl.smul c (FamImpl.productSubmodules F)).Y X = (FamImpl.productSubmodules fun α => FamImpl.smul c (F α)).Y X := by
  show c • boxSum Finset.univ (fun α => (F α).Y fun o => X o α) =
    boxSum Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold boxSum
  induction (Finset.univ : Finset σ).toList with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons α l ih => rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, RadialMetricAction.boxIdentity, ih]

theorem sqrtIdentity_3 (e : ℝ) (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem addBound_588 (hT : TendstoNhdsCondition sc) : 3 * oneInProof sc 2 + oneInProof sc 3 ≤ oneInProof sc 4 := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  have hPowEqPolynomial : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have h23 : oneInProof sc 2 ≤ oneInProof sc 3 := by
    unfold oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowEqLeTrans_3 : (2 : ℝ) ^ 81 ≤ sc.T := le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 81)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT0Impl
  have h4 : (4 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 81) := by
    have e4 : ((2 : ℝ) ^ 81) ^ ((2 : ℝ) / 81) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← e4]
    exact Real.rpow_le_rpow (by positivity) hPowEqLeTrans_3 (by norm_num)
  have hsplit : oneInProof sc 3 = oneInProof sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ := by
    unfold oneInProof
    rw [← Real.rpow_neg hPowEqPolynomial.le, ← Real.rpow_add hPowEqPolynomial]
    norm_num
  have hRpowPosOfPosIdentity : (0 : ℝ) < oneInProof sc 4 := by unfold oneInProof; positivity
  have hinv : (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have h3 : oneInProof sc 3 ≤ oneInProof sc 4 / 4 := by
    rw [hsplit]
    calc oneInProof sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ oneInProof sc 4 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hinv hRpowPosOfPosIdentity.le
      _ = oneInProof sc 4 / 4 := by ring
  linarith

theorem famZModGtCard {a : σ → ℕ → ℝ → ℝ≥0} (hT : TendstoNhdsCondition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (a α)) (ζ' : ∀ α, NeZeroFamZModCellData w sc (q' α) (a α)) (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α))
    (hζ' : ∀ α, NeZeroSubmoduleZModData (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.AtTopMeasureCondition sc (Q α) (a α))
    (hMatrixIdentity_15 : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (leOne_6 : ∀ α, w.AtTopMeasureCondition sc (q' α) (a α)) :
    CondSuccCondition (famZMod_4 (1 / 2) q' (FamilyOperations.add (FamImpl.filterLocal (1 / 2)) (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))))
      (FamImpl.box (FamImpl.filterLocal (1 / 2)) (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl)))
      (oneInProof sc 4 * √(Fintype.card σ)) := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  have hPowEqPolynomial : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]; norm_num
  have hDimEqDimBound : (3 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_div]; norm_num
  have hcTImpl : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [hc]
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT0Impl
    calc (sc.T)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have ltTransPolynomialIdentityLt : ∀ α, (3 / 4 : ℝ≥0) • a α = (1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α) := fun α => by
    funext m μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← NNReal.coe_inj]
    push_cast
    ring
  have hEqvFamIdentity_2 : ∀ α, w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • a α) := fun α => eqvFam (_J α) _ hc1
  have hAddIdentity_314 : ∀ α, w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    ltTransPolynomialIdentityLt α ▸ eqvFam (_J α) _ hDimEqDimBound
  have hEqvFamIdentity_3 : ∀ α, w.AtTopMeasureCondition sc (q α) ((1 / 2 : ℝ≥0) • a α) := fun α => eqvFam (hMatrixIdentity_15 α) _ hc1
  have hAddIdentity_325 : ∀ α, w.AtTopMeasureCondition sc (q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    ltTransPolynomialIdentityLt α ▸ eqvFam (hMatrixIdentity_15 α) _ hDimEqDimBound
  have hEqvFamIdentity : ∀ α, w.AtTopMeasureCondition sc (q' α) ((1 / 2 : ℝ≥0) • a α) := fun α => eqvFam (leOne_6 α) _ hc1
  have hAddIdentity_413 : ∀ α, w.AtTopMeasureCondition sc (q' α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    ltTransPolynomialIdentityLt α ▸ eqvFam (leOne_6 α) _ hDimEqDimBound
  have hqQ : ∀ α, (q α : ℝ) ≤ Q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) (hQ α)
  have realInProof_54 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hcoordEach_2) (hq α)
  have hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (hqQ α)) (hLogLePow_11 α)
  have hLogIdentity_15 : ∀ α, Real.log (q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (realInProof_54 α)) (hlq α)
  have hMulEqHq : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (realInProof_54 α) (by positivity)) (hQ α)
  choose hZeroGe_11 _ hMatrixEqBy_2 using fun α => existsOneDivInvAnti hT (hlq α) (hEqvFamIdentity_3 α)
  choose leOne_10 _ hBallEqClosedBallSubsetBall using fun α => existsOneDivInvAnti hT (hlq α) (hAddIdentity_325 α)
  choose leOne_7 _ leOne_8 using fun α => existsOneDivInvAnti hT (hLogIdentity_15 α) (hEqvFamIdentity α)
  choose leOne_9 _ leOne_11 using fun α => existsOneDivInvAnti hT (hLogIdentity_15 α) (hAddIdentity_413 α)
  have hA := fun α => famSmul (1 / 2) (hQ α) (hLogLePow_11 α) hT (_J α) (hEqvFamIdentity_2 α) (hAddIdentity_314 α) (hBallEqClosedBallSubsetBall α) (hζ α) (hMatrixEqBy_2 α)
  have hA' := fun α => famSmul (1 / 2) (hMulEqHq α) (hLogLePow_11 α) hT (_J α) (hEqvFamIdentity_2 α) (hAddIdentity_314 α) (leOne_11 α) (hζ' α) (leOne_8 α)
  have hLogEqBy_17 : 0 ≤ oneInProof sc 2 := by unfold oneInProof; positivity
  set E2 := (1 + ((1 / 2 : ℝ≥0) : ℝ)) * oneInProof sc 2 with hE2Impl
  have hNeZeroDistinct_4 : 0 ≤ E2 := by rw [hE2Impl, hc]; positivity
  have hFamGt_5 : CondSuccCondition (FamImpl.productSubmodules fun α => FamImpl.smul (1 / 2) (ζ α).toFamImpl) (FamImpl.productSubmodules fun α => (hZeroGe_11 α).toFamImpl)
      (E2 * √(Fintype.card σ)) := by
    have h := FamilyOperations.CondSuccCondition.productSubmodules (e := fun _ => E2) hA
    beta_reduce at h
    rwa [sqrtIdentity_3 E2 hNeZeroDistinct_4] at h
  have hFamGt_7 : CondSuccCondition (FamImpl.productSubmodules fun α => FamImpl.smul (1 / 2) (ζ' α).toFamImpl) (FamImpl.productSubmodules fun α => (leOne_7 α).toFamImpl)
      (E2 * √(Fintype.card σ)) := by
    have h := FamilyOperations.CondSuccCondition.productSubmodules (e := fun _ => E2) hA'
    beta_reduce at h
    rwa [sqrtIdentity_3 E2 hNeZeroDistinct_4] at h
  have hB := famGtCard_4 (q := q) (q' := q') (Q := Q) (a := fun α => (1 / 2 : ℝ≥0) • a α)
    (θ := 1 / 2) hcTImpl hc1 hT hσ hZeroGe_11 leOne_7 hMatrixEqBy_2 leOne_8 hq hQ hLogLePow_11 hEqvFamIdentity_2
  have valuationAlgebraMap_5 : CondSuccCondition (FamilyOperations.add (FamImpl.filterLocal (1 / 2)) (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)))
      (distDistBound (1 / 2) id (FamImpl.productSubmodules fun α => (hZeroGe_11 α).toFamImpl)) (E2 * √(Fintype.card σ)) := by
    intro X hX
    have e1 : (FamilyOperations.add (FamImpl.filterLocal (1 / 2)) (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))).Y X =
        (1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X ⊞₂ (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)).Y X := rfl
    have e2 : (distDistBound (1 / 2) id (FamImpl.productSubmodules fun α => (hZeroGe_11 α).toFamImpl)).Y X =
        (FamImpl.productSubmodules fun α => (hZeroGe_11 α).toFamImpl).Y X ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X := rfl
    rw [e1, e2, boxMidIdentityEq ((FamImpl.productSubmodules fun α => (hZeroGe_11 α).toFamImpl).Y X)]
    refine le_trans (distBound _ _ _ _) ?_
    rw [dist_self, zero_add, famIdentity_15]
    exact hFamGt_5 X hX
  intro V hV
  have hV2 : IsUniformLocal fun o => (V o).2 := submoduleHASubmodule (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
  have h1 := ResidueFamilyEstimates.CondSuccCondition.famZMod_4 (q' := q') (1 / 2) valuationAlgebraMap_5 V hV
  have h2 := hB V hV
  have h3 : dist ((FamImpl.box (FamImpl.filterLocal (1 / 2)) (FamImpl.productSubmodules fun α => (leOne_7 α).toFamImpl)).Y V)
      ((FamImpl.box (FamImpl.filterLocal (1 / 2)) (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl))).Y V) ≤
        E2 * √(Fintype.card σ) := by
    have e3Impl : ∀ (y : FamImpl w (∀ α, ZMod (q' α))),
        (FamImpl.box (FamImpl.filterLocal (1 / 2)) y).Y V =
          (FamImpl.filterLocal (1 / 2) : FamImpl w (∀ α, ZMod (q α))).Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) :=
      fun _ => rfl
    rw [e3Impl, e3Impl]
    refine le_trans (distBound _ _ _ _) ?_
    rw [dist_self, zero_add, famIdentity_15, dist_comm]
    exact hFamGt_7 _ hV2
  have hs := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hE := addBound_588 hT
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ E2 * √(Fintype.card σ) + oneInProof sc 3 * √(Fintype.card σ) + E2 * √(Fintype.card σ) := by
      gcongr
    _ = (3 * oneInProof sc 2 + oneInProof sc 3) * √(Fintype.card σ) := by rw [hE2Impl, hc]; ring
    _ ≤ oneInProof sc 4 * √(Fintype.card σ) := mul_le_mul_of_nonneg_right hE hs

end ArtinLSeries.RampProfiles.PowLeNamesTheory.CoeInjLeOneTheory
