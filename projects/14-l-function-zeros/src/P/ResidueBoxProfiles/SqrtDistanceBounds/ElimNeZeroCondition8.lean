module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ValuePosDivPos
public import P.ResidueBoxProfiles.SqrtDistanceBounds.MatrixMatrix
public import P.ResidueBoxProfiles.SqrtDistanceBounds.Matrix2
public import P.ResidueBoxProfiles.SqrtDistanceBounds.DistLeSqrt
public import P.ResidueBoxProfiles.SqrtDistanceBounds.OfApplyFam
public import P.ResidueBoxProfiles.RampProfileBounds.ExistsNeZeroLogCondition
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

private theorem powBoundInProof_1455 {T a b c : ℝ} (hT : 1 ≤ T) (h : a + b ≤ c) : T ^ a * T ^ b ≤ T ^ c := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hT h

def ElimNeZeroCondition_14 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ →
    sc.T ^ C * elimInProof_9 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log elimInProof_9 → envInProof ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
        ∀ (v : Fin 3) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9),
          IsUniformLocal (fun o => (B' o, Z o)) →
            conePairing ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o))) (entropyFiltration w.A.toGaussianGeometry B') ≤ C * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)

theorem matrixLogBound_2 : ElimNeZeroCondition_14 := by
  obtain ⟨toXInProof, hK⟩ := matrixInProof_102.logBound_118
  refine ⟨toXInProof, 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 _ _ _ _ hN hR hOneLeMul_3 subschemeInProof_2 placeInProof_29 hMulLeAlgebraicNumbers hLogIdentity_145 elimInProof_181 elimInProof_189
    sqrtInProof_49 hLogEqLeTrans_3 sqrtInProof_62 J sqrtInProof_39 minLeMinRight v B' Z hBZ
  classical
  have hZModEqBy_2 : IsUniformLocal B' := ((indepIff (E := B') (E' := Z)).1 hBZ).1
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hM : Fintype.card (SubringOrderExponentTestData Φ β r) = 0 := Fintype.card_eq_zero
    have hH : H B' = 0 := by
      rw [logIdentity_4 hZModEqBy_2, Fintype.card_pi]
      simp
    have h2 : radius (entropyFiltration w.A.toGaussianGeometry B') ^ 2 = H B' := radius_sq_entropyFiltration_eq_entropy hZModEqBy_2.1
    rw [hH] at h2
    have hn : dist (entropyFiltration w.A.toGaussianGeometry B') 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    rw [dist_eq_zero.1 hn, matrixEqZero, hM]
    simp
  have hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc := hR.env.subfieldIdentity_2
  have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ sc.T := hscImpl.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) coefficientNormInProof_3
  have ncardInProof_5 : (1000 : ℝ) ≤ sc.T := by
    refine le_trans ?_ coefficientNormInProof_3
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hPowIdentity_893 : (4 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 243).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) coefficientNormInProof_3
  clear coefficientNormInProof_3
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hLogLePow_14 : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hCardLePow
  have hM1 : (1 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by exact_mod_cast Fintype.card_pos
  have hM0Impl : (0 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by linarith
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hElimEqCastPos : (0 : ℝ) < elimInProof_9 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne elimInProof_9)
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hLeTransIdentity_37 : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := by
    have h4 : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 := by
      have ha : (1 : ℝ) ≤ 4 ^ artinLSeriesCutOutInWeight β r := one_le_pow₀ (by norm_num)
      have hb : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hExpBound_10
    calc (Q : ℝ) = 1 * Q := by ring
      _ ≤ 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h4 hAevalGtElim.le
      _ ≤ FixMemMvPolynomialSymplecticGroup := hOneLeMul_3
  have hElimEqLeTrans : (elimInProof_9 : ℝ) * sc.T ^ 10 ≤ Q := by
    have e : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
    have h : sc.T ^ (10 : ℝ) * elimInProof_9 ≤ Q := placeInProof_29
    rw [e] at h
    rw [mul_comm]
    exact h
  have hElimEqLeTrans_4 : (elimInProof_9 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hElimEqCastPos.le hExpBound_10) hElimEqLeTrans
  have hLogEqLogLeLog_4 : Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) := elimInProof_181.trans hR.hUSLePow
  have mvPowerSeriesPderiv_2 : Real.log Q ≤ US := (Real.log_le_log hAevalGtElim hLeTransIdentity_37).trans elimInProof_181
  have hLogLePow_12 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := mvPowerSeriesPderiv_2.trans hR.hUSLePow
  have hLogEqLogLeLog_46 : Real.log elimInProof_9 ≤ US := (Real.log_le_log hElimEqCastPos hElimEqLeTrans_4).trans mvPowerSeriesPderiv_2
  have hLogNonneg : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have logInProof_158 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY hT0Impl, mul_pos sc.valuePos_2 hAevalGtElim]
  set ρ : ℝ≥0 := (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) with hMaxSqrtEqMax
  have algebraMapInProof_148 : (1 : ℝ) ≤ (ρ : ℝ) := by
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by have := hN.hOneLeR; unfold artinLSeriesCutOutInWeight_2; omega
    rw [hMaxSqrtEqMax]
    exact_mod_cast this
  have kInProof : (0 : ℝ) < (ρ : ℝ) := by linarith
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := hK hN (hR.mono le_rfl) hLogIdentity_145 elimInProof_181 J
  have hsup := hR.logInProof_10 (matrixInProof_481 η r k₀) (matrixInProof_478 η r k₀)
  obtain ⟨Js⟩ := hsup.1 Q hLogEqLeTrans_3 mvPowerSeriesPderiv_2
  obtain ⟨hXInProof_4, -⟩ := hsup.2 elimInProof_9 sqrtInProof_49 hLogEqLogLeLog_46
  have hvImpl : ∀ u : ℤ, (some (onePointZMod_3 v) : SpecAlgebraicClosureCarrier) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : onePointZMod_3 v = u := Option.some.inj hu
    subst hu'
    fin_cases v <;> simp [onePointZMod_3]
  have realInProof_71 : ((artinLSeriesCutOutInWeight β r : ℕ) : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (SqrtBoxTheory.cardBound_57 (Φ := Φ) hN).2.trans hLogLePow_14
  have hPowBound_80 : ∀ _ _ : SubringOrderExponentTestData Φ β r, (3 : ℝ) ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ FixMemMvPolynomialSymplecticGroup := by
    intro _ _
    have ltTransPolynomialIdentityLt : (3 : ℝ) ^ artinLSeriesCutOutInWeight β r ≤ 4 ^ artinLSeriesCutOutInWeight β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpos : 0 ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ltTransPolynomialIdentityLt hpos]
  have hsh := ShiftedCoefficientFamilies.fullGtCore_2 (w := w) (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r)
    (Q := fun _ => FixMemMvPolynomialSymplecticGroup) (Q' := fun _ => Q) (g := fun x => matrixInProof_102.dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) hscImpl
    (some (onePointZMod_3 v)) hvImpl (2 * r : ℝ≥0) realInProof_71 labOfApply (fun x => (labOfApply x).of_applyInProof) (fun x => (labOfApply x).le_one) hPowBound_80
    (fun _ => logInProof_158) (fun _ => hLogEqLogLeLog_4) hLogLePow_14
  have hNatDegreeLeN : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : MixedSampleSpace → SubringOrderExponentTestData Φ β r → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      conePairing (ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (ShiftedCoefficientFamilies.mulVecInProof (2 * r : ℝ≥0)
               (fun x : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) E (some (onePointZMod_3 v)))
               (entropyFiltration (w.core P).W' B') ≤
        (ρ : ℝ) * conePairing (Cone.lNeCard (w.sys P h7) sc.n (fun _ => (matrixInProof_481 η r k₀).of_applyInProof h η) E)
          (entropyFiltration (w.core P).W' B') + 0 * radius (entropyFiltration (w.core P).W' B') := by
    intro P _ h7 E hE
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hle : ∀ (φ : Φ × Fin (r + 1)) (i : Fin (artinLSeriesCutOutInWeight β r + 1)) m μ,
        ShiftedCoefficientFamilies.mulVecInProof (2 * r : ℝ≥0) (fun x : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ ≤
          (ρ • (matrixInProof_481 η r k₀).of_applyInProof h η) m μ := by
      intro φ i m μ
      have e1 := (matrixInProof_102.matrixMulVec_3 hN hN.hOneLeR (φ.2 : ℕ)).1
      have e2 := (matrixInProof_102.matrixMulVec_3 hN hN.hOneLeR (φ.2 : ℕ)).2
      have e : ShiftedCoefficientFamilies.mulVecInProof (2 * r : ℝ≥0)
          (fun x : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ =
          ρ * (matrixInProof_102 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ (φ.2 : ℕ)) (i : ℕ)).of_applyInProof h η m μ := by
        rw [show ShiftedCoefficientFamilies.mulVecInProof (2 * r : ℝ≥0) (fun x : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ =
          ShiftedCoefficientFamilies.mulVecInProof (Φ := Unit) (r := artinLSeriesCutOutInWeight β r) (2 * r : ℝ≥0)
            (fun b => matrixInProof_102.dotProductInProof h η β r k₀ (φ.2 : ℕ) (b.2 : ℕ)) () from rfl, e1, e2]
        rfl
      rw [e]
      show ρ * _ ≤ ρ * _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [MatrixInProof.of_applyInProof]
      split_ifs
      · exact matrixUnfold_2 hN.hValueNonpos hN.hOneLeR hN.hValuePos_2 (φ, i) m _
      · exact le_rfl
    have mkRep := matrixMatrix_13 (w := w) P h7 sc.n
      (ShiftedCoefficientFamilies.mulVecInProof (2 * r : ℝ≥0) (fun x : SubringOrderExponentTestData Φ β r => matrixInProof_102.dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (fun φ i => MeasurableCondition.smul (labOfApply (φ, i)).of_applyInProof _) (Js.of_applyInProof.smul ρ) hle hE (onePointZMod_3 v) hZModEqBy_2.1
    have hm : Cone.lNeCard (w.sys P h7) sc.n (fun _ => ρ • (matrixInProof_481 η r k₀).of_applyInProof h η) E =
        ρ • Cone.lNeCard (w.sys P h7) sc.n (fun _ => (matrixInProof_481 η r k₀).of_applyInProof h η) E :=
      Cone.coreIdentityConeEq (w.sys P h7) (fun _ => Js.of_applyInProof) ρ hE
    rw [hm, matrixIdentity_4] at mkRep
    linarith
  have hUnfoldIdentity_23 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hT0Impl.le _
  have fullCondition : ResidueFamilyEstimates.oneInProof sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold ResidueFamilyEstimates.oneInProof; congr 1; norm_num
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 243 : ℝ) := by
    have h1 : (4 : ℝ) ^ ((243 : ℕ) : ℝ) ≤ sc.T := by
      rw [Real.rpow_natCast]
      exact hPowIdentity_893
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 243)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hByIdentity_839 : ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 / 4 := by
    rw [fullCondition, Real.rpow_neg hT0Impl.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hD := MulNegOfNegOfPosSubLeIffLeAddTheory.matrixLeSqrt_2 (w := w) hscImpl hLogLePow_14 (fun _ : SubringOrderExponentTestData Φ β r => Js) hXInProof_4 hElimEqLeTrans hLogLePow_12 hMulLeAlgebraicNumbers
    hsh hUnfoldIdentity_23 hByIdentity_839 (by positivity : (0 : ℝ) ≤ (ρ : ℝ)) le_rfl hBZ hNatDegreeLeN
  set X : MixedSampleSpace → BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q) := fun o => zMod_2 (B' o) (Z o) with hAlgebraMapEqEval
  have hX : IsUniformLocal X := EnvBoxTheory_2.addGt_25 hBZ (fun z α => ((z α).val : ZMod Q))
  set ξ := ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0) (ShiftedCoefficientFamilies.famZMod (2 * r : ℝ≥0) labOfApply)
    with hξ
  have valuationAlgebraMap_5 : CondSuccCondition (setoidInProof (β := β) (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (ξ.smul ρ⁻¹)
      ((ρ⁻¹ : ℝ≥0) * ((artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))) :=
    CondSuccCondition.smul _ (ShiftedCoefficientFamilies.evalIdentity_33 _ _ hMatrixConditionGt)
  have hd := valuationAlgebraMap_5 X hX
  set F := entropyFiltration w.A.toGaussianGeometry B' with hF
  have hn2 : radius F ^ 2 = H B' := radius_sq_entropyFiltration_eq_entropy hZModEqBy_2.1
  have hH : H B' = Fintype.card (SubringOrderExponentTestData Φ β r) * Real.log Q := by
    rw [logIdentity_4 hZModEqBy_2, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ, Nat.cast_pow,
      Real.log_pow]
  have hAddBound_16 : radius F = Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) * Real.log Q) := by
    rw [← hH, ← hn2, Real.sqrt_sq (valueNonneg _)]
  have L := RadialMetricAction.matrixLeDist F ((setoidInProof (β := β) (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)
    ((ξ.smul ρ⁻¹).Y X)
  rw [RadialMetricAction.matrixIdentity F, RadialMetricAction.matrixIdentity F] at L
  have L' := sub_le_iff_le_add'.mp L
  have hx₁ : conePairing ((ξ.smul ρ⁻¹).Y X) F = ((ρ⁻¹ : ℝ≥0) : ℝ) * conePairing (ξ.Y X) F := matrixIdentity_4 _ _ _
  have hρr : ((ρ : ℝ≥0) : ℝ) = (artinLSeriesCutOutInWeight_2 β r : ℝ) := by rw [hMaxSqrtEqMax]; simp
  have hdist : dist ((setoidInProof (β := β) (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)
      ((ξ.smul ρ⁻¹).Y X) ≤ ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    refine hd.trans (le_of_eq ?_)
    have hr0 : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≠ 0 := by rw [← hρr]; linarith
    rw [NNReal.coe_inv, hρr]
    field_simp
  set S := Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) * Real.log Q) with hSdef
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hMdefImpl
  set u := sc.T ^ (1 / 2000 : ℝ) with hu
  clear_value S
  clear_value M u
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg hT0Impl.le _
  have hu2 : u ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hOneLeSM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0Impl
  have hSqrtEqSqrtNonneg_2 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hSqrtEqBy_11 : 1 ≤ Real.sqrt M := by
    have h := Real.sqrt_le_sqrt hM1
    rwa [Real.sqrt_one] at h
  have hSqrtIdentity_10 : Real.sqrt M ≤ M := by
    calc Real.sqrt M = Real.sqrt M * 1 := by ring
      _ ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_left hSqrtEqBy_11 hSqrtEqSqrtNonneg_2
      _ = M := hOneLeSM
  have hS0 : 0 ≤ S := by rw [hSdef]; exact Real.sqrt_nonneg _
  have hSLeMul : S ≤ Real.sqrt M * u := by
    rw [hSdef, ← Real.sqrt_sq hu0, ← Real.sqrt_mul hM0Impl]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hLogLePow_12.trans_eq hu2.symm) hM0Impl)
  have hModularFormEqBy : ResidueFamilyEstimates.oneInProof sc 6 ^ 2 = sc.T ^ (-(2 / 729 : ℝ)) := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    congr 1
    norm_num
  have hPowEqSqNonneg_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := sq_nonneg _
  have f2 : ResidueFamilyEstimates.oneInProof sc 5 * u ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := by
    rw [fullCondition, hu, hModularFormEqBy]; exact powBoundInProof_1455 coefficientNormInProof (by norm_num)
  have f3Impl : u ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * sc.T := by
    rw [hu, hModularFormEqBy]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (-(2 / 729 : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T ^ (-(2 / 729 : ℝ)) * sc.T := by rw [Real.rpow_add hT0Impl, Real.rpow_one]
  have hE1 : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold ResidueFamilyEstimates.oneInProof; congr 1; norm_num
  have hUnfoldIdentity_9 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by rw [hE1]; exact Real.rpow_nonneg hT0Impl.le _
  have f4 : ResidueFamilyEstimates.oneInProof sc 1 * u ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := by
    rw [hE1, hu, hModularFormEqBy]; exact powBoundInProof_1455 coefficientNormInProof (by norm_num)
  have f5 : 1000 * sc.e * sc.T ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := by
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hscImpl.2.2
    have h0 : 1000 * sc.e ≤ sc.T * sc.T ^ (-20 : ℝ) := mul_le_mul ncardInProof_5 he sc.valuePos.le hT0Impl.le
    have h1 : 1000 * sc.e * sc.T ≤ sc.T * sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right h0 hT0Impl.le
    have h2 : sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-18 : ℝ) := by
      rw [show sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) * sc.T ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hT0Impl, ← Real.rpow_add hT0Impl]
      norm_num
    rw [hModularFormEqBy]
    exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)))
  have a1 : ((ρ⁻¹ : ℝ≥0) : ℝ) * (ResidueFamilyEstimates.oneInProof sc 5 * S) ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by
    have hri : ((ρ⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv]; exact inv_le_one_of_one_le₀ algebraMapInProof_148
    have b4Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 * S := mul_nonneg hUnfoldIdentity_23 hS0
    have c1 := mul_le_mul_of_nonneg_right hri b4Impl
    have b1Impl := mul_le_mul_of_nonneg_left hSLeMul hUnfoldIdentity_23
    have b2Impl : Real.sqrt M * (ResidueFamilyEstimates.oneInProof sc 5 * u) ≤ Real.sqrt M * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 :=
      mul_le_mul_of_nonneg_left f2 hSqrtEqSqrtNonneg_2
    have b3Impl : Real.sqrt M * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 ≤ M * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := mul_le_mul_of_nonneg_right hSqrtIdentity_10 hPowEqSqNonneg_6
    linarith
  have a2 : Real.sqrt M / sc.T * S ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0Impl]
    have b1Impl := mul_le_mul_of_nonneg_left hSLeMul hSqrtEqSqrtNonneg_2
    have b2Impl : Real.sqrt M * (Real.sqrt M * u) = M * u := by rw [← mul_assoc, hOneLeSM]
    have c := mul_le_mul_of_nonneg_left f3Impl hM0Impl
    linarith
  have a3 : 1000 * sc.e * sc.T * M ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := mul_le_mul_of_nonneg_right f5 hM0Impl
  have a4Impl : S * (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M) ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by
    have b1Impl : S * (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M) ≤ Real.sqrt M * u * (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M) :=
      mul_le_mul_of_nonneg_right hSLeMul (mul_nonneg hUnfoldIdentity_9 hSqrtEqSqrtNonneg_2)
    have b2Impl : Real.sqrt M * u * (ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt M) = M * (ResidueFamilyEstimates.oneInProof sc 1 * u) := by
      linear_combination (u * ResidueFamilyEstimates.oneInProof sc 1) * hOneLeSM
    have c := mul_le_mul_of_nonneg_left f4 hM0Impl
    linarith
  have valuationInProof_94 : ((ρ⁻¹ : ℝ≥0) : ℝ) * conePairing (ξ.Y X) F ≤
      ((ρ⁻¹ : ℝ≥0) : ℝ) * (ResidueFamilyEstimates.oneInProof sc 5 * S) + Real.sqrt M / sc.T * S + 1000 * sc.e * sc.T * M := by
    have h := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg (ρ⁻¹))
    have hr : ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ) = 1 := by rw [NNReal.coe_inv]; exact inv_mul_cancel₀ kInProof.ne'
    calc ((ρ⁻¹ : ℝ≥0) : ℝ) * conePairing (ξ.Y X) F ≤ _ := h
      _ = ((ρ⁻¹ : ℝ≥0) : ℝ) * (ResidueFamilyEstimates.oneInProof sc 5 * S) + (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (Real.sqrt M / sc.T * S) +
          (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (1000 * sc.e * sc.T * M) := by ring
      _ = _ := by rw [hr]; ring
  have hmdImpl := mul_le_mul_of_nonneg_left hdist (valueNonneg F)
  rw [hAddBound_16] at hmdImpl L'
  rw [hx₁] at L'
  have hpos := mul_nonneg hPowEqSqNonneg_6 hM0Impl
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory
