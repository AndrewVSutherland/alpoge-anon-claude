module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.PairRev
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt2
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.ResidueBoxProfiles.ShiftedFamilyCores.LogLeMax
public import P.ResidueBoxProfiles.ShiftedFamilyCores.RevMotive

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Pair

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem zModGt_101 (v : SpecAlgebraicClosureCarrier) (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A : MixedSampleSpace → ∀ α, ZMod (Q α))
    (eqvInProof_52 : IsUniformLocal (pairVariables X A)) (α : Φ × Fin (r + 1)) :
    IsUniformLocal (fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α) := by
  obtain ⟨-, hA, hIndepIff_26⟩ := indepIff.1 eqvInProof_52
  have hPowEqDrop : IsUniformLocal fun o => A o α := ((iffCardSubmoduleIndep (E := fun α o => A o α)).1 hA).1 α
  have hi : Indep (fun o => A o α) X :=
    AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 (Y := fun o => A o α) hIndepIff_26.symm (fun ω ω' h => congrFun h α)
  exact (Indep.mvPolynomialDvdAeval hPowEqDrop hi fun x => Equiv.addRight (((polynomialIdentityGt_2 v (lift x) α : ℤ)) : ZMod (Q α))).1

private theorem powBoundInProof_674 {T : ℝ} (hT : 100 ≤ T) : toFunToLex (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have hT0Impl : 0 < T := by linarith
  unfold toFunToLex
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul hT0Impl.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e3Impl : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have e4 : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [e3Impl, e4]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

private theorem mulLePow_138 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {N : ℝ} (hN : N ≤ sc.T ^ (1 / 1000 : ℝ)) :
    N * sc.e ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have he := hscImpl.2.2
  have he0 := sc.valuePos
  rcases le_or_gt N 0 with inlInr | inlInr
  · have : N * sc.e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg inlInr he0.le
    exact this.trans (Real.rpow_nonneg hT0Impl.le _)
  calc N * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) := mul_le_mul hN he he0.le (by positivity)
    _ = sc.T ^ ((1 / 1000 : ℝ) + (-20)) := (Real.rpow_add hT0Impl _ _).symm
    _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem powGtDist_2 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α)) (differentiableOnEqExp : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (eqvInProof_52 : IsUniformLocal (pairVariables X A)) :
    sc.ω.EvalGtNcardCondition (sc.T ^ (-(1 / 2 : ℝ))) fun P =>
      dist (w.A.reduceFiltration P (zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A)))
        (boxSum Finset.univ (fun α => wt ρ₀ α •
            w.A.reduceFiltration P ((J α).Y fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α)) ⊞₂
          normLeBoundedContinuousFunction (w.A.res P) (fun α o => A o α) (wt ρ₀)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  classical
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have he0 := sc.valuePos
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have logNumberField_3 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨-, hA, -⟩ := indepIff.1 eqvInProof_52
  obtain ⟨hPowEqDrop, hAI⟩ := (iffCardSubmoduleIndep (E := fun α o => A o α)).1 hA
  have hB := zModGt_101 v X A eqvInProof_52
  have hwt : ∀ α : Φ × Fin (r + 1), (wt ρ₀ α : ℝ) ≤ sc.T := by
    intro α
    have h1 : ((r - (α.2 : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r _
    simp only [wt, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have hExpBound_10 : (10 : ℝ) ^ 10 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hscImpl.1
  have hEBound : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := hscImpl.2.2
    have memComplSingletonIff : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 20
    rw [Real.rpow_neg hT0Impl.le, memComplSingletonIff] at h
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hTe : sc.T * sc.e ≤ 1 := by
    have h := eBound_10 coefficientNormInProof he0 hEBound
    calc sc.T * sc.e ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_left h hT0Impl.le
      _ = 1 := mul_inv_cancel₀ hT0Impl.ne'
  obtain ⟨hAddOrderOfEqN, logMax_19, hELeL, hPowLeL_2, he1⟩ := tLePow_2 coefficientNormInProof hIndepGt he0 hEBound
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans hIndepGt
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.hPowBound
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) + 1 with hXIdentity_2
  have hN1 : (1 : ℝ) ≤ N := by simp [hXIdentity_2]; positivity
  have hN2 : (N : ℝ) ≤ 2 * sc.T := by
    have : (N : ℝ) = Fintype.card (Φ × Fin (r + 1)) + 1 := by simp [hXIdentity_2]
    linarith
  set B := fun α : Φ × Fin (r + 1) => fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α with hBdefImpl
  have hentry : zModLift v ρ₀ (famZMod_11 ρ₀ J) (pairVariables X A) =
      (boxSum Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂ normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α o => A o α) (wt ρ₀) := by
    rw [← spanIdentity_136 w.A.toGaussianGeometry ⟨2, by norm_num, by norm_num⟩ ρ₀ A hA]
    rfl
  have hUniv_3 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.IsHomogeneousSubalgebraCondition (wt ρ₀ α • (J α).Y (B α)) (sc.T * sc.G) (sc.T * sc.G) (sc.T * sc.e) := by
    intro α _
    refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono (w := w) (PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul w ((J α).approx _ (hB α)) (wt ρ₀ α)) ?_ ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) he0.le
  have hUniv_4 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), (wt ρ₀ α • (J α).Y (B α)).firstMoment = 0 := by
    intro α _
    rw [L2Filtration.mulIdentity_2, (J α).mean _ (hB α), mul_zero]
  obtain ⟨hInrEqEval, hJLeIsLocalRing⟩ := w.spanGtDist Finset.univ (N := N) (by simp [hXIdentity_2]) (by simp [hXIdentity_2])
    (fun α => wt ρ₀ α • (J α).Y (B α)) (fun _ => 1) sc.ω (e₁ := sc.e) hUniv_4 hUniv_3 (fun _ _ => le_rfl)
    (by nlinarith) (mul_nonneg hT0Impl.le (by linarith)) (mul_pos hT0Impl he0) hTe he0 rfl
    (logBound_424 coefficientNormInProof hTe hAddOrderOfEqN logMax_19 hELeL he0 (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) (hExpBound_10.trans hAddOrderOfEqN)) hN1
      (by linarith) hG1Impl hΛ)
  have hUniv_2 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.IsHomogeneousSubalgebraCondition (wt ρ₀ α • entropyFiltration w.A.toGaussianGeometry (fun o => A o α)) (10 * sc.T ^ 6) (4000 * sc.T ^ 2)
        (sc.T * (sc.T ^ 3)⁻¹) := by
    intro α _
    have hH : H (fun o => A o α) ≤ sc.T ^ 2 := by
      refine (ZeroFreeHalfPlane.logBound_3 (hPowEqDrop α).1).trans ?_
      rw [ZMod.card]
      nlinarith [differentiableOnEqExp α]
    have coefficientNormMvPolynomial : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
    refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono (w := w) (PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul w (algebraMapInProof_9 w (hPowEqDrop α).1 coefficientNormInProof (by positivity) coefficientNormMvPolynomial hH)
      (wt ρ₀ α)) ?_ ?_ ?_
    · rw [div_inv_eq_mul]
      calc (wt ρ₀ α : ℝ) * (10 * sc.T ^ 2 * sc.T ^ 3) ≤ sc.T * (10 * sc.T ^ 2 * sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ = 10 * sc.T ^ 6 := by ring
    · calc (wt ρ₀ α : ℝ) * (2000 * (sc.T + 1)) ≤ sc.T * (2000 * (sc.T + 1)) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ ≤ 4000 * sc.T ^ 2 := by nlinarith
    · exact mul_le_mul_of_nonneg_right (hwt α) (by positivity)
  have hFamIdentity_9 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      (wt ρ₀ α • entropyFiltration w.A.toGaussianGeometry (fun o => A o α)).firstMoment = 0 := by
    intro α _
    have h0 : (entropyFiltration w.A.toGaussianGeometry fun o => A o α).firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer (hPowEqDrop α).1)).1
    rw [L2Filtration.mulIdentity_2, h0, mul_zero]
  obtain ⟨hPa, -⟩ := w.spanGtDist Finset.univ (N := N) (by simp [hXIdentity_2]) (by simp [hXIdentity_2])
    (fun α => wt ρ₀ α • entropyFiltration w.A.toGaussianGeometry (fun o => A o α)) (fun _ => 1) sc.ω (e₁ := 1) hFamIdentity_9 hUniv_2
    (fun _ _ => le_rfl) (by nlinarith [pow_le_pow_left₀ (by norm_num) coefficientNormInProof 6]) (by positivity) (by positivity)
    (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ coefficientNormInProof (n := 2)]) one_pos rfl
    (logBound_417 hExpBound_10 hN1 hN2 hPowLeL_2 hΛ)
  simp only [one_smul] at hInrEqEval hJLeIsLocalRing hPa
  have hAnalyticAtEqCompOfEq_2 : w.IsHomogeneousSubalgebraCondition (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α o => A o α) (wt ρ₀)) _ _ _ := hPa
  set S₁ : ℝ := N * (sc.T * sc.G + 2) with hS₁
  set S₂ : ℝ := N * (10 * sc.T ^ 6 + 2) with hS₂
  set CoeffConstantZeroCondition : ℝ := 2 * S₁ + 2 * S₂ + 2 with hSb
  set L : ℝ := sc.G / sc.e with hL
  have hMulNonnegIdentity : 0 ≤ S₁ := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have hMulNonnegIdentity_11 : 0 ≤ S₂ := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK : 0 < (L ^ 10)⁻¹ := inv_pos.2 (pow_pos (div_pos (by linarith) he0) 10)
  have h3 := w.addGtDist hInrEqEval hAnalyticAtEqCompOfEq_2 he0 (S := CoeffConstantZeroCondition) (by linarith) (by linarith) hK sc.ω
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hJLeIsLocalRing h3
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hallImpl ?_ ?_
  · exact expLePow hExpBound_10 hTe hEBound hAddOrderOfEqN hPowLeL_2 logMax_19 hELeL he0 hN1 hN2 hG1Impl hΛ
  · intro P _ ⟨hPJ, hdimLe⟩
    have hsmImpl : (boxSum Finset.univ fun α => w.A.reduceFiltration P (wt ρ₀ α • (J α).Y (B α))) =
        boxSum Finset.univ fun α => wt ρ₀ α • w.A.reduceFiltration P ((J α).Y (B α)) := by
      congr 1
      funext α
      exact ArithmeticGaussianGeometry.resIdentity P _ _
    rw [hsmImpl] at hPJ
    have hmxImpl : w.A.reduceFiltration P (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α o => A o α) (wt ρ₀)) =
        normLeBoundedContinuousFunction (w.A.res P) (fun α o => A o α) (wt ρ₀) := resIdentity_25 w P hAI (fun α => (hPowEqDrop α).1) (wt ρ₀)
    rw [hmxImpl] at hdimLe
    rw [hentry]
    refine (dist_triangle _ (w.A.reduceFiltration P (boxSum Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂
      normLeBoundedContinuousFunction (w.A.res P) (fun α o => A o α) (wt ρ₀)) _).trans ?_
    refine (add_le_add hdimLe ((distBound _ _ _ _).trans (add_le_add hPJ (le_of_eq (dist_self _))))).trans ?_
    exact logLeMax hExpBound_10 hTe hEBound he0 hAddOrderOfEqN hPowLeL_2 logMax_19 hELeL hN1 hN2 hG1Impl

theorem zModLeDist_3 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α)) (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (eqvInProof_52 : IsUniformLocal (pairVariables X A)) :
    sc.ω.EvalGtNcardCondition (sc.T ^ (-(1 / 2 : ℝ))) fun P => ∀ α, ∀ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E' →
      eventProbability (fun o => E' o ≠ submoduleInProof_2 _ (lieLeNorm fun o' => zMod_23 (A o') (polynomialIdentityGt_2 v (lift (X o'))) α) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
      dist (w.A.reduceFiltration P ((J α).Y fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α)) (w.coneImpl P sc.n (g α) E') ≤
        3 / sc.T := by
  classical
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hInvPosIdentity : 0 < sc.T⁻¹ := by positivity
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.valuePos.le hT0Impl.le
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ hT0Impl]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ hT0Impl.ne'
      have := sc.addLeLog
      rw [one_div] at this
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.hPowBound_2]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one hInvPosIdentity.le (by rw [inv_le_one₀ hT0Impl]; linarith) (by norm_num)
    have : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have hPY : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.existsComputableEffectiveCase P hP).2 _
  have hq : ∀ (q : ℕ) [NeZero q], 10 * sc.Y ^ sc.n ≤ sc.τ * q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ sc.τ := by
    intro q _ hq P hP
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq0Impl]
    have := hPY P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.existsComputableEffectiveCase P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.hLogLeT
  have hN : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.ω.EvalGtNcardCondition sc.e fun P =>
      ∀ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        ZModCondition_2 (3 * (sc.T ^ 4)⁻¹) E' (lieLeNorm fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α) →
        dist (w.A.reduceFiltration P ((J α).Y fun o => zMod_23 (A o) (polynomialIdentityGt_2 v (lift (X o))) α)) (w.coneImpl P sc.n (g α) E') ≤
          sc.e + 4 * toFunToLex (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T := by
    intro α _
    obtain ⟨J', hJ'⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.negLeNegTransLt w (J α).toNeZeroSubmoduleZModDigitsData (J α).of_applyInProof (J α).le_one hτ' hτ2
      (hq (Q α) (J α).hat) hh
    have h := J'.names _ (zModGt_101 v X A eqvInProof_52 α)
    rw [hJ'] at h
    exact h
  have hallImpl := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ (fun _ => sc.e) _ hN
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hallImpl ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mulLePow_138 hscImpl hnm
  · intro P _ hP α E' hEImpl hpr
    have h := hP α (Finset.mem_univ _) E' ⟨hEImpl, hpr⟩
    have hk := powBoundInProof_674 hT
    have he1 : sc.e ≤ sc.T⁻¹ := by have := sc.addLeLog; rwa [one_div] at this
    rw [div_eq_mul_inv]
    linarith


end ArtinLSeries.Pair
