module
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroLog3
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.RationalPointApproximation.FamilyOperations.SupportMonomialLeDist2
public import P.RationalPointApproximation.FamilyOperations.OneLeLog
public import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MulInvLeIffSubLeIffLeAddTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem isRatSmul {w : ZeroFreeHalfPlane.PairMemDomUpperData} {x : w.A.M.F} {R D e : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R D e) (c : ℝ≥0) :
    w.IsHomogeneousSubalgebraCondition (c • x) (c * R) (c * D) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, IsRat.smul w.bGt hy c, ?_⟩
  rw [RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left hd c.2

theorem spanGtCard {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] (x : σ → w.A.M.F) (c : σ → ℝ≥0)
    (K : ℝ≥0) (hK : 1 ≤ K) (hc : ∀ i, c i ≤ K) (ω : TotalDegreeRegularCondition) {G e₀ : ℝ} (hG : 1 ≤ G) (he₀ : 0 < e₀)
    (hzeroZMOD : (K : ℝ) * e₀ ≤ 1) (hx0 : ∀ i, (x i).firstMoment = 0) (hx : ∀ i, w.IsHomogeneousSubalgebraCondition (x i) G G e₀)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀))) / 1 ^ 3 ≤ ω.Λ) :
    w.IsHomogeneousSubalgebraCondition (boxSum Finset.univ fun i => c i • x i)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  have hK0 : (0 : ℝ≥0) < K := lt_of_lt_of_le one_pos hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcx : (fun i => c i • x i) = fun i => (c i / K) • (K • x i) := by
    funext i
    rw [smul_smul, div_mul_cancel₀ _ hK0.ne']
  rw [hcx]
  refine (ZeroFreeHalfPlane.PairMemDomUpperData.spanGtDist w Finset.univ (N := Fintype.card σ + 1) (by simp) (by omega)
    (fun i => K • x i) (fun i => c i / K) ω (R₀ := K * G) (B₀ := K * G) (e₀ := K * e₀) (e₁ := 1)
    (fun i _ => by rw [L2Filtration.mulIdentity_2, hx0 i, mul_zero])
    (fun i _ => isRatSmul (hx i) K)
    (fun i _ => by rw [div_le_one hK0]; exact hc i)
    (by nlinarith) (by positivity) (by positivity) hzeroZMOD one_pos rfl hΛ).1

theorem rationalPointGtFam {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) a) (c : σ → ℝ≥0) (K : ℝ≥0) (hK : 1 ≤ K)
    (hc : ∀ i, c i ≤ K) {e₀ : ℝ} (he₀ : 0 < e₀) (hee : sc.e ≤ e₀) (hzeroZMOD : (K : ℝ) * e₀ ≤ 1)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀))) / 1 ^ 3 ≤ sc.ω.Λ) :
    FamilyOperations.RationalPointInProof (FamImpl.productSubmodules fun α => FamImpl.smul (c α) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  intro X hX
  have hOneStrictBound_4 : ∀ α, IsUniformLocal (fun o => X o α) := ZeroFreeHalfPlane.volumeIco (X := fun α o => X o α) hX
  have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  exact spanGtCard (fun α => (J α).Y fun o => X o α) c K hK hc sc.ω hG he₀ hzeroZMOD
    (fun α => (J α).mean _ (hOneStrictBound_4 α)) (fun α => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w ((J α).approx _ (hOneStrictBound_4 α)) le_rfl le_rfl hee) hΛ

open ArithmeticProofFramework.BinaryForms in
theorem oneLeData : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (mvPolynomialInProof_7 : Fin 3 → w.A.M.F) (R₀ : ℕ)
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (mvPolynomialInProof_7 v) R₀), (∀ v, w.A.IsFiniteStepGenerated (mvPolynomialInProof_7 v)) → 1 ≤ R₀ →
    w.d.D ((FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 R₀ hz).saturatedFiltration.fiber ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
      ∑ v, w.d.D (mvPolynomialInProof_7 v) + C * (R₀ : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := ArtinLSeries.NodeInterpolation.TaylorMatrix.oneLeLog_18
  refine ⟨45 * max C 0, by positivity, fun w mvPolynomialInProof_7 R₀ hz hfin hR => ?_⟩
  let E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A 3 := ZeroFreeHalfPlane.castFin (fun v => FamilyOperations.matrixInProof_13 ((![0, 1, 2] : Fin 3 → ℤ) v))
    (fun v => FamilyOperations.onePointNeZero _) (FamilyOperations.pairwiseNeOnePoint injectiveInProof_2) mvPolynomialInProof_7 R₀ hz hfin
    (Finset.univ.sup fun v => maxEntryNatAbs (FamilyOperations.matrixInProof_13 ((![0, 1, 2] : Fin 3 → ℤ) v)))
    (fun v => Finset.le_sup (f := fun v => maxEntryNatAbs (FamilyOperations.matrixInProof_13 ((![0, 1, 2] : Fin 3 → ℤ) v)))
      (Finset.mem_univ v))
  have hoff : E.subalgebraMvPolynomial ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [mvPolynomialIdentity_46 E.toData (fun v => E.cast v)]
    simp [mvPolynomialInProof_32, E, ZeroFreeHalfPlane.castFin, FamilyOperations.matrixInProof_13]
  have key := hC w.A w.d 3 E ![0, 1, 2] 2 R₀ (by norm_num) injectiveInProof_2 (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) hR
  have hE : FamilyOperations.dataInProof injectiveInProof_2 mvPolynomialInProof_7 R₀ hz = E.toData := rfl
  simp only [Int.cast_one, Int.cast_zero]
  rw [hE, BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData hoff]
  have hn : ∀ v, radius (E.z v) ≤ R₀ := fun v =>
    ExpectSumCommExpectConstTheory.rBound_6 w.A.mass (by positivity) (ZeroFreeHalfPlane.leBotIffLtCeil (hz v))
  have hS2 : ∑ v, radius (E.z v) ^ 2 ≤ 3 * (R₀ : ℝ) ^ 2 := by
    calc ∑ v, radius (E.z v) ^ 2 ≤ ∑ _v : Fin 3, (R₀ : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (RadialMetricAction.valueNonneg _) (hn v) 2
      _ = 3 * (R₀ : ℝ) ^ 2 := by simp
  have hS0 : 0 ≤ ∑ v, radius (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => by positivity
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR
  have hltInProof : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((2 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢
    linarith
  have hLogEqLogNonneg_38 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have hOneBound_36 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 6 * R₀ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((3 : ℕ) : ℝ) * R₀ by positivity)
    norm_num at this ⊢
    linarith
  have hLogEqLogNonneg_11 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; nlinarith)
  have hC0Impl : 0 ≤ max C 0 := le_max_right _ _
  have t1 : C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, radius (E.z v) ^ 2 ≤
      max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
    calc C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, radius (E.z v) ^ 2
        ≤ max C 0 * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, radius (E.z v) ^ 2 := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
          push_cast
          gcongr
          have := hltInProof
          norm_num at this ⊢
          linarith
  have t2 : C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤
      max C 0 * 3 * R₀ * (6 * R₀) := by
    calc C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀)
        ≤ max C 0 * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * R₀ * (6 * R₀) := by
          push_cast
          gcongr
          simpa using hOneBound_36
  have hsum : ∑ v, w.d.D (E.z v) = ∑ v, w.d.D (mvPolynomialInProof_7 v) := rfl
  have keyImpl := key
  rw [hsum] at keyImpl
  change w.d.D (E.ringHomBound (1, 0)) ≤ _
  nlinarith [keyImpl, t1, t2]

theorem powLeLog {A T G N K : ℝ} (hA : 100 ≤ A) (hMulNonneg_2 : A ^ 40 ≤ T) (hIndepGt : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * A ^ 2) (hK1 : 1 ≤ K) (hK : K ≤ A) :
    K * (T ^ 2)⁻¹ ≤ 1 ∧ N * (K * G + 2) ≤ G ^ 2 / 100 ∧
      N * (K * G) + 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        G ^ 8 ∧
      8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹))) / 1 ^ 3 ≤ G ^ 14 ∧
      100 * A * N * (K * (T ^ 2)⁻¹) ≤ 1 / T ∧
      0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hCoefEqSumNonneg : ∀ k : ℕ, k ≤ 40 → A ^ k ≤ T := fun k hk => (pow_le_pow_right₀ hA1 hk).trans hMulNonneg_2
  have hPowLeA_2 := hCoefEqSumNonneg 6 (by norm_num)
  have hMap_10 := hCoefEqSumNonneg 5 (by norm_num)
  have hA3 := hCoefEqSumNonneg 3 (by norm_num)
  have hA2 : A ^ 2 ≥ 10000 := by nlinarith
  have hTBound_2 : 100 ≤ T := le_trans (by nlinarith [hCoefEqSumNonneg 1 (by norm_num)]) (hCoefEqSumNonneg 1 (by norm_num))
  have hT0Impl : 0 < T := by linarith
  have hScEqLeTrans : 100 ≤ G := by linarith
  have hG0Impl : 0 < G := by linarith
  have hKG : K ≤ G := by nlinarith [hCoefEqSumNonneg 1 (by norm_num)]
  have hPowIdentity_858 : N ≤ A ^ 3 := by nlinarith
  have hMulBound_25 : N ≤ G := by linarith
  have inlInr : 0 < N := by linarith
  have hK0 : 0 < K := by linarith
  have hS : N * (K * G + 2) ≤ G ^ 2 / 100 := by
    have h1 : K * G + 2 ≤ 2 * A * G := by nlinarith
    have h2 : N * (K * G + 2) ≤ 3 * A ^ 2 * (2 * A * G) :=
      mul_le_mul hN h1 (by positivity) (by positivity)
    have hPowEqLeTrans_50 : 0 < A ^ 3 := pow_pos (by linarith) 3
    have h3 : 600 * A ^ 3 ≤ A ^ 5 := by
      have : A ^ 5 = A ^ 2 * A ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) hPowEqLeTrans_50.le
    have h4 : A ^ 5 ≤ G := hMap_10.trans hIndepGt
    have h5 : 600 * A ^ 3 * G ≤ G * G := mul_le_mul_of_nonneg_right (h3.trans h4) hG0Impl.le
    have h6Impl : 3 * A ^ 2 * (2 * A * G) = 6 * A ^ 3 * G := by ring
    rw [h6Impl] at h2
    have h7 : G ^ 2 / 100 = G * G / 100 := by ring
    rw [h7, le_div_iff₀ (by norm_num)]
    nlinarith
  have hS0 : 0 < N * (K * G + 2) := by positivity
  have differentiableOnEqExp : Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 4 := by
    have hx : 0 < 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) := by positivity
    refine (Real.log_le_sub_one_of_pos hx).trans ?_
    have he : 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) = 2 * (N * (K * G + 2)) * T ^ 2 / K := by
      field_simp
    rw [he, sub_le_iff_le_add, div_le_iff₀ hK0]
    have hT2Impl : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hT0Impl.le hIndepGt 2
    have : 2 * (N * (K * G + 2)) * T ^ 2 ≤ 2 * (G ^ 2 / 100) * G ^ 2 := by gcongr
    nlinarith [pow_pos hG0Impl 4]
  have hLogNonneg : 0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : K * (T ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    have hMulEqMulNonneg_23 : 0 ≤ K * G := by positivity
    have h2 : 1 * (K * G + 2) ≤ N * (K * G + 2) := mul_le_mul_of_nonneg_right hN1 (by linarith)
    linarith
  have hH : N * (K * G) + 2000 * N * (N * (K * G + 2)) *
      Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 8 := by
    have h1 : N * (K * G) ≤ G ^ 3 := by
      calc N * (K * G) ≤ G * (G * G) := by gcongr
        _ = G ^ 3 := by ring
    have h2 : 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        2000 * G * (G ^ 2 / 100) * G ^ 4 := by gcongr
    have h3 : G ^ 3 + 2000 * G * (G ^ 2 / 100) * G ^ 4 ≤ G ^ 8 := by
      have e1 : 2000 * G * (G ^ 2 / 100) * G ^ 4 = 20 * G ^ 7 := by ring
      have e2 : G ^ 8 = G * G ^ 7 := by ring
      have pointsInProof_16 : G ^ 3 ≤ G ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h8Impl : 100 * G ^ 7 ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right hScEqLeTrans (by positivity)
      have h9Impl : 0 ≤ G ^ 7 := by positivity
      rw [e1, e2]
      linarith
    linarith
  refine ⟨?_, hS, hH, ?_, ?_, hLogNonneg⟩
  · rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  · have hPowBound_4 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ inlInr.le hMulBound_25 3
    have hH0 : 0 ≤ N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by positivity
    rw [one_pow, div_one]
    calc 8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
          Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)))
        ≤ 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 := by gcongr
      _ ≤ G ^ 14 := by
          have e1 : 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 = 8 / 100 * G ^ 13 := by ring
          have e2 : G ^ 14 = G * G ^ 13 := by ring
          have h8Impl : 100 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right hScEqLeTrans (by positivity)
          have : 0 ≤ G ^ 13 := by positivity
          rw [e1, e2]
          linarith
  · have h1 : 100 * A * N * K ≤ 300 * A ^ 4 := by
      have : 100 * A * N * K ≤ 100 * A * (3 * A ^ 2) * A := by gcongr
      have e : 100 * A * (3 * A ^ 2) * A = 300 * A ^ 4 := by ring
      linarith
    have h2 : 300 * A ^ 4 ≤ T := by
      have e : A ^ 6 = A ^ 2 * A ^ 4 := by ring
      have h : 300 * A ^ 4 ≤ A ^ 2 * A ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 100 * A * N * (K * (T ^ 2)⁻¹) = (100 * A * N * K) * (T ^ 2)⁻¹ := by ring
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 / T := by
          rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hT0Impl.ne', one_mul, one_div]

end ArtinLSeries.MulInvLeIffSubLeIffLeAddTheory
