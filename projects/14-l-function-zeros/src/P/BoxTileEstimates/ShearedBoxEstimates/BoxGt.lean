module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxGtPow
public import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DivMulCancelLeftLeInvCommTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

private theorem expLePow {G T a S Λ : ℝ} (hG : 100 ≤ G) (hT0Impl : 0 ≤ T) (hIndepGt : T ≤ G) (ha : 1 ≤ a)
    (hS0 : 0 < S) (hS : S ≤ 13 * G ^ 2 * a) (hΛ : (G * a) ^ 20 ≤ Λ) :
    (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S / a⁻¹)) / (1 / (8 * S * a ^ 2) * Λ) ≤ a⁻¹ := by
  have ha0 : 0 < a := by linarith
  have hG0Impl : 0 < G := by linarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2 * S / a⁻¹ = 2 * S * a := by rw [div_inv_eq_mul]
  rw [e1, div_le_iff₀ (by positivity)]
  have e2 : a⁻¹ * (1 / (8 * S * a ^ 2) * Λ) = Λ / (8 * S * a ^ 3) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e2, le_div_iff₀ (by positivity)]
  have hG2Impl : (10 : ℝ) ^ 4 ≤ G ^ 2 := by nlinarith
  have hPowIdentity_540 : (10 : ℝ) ^ 6 * G ≤ G ^ 4 := by nlinarith
  have subgroupInProof_13 : 2000 * (T + 1) ≤ G ^ 4 := by nlinarith
  have hS2 : S * S ≤ (13 * G ^ 2 * a) * (13 * G ^ 2 * a) := mul_le_mul hS hS hS0.le (by positivity)
  have ha3Impl : 1 ≤ a ^ 3 := one_le_pow₀ ha
  have hX : G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a) ≤ 10 ^ 6 * G ^ 4 * a ^ 3 := by
    have r1 : 2000 * S * (2 * S * a) = 4000 * a * (S * S) := by ring
    rw [r1]
    have h3 : 4000 * a * (S * S) ≤ 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have r2 : 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) = 676000 * (G ^ 4 * a ^ 3) := by ring
    have h4 : G ^ 4 ≤ G ^ 4 * a ^ 3 := le_mul_of_one_le_right (by positivity) ha3Impl
    have addBound : 10 ^ 6 * G ^ 4 * a ^ 3 = 10 ^ 6 * (G ^ 4 * a ^ 3) := by ring
    rw [addBound]
    linarith
  have hIsRatBound : 8 * S * a ^ 3 ≤ 8 * (13 * G ^ 2 * a) * a ^ 3 := by
    have := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ a ^ 3)
    linarith
  calc (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a)) * (8 * S * a ^ 3)
      ≤ (10 ^ 6 * G ^ 4 * a ^ 3) * (8 * (13 * G ^ 2 * a) * a ^ 3) :=
        mul_le_mul hX hIsRatBound (by positivity) (by positivity)
    _ = 104 * 10 ^ 6 * (G ^ 6 * a ^ 7) := by ring
    _ ≤ (G ^ 14 * a ^ 13) * (G ^ 6 * a ^ 7) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have depCondition_6 : (104 * 10 ^ 6 : ℝ) ≤ G ^ 14 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 14)
        have h13 : G ^ 14 ≤ G ^ 14 * a ^ 13 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
        linarith
    _ = (G * a) ^ 20 := by ring
    _ ≤ Λ := hΛ

open Classical in
theorem boxGt_7 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      sc.ω.EvalGtNcardCondition (sc.T ^ c₁)⁻¹ fun P => ∀ (naturalInProof_35 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => zMod_2 (B' o) (Z o) α) →
          dist (w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y (pairVariables B' Z)))
            ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
              (fun π => spanRange (w.sys P naturalInProof_35) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                spanRange (w.sys P naturalInProof_35) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ entropyFiltration (w.core P).W' B')) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₀, hc₀⟩ := LeDivSelfInvLeCommTheory.boxGtPow (c₁ + 2)
  refine ⟨max c₀ (c₁ + 2), ?_⟩
  intro c hc w sc g hR hExpLeMul_5 Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ ValuationMatrixCondition hCS J u hu B' Z hU
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have hTotalDegreeLePow : c₁ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hX : IsUniformLocal (fun o => zMod_2 (B' o) (Z o)) :=
    FamilyOperations.comapGt (boxGtZMod (Q := Q) (N := N)) _ hU
  obtain ⟨hA, hM⟩ := hc₀ c hc0 w sc g hR hExpLeMul_5 e st m l L q₀ N Q ValuationMatrixCondition hCS J u hu _ hX
  have coefficientNormInProof : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hT0Impl : 0 < sc.T := by linarith
  set a : ℝ := sc.T ^ (c₁ + 2) with mvPowerSeriesSlice
  have ha1Impl : 1 ≤ a := one_le_pow₀ (by linarith)
  have ha0 : 0 < a := by linarith
  have hPadicNormEqPowPos : 0 < a⁻¹ := inv_pos.mpr ha0
  have hInvLeOneOfOneLeIdentity_5 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1Impl
  have hPolynomialIdentity_2 : IsUniformLocal B' := hU.computableGt
  have hLoc : Loc B' := hPolynomialIdentity_2.1
  have independentInProof_2 : H B' ≤ sc.T ^ 2 := by
    rw [IsUniformLocal.H hPolynomialIdentity_2]
    have hcard : (Fintype.card (ArtinLSeries.BoxShearEstimates.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp only [ArtinLSeries.BoxShearEstimates.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
    rw [hcard, Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α)))]
    have h1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.hLogBound_3 α
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T := hCS.card_le.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  have hF := algebraMapInProof_9 w hLoc (N := sc.T) (e := a⁻¹) (by linarith) hPadicNormEqPowPos hInvLeOneOfOneLeIdentity_5 independentInProof_2
  set S : ℝ := sc.G ^ 2 + 10 * sc.T ^ 2 / a⁻¹ + 2 with hS
  have hq0Impl : 0 ≤ 10 * sc.T ^ 2 / a⁻¹ := by positivity
  have hS0 : 0 < S := by rw [hS]; positivity
  have hIsRatBound : sc.G ^ 2 + 2 * a⁻¹ ≤ S := by rw [hS]; linarith
  have hSb : 10 * sc.T ^ 2 / a⁻¹ + 2 * a⁻¹ ≤ S := by rw [hS]; nlinarith [sq_nonneg sc.G]
  have hPowEqLeSelfPow_10 : S ≤ 13 * sc.G ^ 2 * a := by
    rw [hS, div_inv_eq_mul]
    have hT2Impl : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ hT0Impl.le hIndepGt 2
    have hG2Impl : 1 ≤ sc.G ^ 2 := by nlinarith
    have k1Impl : sc.T ^ 2 * a ≤ sc.G ^ 2 * a := mul_le_mul_of_nonneg_right hT2Impl ha0.le
    have k2Impl : sc.G ^ 2 ≤ sc.G ^ 2 * a := le_mul_of_one_le_right (by positivity) ha1Impl
    have k3 : 1 ≤ sc.G ^ 2 * a := le_trans hG2Impl k2Impl
    nlinarith
  have M := w.addGtDist hA hF (δ := a⁻¹) (S := S) (K := 1 / (8 * S * a ^ 2)) hPadicNormEqPowPos hIsRatBound hSb
    (by positivity) sc.ω
  have hsq : √(8 * S * (1 / (8 * S * a ^ 2))) = a⁻¹ := by
    have r : 8 * S * (1 / (8 * S * a ^ 2)) = a⁻¹ ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [r, Real.sqrt_sq hPadicNormEqPowPos.le]
  have hΛ : (sc.G * a) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ (mul_pos (by linarith) ha0).le ?_ 20) sc.hPowBound
    have he0 := sc.valuePos
    have qIdentity : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h1 : sc.T ^ c ≤ sc.e⁻¹ := (le_inv_comm₀ he0 (by positivity)).1 qIdentity
    have h2 : a ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hTotalDegreeLePow
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
  have hSmoothHypersurfacesEqIdx := expLePow (G := sc.G) (T := sc.T) (S := S) (Λ := sc.ω.Λ) (a := a) (by linarith) hT0Impl.le hIndepGt
    ha1Impl hS0 hPowEqLeSelfPow_10 hΛ
  have depCondition_6 : 14 * a⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    have isPreconnectedInProof_12 : 0 < sc.T ^ c₁ := by positivity
    have haTImpl : a = sc.T ^ c₁ * sc.T ^ 2 := by rw [mvPowerSeriesSlice, pow_add]
    have hScEqLeTrans_3 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have k : 14 * sc.T ^ c₁ ≤ a := by rw [haTImpl]; nlinarith
    calc 14 * a⁻¹ = 14 / a := by ring
      _ ≤ 14 / (14 * sc.T ^ c₁) := div_le_div_of_nonneg_left (by norm_num) (by positivity) k
      _ = (sc.T ^ c₁)⁻¹ := div_mul_cancel_left₀ (by norm_num) _
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hM M) (by linarith) ?_
  rintro P - ⟨h1, h2⟩ naturalInProof_35 hfactImpl E hE
  rw [resIdentity_4 P hLoc, hsq] at h2
  have hY : (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y (pairVariables B' Z) =
      (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
        entropyFiltration w.A.toGaussianGeometry B' := by
    show (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B' = _
    rw [one_smul]
  rw [hY, (w.core P).coneIdentityMatrixEq, (w.core P).rangeStepEq hLoc]
  refine (dist_triangle _ _ _).trans (le_trans (add_le_add h2 ((distBound _ _ _ _).trans
    (add_le_add (h1 naturalInProof_35 E hE) (dist_self _).le))) ?_)
  linarith

end ArtinLSeries.BoxTileEstimates.DivMulCancelLeftLeInvCommTheory
