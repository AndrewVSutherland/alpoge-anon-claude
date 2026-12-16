module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.SpanLePow
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.BoxTileEstimates.RationalApproximation.LogBound
public import P.BoxTileEstimates.RationalApproximation.DistLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem zModLeCard_4 {sc : UltrafilterTendstoAtTopRepData} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) {X : ∀ α, MixedSampleSpace → ZMod (q α)} (hX : IsUniformLocal fun ω α => X α ω)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) :
    sc.ω.EvalGtNcardCondition (1 / 8) fun P =>
      ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω α => E α ω) →
        (∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (lieLeNorm (X α)) ω) ≤ sc.τ) →
        dist (w.A.reduceFiltration P (w.spanUniv_2 J X)) (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E α)) ≤
          22 * Fintype.card σ * sc.e := by
  classical
  set N := Fintype.card σ with denInProof_14
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have hEBound : sc.e ≤ 1 / sc.T := sc.addLeLog
  have he1 : sc.e ≤ 1 / 100 := hEBound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans hIndepGt
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.arithmeticInProof_4 sc.ω (Q := fun _ => True)
      fun _ _ => trivial) (by norm_num) ?_
    intro P _ _ E _ _
    have hSpanUnivIdentity_2 : w.spanUniv_2 J X = 0 := by
      unfold PairMemDomUpperData.spanUniv_2 boxSum
      simp [Finset.univ_eq_empty]
    have hC0Impl : (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E α)) = 0 := by
      unfold boxSum
      simp [Finset.univ_eq_empty]
    have inlInr : (N : ℝ) = 0 := by simp [denInProof_14, Fintype.card_eq_zero]
    rw [hSpanUnivIdentity_2, hC0Impl, inlInr]
    have h1 : dist (w.A.reduceFiltration P 0) 0 = radius (w.A.reduceFiltration P 0) := rfl
    have h2 : radius (0 : w.A.M.F) = dist (0 : w.A.M.F) 0 := rfl
    rw [h1, ArithmeticGaussianGeometry.resIdentity_3, h2, dist_self]
    norm_num
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have hMulEqLeMulOfOneLeLeft_5 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left hEBound (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hMulBound_25 : 10 * (N : ℝ) ≤ sc.G := hN.trans hIndepGt
  have hHyx_2 : ∀ α, IsUniformLocal (X α) := volumeIco hX
  obtain ⟨-, hcomm⟩ := w.spanGtDist Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hHyx_2 α)) (fun α _ => (J α).approx _ (hHyx_2 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (logBound_53 hG he he1 hN1 hMulBound_25 sc.hPowBound)
  simp only [one_smul] at hcomm
  have hCardEqStep : sc.ω.EvalGtNcardCondition (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm (X α)) →
        dist (w.A.reduceFiltration P ((J α).Y (X α))) (w.coneImpl P sc.n (a α) E) ≤ sc.e :=
    TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm (X α)) →
        dist (w.A.reduceFiltration P ((J α).Y (X α))) (w.coneImpl P sc.n (a α) E) ≤ sc.e)
      fun α _ => (J α).names (X α) (hHyx_2 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← denInProof_14] at hCardEqStep
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hCardEqStep hcomm) (by linarith) ?_
  rintro P - ⟨hSumMemRange, hPc⟩ E squarefreeInProof_10 hOneLeMul_5
  set C := boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E α) with hvalidInProof
  set subringInProof_71 := boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α)) with subringCard_8
  have subfieldInvFun : dist C subringInProof_71 ≤ N * sc.e := by
    have h1 := ArtinLSeries.LeDivSelfDistTriangleRightTheory.distBound_60 Finset.univ
      (fun α => w.coneImpl P sc.n (a α) (E α)) (fun α => w.A.reduceFiltration P ((J α).Y (X α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.coneImpl P sc.n (a α) (E α)) (w.A.reduceFiltration P ((J α).Y (X α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact hSumMemRange α hα (E α) ⟨volumeIco squarefreeInProof_10 α, hOneLeMul_5 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← denInProof_14] at h2
    linarith only [h1, h2]
  have arithmeticCondition_166 : dist subringInProof_71 (w.A.reduceFiltration P (w.spanUniv_2 J X)) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have t := dist_triangle (w.A.reduceFiltration P (w.spanUniv_2 J X)) subringInProof_71 C
  rw [dist_comm (w.A.reduceFiltration P (w.spanUniv_2 J X)) subringInProof_71, dist_comm subringInProof_71 C] at t
  linarith only [t, subfieldInvFun, arithmeticCondition_166, hMulEqLeMulOfOneLeLeft_5, he]

end ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory
