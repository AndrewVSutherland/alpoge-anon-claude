module
public import P.BoxTileEstimates.RationalApproximation.MatrixBound
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.MatrixSpanUniv
public import P.ResidueBoxProfiles.SqrtDistanceBounds.DistLeSqrt
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.MulNegOfNegOfPosSubLeIffLeAddTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

def valuePosDivPos (sc : UltrafilterTendstoAtTopRepData) : UltrafilterTendstoAtTopRepData :=
  { sc with
    τ := sc.τ / sc.T
    valuePos_2 := div_pos sc.valuePos_2 (by linarith [sc.tEqLeSelfPowLe])
    hPowBound_2 := (div_le_self sc.valuePos_2.le (by linarith [sc.tEqLeSelfPowLe])).trans sc.hPowBound_2 }

theorem matrixLeSqrt_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q elimInProof_9 : ℕ} [NeZero Q] [NeZero elimInProof_9]
    {s : ℕ → ℝ → ℝ≥0} (J : σ → w.AtTopMeasureCondition sc Q s) (ζ : NeZeroFamZModCellData w sc elimInProof_9 s)
    (hQMembership_3 : (elimInProof_9 : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_12 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q) {ξ : FamImpl w (∀ _ : σ, ZMod Q)}
    {yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {ε : ℝ}
    (hsh : FullImpl.ArithmeticSearchHeightsCondition sc (sc.τ / sc.T) ξ yp ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {A δ : ℝ} (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) {B : MixedSampleSpace → σ → ZMod Q} {Z : MixedSampleSpace → σ → ZMod elimInProof_9} (hBZ : IsUniformLocal fun o => (B o, Z o))
    (hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      conePairing (yp P E) (entropyFiltration (w.core P).W' B) ≤
        A * conePairing (Cone.lNeCard (w.sys P h7) sc.n (fun _ => s) E) (entropyFiltration (w.core P).W' B) +
          δ * radius (entropyFiltration (w.core P).W' B)) :
    conePairing (ξ.Y fun o => zMod_2 (B o) (Z o)) (entropyFiltration w.A.toGaussianGeometry B) ≤
      (ε + δ + A * Real.sqrt (Fintype.card σ) / sc.T) * Real.sqrt (Fintype.card σ * Real.log Q) +
        1000 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have hLogNonneg : 0 ≤ Real.log Q := Real.log_nonneg hQ1Impl
  have inlInr : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hSqrtEqMulSelfSqrt : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hT0Impl.le
  have hValueNeZero_23 : (10 : ℝ) ≤ Real.sqrt sc.T := by
    have h := Real.sqrt_le_sqrt hT
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsTImpl : Real.sqrt sc.T ≤ sc.T / 10 := by nlinarith
  have hN : (Fintype.card σ : ℝ) ≤ Real.sqrt sc.T := hσ.trans hrp
  have hL : Real.log Q ≤ Real.sqrt sc.T := hLogLePow_12.trans hrp
  have hBuImpl : IsUniformLocal B := ((indepIff (E := B) (E' := Z)).1 hBZ).1
  have hbasisInl : Loc B := hBuImpl.1
  have hH : H B = Fintype.card σ * Real.log Q := by
    rw [logIdentity_4 hBuImpl, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  have hHT : H B ≤ sc.T := by
    rw [hH, ← hSqrtEqMulSelfSqrt]
    exact mul_le_mul hN hL hLogNonneg (Real.sqrt_nonneg _)
  have hn0Impl : 0 ≤ radius (entropyFiltration w.A.toGaussianGeometry B) := valueNonneg _
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry B) = Real.sqrt (Fintype.card σ * Real.log Q) := by
    have h2 : radius (entropyFiltration w.A.toGaussianGeometry B) ^ 2 = H B := radius_sq_entropyFiltration_eq_entropy hbasisInl
    rw [← hH, ← h2, Real.sqrt_sq hn0Impl]
  have prodMulDistribHprod : 10 * (valuePosDivPos sc).Y ^ (valuePosDivPos sc).n ≤ (valuePosDivPos sc).τ * Q := by
    show 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0Impl]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY hT0Impl, mul_pos sc.valuePos_2 hQPos]
  have hres : ∀ α, ∃ J' : w.AtTopMeasureCondition (valuePosDivPos sc) Q s, J'.Y = (J α).Y := fun α =>
    PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (J α) rfl rfl rfl rfl le_rfl le_rfl le_rfl
      (div_le_self sc.valuePos_2.le (by linarith)) prodMulDistribHprod
  choose J' hJ' using hres
  obtain ⟨X, hX⟩ : ∃ X : σ → MixedSampleSpace → ZMod Q, X = fun α o => zMod_2 (B o) (Z o) α := ⟨_, rfl⟩
  have hXLeExp : IsUniformLocal fun o α => X α o := by
    have h := EnvBoxTheory.EnvBoxTheory_2.addGt_25 hBZ (fun z α => ((z α).val : ZMod Q))
    rw [hX]
    exact h
  have hq' : ∀ _α : σ, (Fintype.card σ : ℝ) * (10 * (valuePosDivPos sc).Y ^ (valuePosDivPos sc).n / Q) ≤ (valuePosDivPos sc).τ / 4 := by
    intro _
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q) ≤ sc.τ / sc.T / 4
    have h1 : 10 * sc.Y ^ sc.n / Q ≤ sc.τ / sc.T ^ 2 := by
      rw [div_le_div_iff₀ hQPos (by positivity)]
      linarith
    have h2 : (Fintype.card σ : ℝ) * (sc.τ / sc.T ^ 2) ≤ sc.τ / sc.T / 4 := by
      rw [show sc.τ / sc.T / 4 = (sc.T / 4) * (sc.τ / sc.T ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) (by have := sc.valuePos_2; positivity)
    exact (mul_le_mul_of_nonneg_left h1 inlInr).trans h2
  have hN' : 10 * (Fintype.card σ : ℝ) ≤ (valuePosDivPos sc).T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have hLe_2 : 0 ≤ (ε + δ) * radius (entropyFiltration w.A.toGaussianGeometry B) := by positivity
  have key := ArtinLSeries.MatrixDimDimData.matrixBound_107 w (sc := valuePosDivPos sc) (q := fun _ => Q) (s := fun _ => s) J' (B := X) hXLeExp hq'
    hN' hbasisInl hHT (ξ.Y fun o => zMod_2 (B o) (Z o)) hA hLe_2 ?_
  swap
  · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (hsh _ (by rw [hX] at hXLeExp; exact hXLeExp)) hε ?_
    intro P errInProof_14 coreInProof_110 E squarefreeInProof_10 hOneLeMul_5
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P errInProof_14
    have hd : dist (w.A.reduceFiltration P (ξ.Y fun o => zMod_2 (B o) (Z o))) ((w.core P).evalEqZero_2 (yp P fun o α => E α o)) ≤ ε :=
      coreInProof_110 (fun o α => E α o) squarefreeInProof_10 fun α => by rw [hX] at hOneLeMul_5; exact hOneLeMul_5 α
    have hyp := hP P errInProof_14 h7 (fun o α => E α o) squarefreeInProof_10
    have hrf : w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry B) = entropyFiltration (w.A.res P) B := resIdentity_4 P hbasisInl
    have hnPImpl : radius (entropyFiltration (w.A.res P) B) = radius (entropyFiltration w.A.toGaussianGeometry B) := by
      rw [← hrf, ArithmeticGaussianGeometry.resIdentity_3]
    have hnW : radius (entropyFiltration (w.core P).W' B) = radius (entropyFiltration w.A.toGaussianGeometry B) := by
      have h1 : radius (entropyFiltration (w.core P).W' B) ^ 2 = H B := radius_sq_entropyFiltration_eq_entropy hbasisInl
      have h2 : radius (entropyFiltration w.A.toGaussianGeometry B) ^ 2 = H B := radius_sq_entropyFiltration_eq_entropy hbasisInl
      rw [← Real.sqrt_sq (valueNonneg (entropyFiltration (w.core P).W' B)), ← Real.sqrt_sq hn0Impl, h1, h2]
    have hcSImpl : (boxSum Finset.univ fun α => w.coneImpl P sc.n s (E α)) =
        (w.core P).evalEqZero_2 (lNeCard (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7, lNeCard, ZeroFreeHalfPlane.spanIdentity_10]
    have hi1 : conePairing ((w.core P).evalEqZero_2 (yp P fun o α => E α o)) (entropyFiltration (w.A.res P) B) =
        conePairing (yp P fun o α => E α o) (entropyFiltration (w.core P).W' B) := by
      rw [← (w.core P).rangeStepEq hbasisInl, ((w.core P).isometryDistEqEq_2 _ _).1]
    have hi2Impl : conePairing (boxSum Finset.univ fun α => w.coneImpl P sc.n s (E α)) (entropyFiltration (w.A.res P) B) =
        conePairing (lNeCard (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) (entropyFiltration (w.core P).W' B) := by
      rw [hcSImpl, ← (w.core P).rangeStepEq hbasisInl, ((w.core P).isometryDistEqEq_2 _ _).1]
    have L := RadialMetricAction.matrixLeDist (entropyFiltration (w.A.res P) B) (w.A.reduceFiltration P (ξ.Y fun o => zMod_2 (B o) (Z o)))
      ((w.core P).evalEqZero_2 (yp P fun o α => E α o))
    rw [RadialMetricAction.matrixIdentity (entropyFiltration (w.A.res P) B), RadialMetricAction.matrixIdentity (entropyFiltration (w.A.res P) B)] at L
    have L' := sub_le_iff_le_add'.mp L
    rw [hnPImpl] at L'
    have m := mul_le_mul_of_nonneg_left hd hn0Impl
    show conePairing (w.A.reduceFiltration P (ξ.Y fun o => zMod_2 (B o) (Z o))) (entropyFiltration (w.A.res P) B) ≤
      A * conePairing (boxSum Finset.univ fun α => w.coneImpl P sc.n s (E α)) (entropyFiltration (w.A.res P) B) +
        (ε + δ) * radius (entropyFiltration w.A.toGaussianGeometry B)
    rw [hi2Impl]
    rw [hi1] at L'
    rw [hnW] at hyp
    nlinarith [L', hyp, m]
  have hArtinLSeriesIdentity_3 : w.spanUniv_2 J' X = w.spanUniv_2 (q := fun _ => Q) (a := fun _ => s) J
      (fun α o => B o α + ((Z o α).val : ZMod Q)) := by
    simp only [PairMemDomUpperData.spanUniv_2, hJ', hX]
    rfl
  have multinomialInProof_2 : Real.log Q ≤ sc.T / 2 := by linarith
  have hpp := EnvBoxTheory.matrixSpanUniv hQMembership_3 multinomialInProof_2 J ζ hBZ
  rw [hArtinLSeriesIdentity_3] at key
  have hm := mul_le_mul_of_nonneg_left hpp hA
  have he : (valuePosDivPos sc).e = sc.e := rfl
  have hTT : (valuePosDivPos sc).T = sc.T := rfl
  rw [he, hTT] at key
  rw [hAddBound_16] at key hm
  have hdivImpl : A * (Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q)) =
      A * Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q) := by ring
  nlinarith [key, hm, hdivImpl]

end ArtinLSeries.CutOutInWeightImpl.MulNegOfNegOfPosSubLeIffLeAddTheory
