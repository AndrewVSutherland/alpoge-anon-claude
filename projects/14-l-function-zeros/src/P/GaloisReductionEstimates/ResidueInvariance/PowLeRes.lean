module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.MatrixBound
public import P.GaloisReductionEstimates.FiltrationReduction.SubmonoidEndHaveIPrime
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.ResidueGeometry.UnipotentAveraging.DistBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NeZeroAlgebraicNumbersCurData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

variable {D}

theorem curBound : D.submonoidEndRes.ringHomEqSupport ≤ (D.cur.k * D.divisorsImage.D₁ + D.cur.err) / (D.cur.k * D.divisorsImage.matrixInProof_19) := by
  have hA : 0 ≤ D.divisorsImage.matrixInProof_19 := le_trans g.hValuePos.le D.divisorsImage.hMatrixBound_3
  have h1 := S.res.mulBoundInProof_89 D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.curBound (by positivity))

variable (D) in
theorem powLeRes_3 (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.saturatedFiltration.fiber q).shiftByNegFirstMoment) (D.divisorsImage.matrixInProof_19.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    radius D.submonoidEndRes ^ 2 ≤ radius (S.polynomialIdentity x) ^ 2 + (radius (S.polynomialIdentity x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hξ : radius D.submonoidEndRes = radius (D.cur.D.saturatedFiltration.fiber q) / ((D.cur.k : ℝ) * (D.divisorsImage.matrixInProof_19.toNNReal : ℝ)) := by
    rw [NeZeroAlgebraicNumbersCurData.submonoidEndRes, DepSubalgebraEndDegreeDepData.mulIdentity_134, DepSubalgebraEndDegreeDepData.submonoidEndOnePointEq _ _ hq]
  have hred : radius (S.polynomialIdentity x) = radius x := (S.res.resIdentity_2 x).2
  rw [hξ, hred]
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hβ : 0 < g.β := g.hValuePos
  have isCoprimeAlgebraMap_2 : g.β ≤ D.divisorsImage.matrixInProof_19 := D.divisorsImage.hMatrixBound_3
  have hA0Impl : 0 < D.divisorsImage.matrixInProof_19 := lt_of_lt_of_le hβ isCoprimeAlgebraMap_2
  have hasCompactSupportInProof_5 : ((D.divisorsImage.matrixInProof_19.toNNReal : ℝ)) = D.divisorsImage.matrixInProof_19 := Real.coe_toNNReal _ hA0Impl.le
  have hk : (1 : ℝ) ≤ D.cur.k := by
    rw [D.cur.hk]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hT0Impl : 0 < sc.T := by linarith
  have h1 : radius (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.saturatedFiltration.fiber q).shiftByNegFirstMoment) ≤ radius (D.divisorsImage.matrixInProof_19.toNNReal • x) + g.β / sc.T ^ 9 := by
    unfold radius
    have h2 := dist_triangle (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.saturatedFiltration.fiber q).shiftByNegFirstMoment) (D.divisorsImage.matrixInProof_19.toNNReal • x) 0
    linarith
  rw [RadialMetricAction.valuationIdentity_3, RadialMetricAction.valuationIdentity_3, hasCompactSupportInProof_5] at h1
  push_cast at h1
  have hsq : radius (D.cur.D.saturatedFiltration.fiber q) ≤ radius (D.cur.D.saturatedFiltration.fiber q).shiftByNegFirstMoment + |(D.cur.D.saturatedFiltration.fiber q).firstMoment| := by
    unfold radius
    rw [← ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.distIdentity_7 (W := w.W) (D.cur.D.saturatedFiltration.fiber q)]
    have := dist_triangle (D.cur.D.saturatedFiltration.fiber q) (D.cur.D.saturatedFiltration.fiber q).shiftByNegFirstMoment 0
    rw [dist_comm (D.cur.D.saturatedFiltration.fiber q) (D.cur.D.saturatedFiltration.fiber q).shiftByNegFirstMoment] at this
    linarith
  have hF0 : 0 ≤ radius (D.cur.D.saturatedFiltration.fiber q) := dist_nonneg
  have hm := D.cur.mean q hq
  rw [hasCompactSupportInProof_5]
  have hc0 : 0 ≤ radius (D.cur.D.saturatedFiltration.fiber q).shiftByNegFirstMoment := dist_nonneg
  have hn0Impl : 0 ≤ radius x := dist_nonneg
  generalize radius (D.cur.D.saturatedFiltration.fiber q) = F at hsq hF0 ⊢
  generalize radius (D.cur.D.saturatedFiltration.fiber q).shiftByNegFirstMoment = c at hsq h1 hc0
  generalize (D.cur.D.saturatedFiltration.fiber q).firstMoment = μ at hsq hm
  generalize radius x = n at h1 hn0Impl ⊢
  generalize (D.cur.k : ℝ) = K at hk h1 hm ⊢
  generalize D.divisorsImage.matrixInProof_19 = A at isCoprimeAlgebraMap_2 hA0Impl h1 ⊢
  have hK0 : 0 < K := by linarith
  have he0 : 0 < (sc.T ^ 9)⁻¹ := by positivity
  have hLe_93 : sc.T ^ (-8 : ℤ) = sc.T * (sc.T ^ 9)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  have he1 : (sc.T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hPowEqBy_20 : g.β / sc.T ^ 9 ≤ A * (sc.T ^ 9)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right isCoprimeAlgebraMap_2 he0.le
  have hPowIdentity_205 : g.β / sc.T ^ 100 ≤ A * (sc.T ^ 9)⁻¹ :=
    le_trans (div_le_div_of_nonneg_left hβ.le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) hPowEqBy_20
  generalize (sc.T ^ 9)⁻¹ = e at he0 hLe_93 he1 hPowEqBy_20 hPowIdentity_205
  have hc1 : c ≤ K * A * (n + e) := by
    have h3 : c = K * (K⁻¹ * c) := by field_simp
    rw [h3]
    have h4 : K⁻¹ * c ≤ A * (n + e) := by nlinarith
    calc K * (K⁻¹ * c) ≤ K * (A * (n + e)) := mul_le_mul_of_nonneg_left h4 hK0.le
      _ = K * A * (n + e) := by ring
  have hμ1 : |μ| ≤ K * A * e := by
    calc |μ| ≤ K * g.β / sc.T ^ 100 := hm
      _ = K * (g.β / sc.T ^ 100) := by ring
      _ ≤ K * (A * e) := mul_le_mul_of_nonneg_left hPowIdentity_205 hK0.le
      _ = K * A * e := by ring
  have hS : 0 < K * A := by positivity
  rw [div_pow, div_le_iff₀ (by positivity), hLe_93]
  have hu : F ^ 2 ≤ (K * A) ^ 2 * (n + 2 * e) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hF0 (by nlinarith) 2
  have hkeyImpl : (n + 2 * e) ^ 2 ≤ n ^ 2 + (n + 1) * (sc.T * e) := by
    nlinarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ n * e),
      mul_le_mul_of_nonneg_right hT he0.le]
  nlinarith [mul_le_mul_of_nonneg_left hkeyImpl (by positivity : 0 ≤ (K * A) ^ 2)]

theorem powLeRes (u : 𝓞 L) (hu : ∀ v', D.divisorsImage.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : MixedSampleSpace → 𝓞 L) (locInl : Loc V₀)
    (hpr : eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + u * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x) :
    radius D.submonoidEndRes ^ 2 ≤ radius (S.polynomialIdentity x) ^ 2 + (radius (S.polynomialIdentity x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((((D.divisorsImage.τ • u : 𝓞 L)) : L), (1 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  exact D.powLeRes_3 _ hq x (D.cur.hLogLePow_3 u hu hh V₀ locInl hpr x hx)

theorem powLeRes_2 (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc (D.divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.divisorsImage.τ) (some (.inr ()), D.divisorsImage.τ)) D.divisorsImage.V x) :
    radius D.submonoidEndRes ^ 2 ≤ radius (S.polynomialIdentity x) ^ 2 + (radius (S.polynomialIdentity x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((1 : L), (0 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  exact D.powLeRes_3 _ hq x (D.cur.errInProof x hx)

end NeZeroAlgebraicNumbersCurData

end ArtinLSeries.ResidueInvariance
