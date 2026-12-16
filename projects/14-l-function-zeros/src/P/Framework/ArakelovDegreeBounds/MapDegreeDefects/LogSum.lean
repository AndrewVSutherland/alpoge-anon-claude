module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.KerCongr
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticProofFramework
namespace MatrixDegreeCalculus
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : ArithmeticGaussianGeometry} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem grpOverComapSubmoduleEq (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ comap (intMatrixCast ℚ t - intMatrixCast ℚ t') ⊥) :
    A.localImageDefectENNReal ℓ t S = A.localImageDefectENNReal ℓ t' S := by
  have e := A.submoduleSystemIdentity_4 ℓ (t - t') S
  rw [show restrictedKernel (t - t') S = S from inf_eq_left.2 (by rwa [castIdentity_4])] at e
  simp only [ArithmeticGaussianGeometry.localImageDefectENNReal]
  rw [coeInjectiveImageCongrEq h, coeInjectiveImageCongrEq (inf_eq_left.1 e.symm)]

private theorem evalDistinctIdentity_22 {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : rationalImage t' S' ≤ rationalImage t S) :
    rationalImage (fromCols t t') (directSumSubspace S S') = rationalImage t S := by
  simp only [ArithmeticGaussianGeometry.rationalImage, matrixIdentity_118, SubmoduleSystem.Sub.directSumSubmodulesIdentity]
  exact sup_eq_left.2 h

private theorem evalDistinctIdentity_21 [DecidableEq ι'] {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : rationalImage t' S' ≤ rationalImage t S) :
    rationalImage (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (restrictedKernel (fromCols t t') (directSumSubspace S S')) = S' := by
  simp only [ArithmeticGaussianGeometry.rationalImage, ArithmeticGaussianGeometry.restrictedKernel, matrixIdentity_118, matrixEqZero_27, oneIdentity_8, directSumSubmodulesEqComap_4]
  exact inf_eq_left.2 (SubmoduleSystem.Sub.comapSubmoduleIff_3.1 h)

theorem fromColsIdentity_2 [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : rationalImage t' S' ≤ rationalImage t S) :
    A.localImageDefectENNReal ℓ t S = A.localImageDefectENNReal ℓ (fromCols t t') (directSumSubspace S S') +
      A.localImageDefectENNReal ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (restrictedKernel (fromCols t t') (directSumSubspace S S')) := by
  simp only [ArithmeticGaussianGeometry.localImageDefectENNReal, evalDistinctIdentity_22 h, evalDistinctIdentity_21 h]
  rw [A.submoduleSystemIdentity_4, A.realize_directSum, directSumSubmodulesEqComap_4, SubmoduleSystem.Sub.directSumSubmodulesIdentity, (A.pl ℓ).T.rel_inf]
  have hle : SubmoduleSystem.Sub.map t (A.realize ℓ S) ⊔ SubmoduleSystem.Sub.map t' (A.realize ℓ S') ≤ A.realize ℓ (rationalImage t S) :=
    sup_le (A.map_realize_le ℓ t S) ((A.map_realize_le ℓ t' S').trans ((A.realize ℓ).monotone h))
  rw [(A.pl ℓ).T.rel_add le_sup_left hle, sup_comm, (A.pl ℓ).T.rel_map]

theorem summableEq {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.localImageDefectENNReal ℓ t S = A.localImageDefectENNReal ℓ t' S') :
    A.globalImageDefect t S = A.globalImageDefect t' S' := by simp only [ArithmeticGaussianGeometry.globalImageDefect, toRealIdentity, h]

theorem valueEqZero_331 {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.localImageDefectENNReal ℓ t S = 0) : A.globalImageDefect t S = 0 := by
  simp [ArithmeticGaussianGeometry.globalImageDefect, toRealIdentity, h]

theorem globalImageDefect_eq_zero_of_leftInverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.globalImageDefect t S = 0 :=
  valueEqZero_331 fun ℓ => localImageDefectENNReal_eq_zero_of_leftInverse ℓ h S

def logSumImpl (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem logSumIdentity (f g : Nat.Primes → ℝ≥0∞) : logSumImpl (fun ℓ => f ℓ + g ℓ) = logSumImpl f + logSumImpl g := by
  simp only [logSumImpl, mul_add, ENNReal.tsum_add]

theorem primesENNRealEqLogSum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.globalImageDefectENNReal t S = logSumImpl fun ℓ => A.localImageDefectENNReal ℓ t S := rfl

theorem logSumEqENNReal (q : ℤ) : logSumImpl (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hs := hasSum_log_mul_padicValInt q
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    hs.summable]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem logNonneg_39 (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| :=
  Real.log_abs (q : ℝ) ▸ Real.log_intCast_nonneg q

variable (d : ArakelovDegree A)
include d

theorem addEqPrimes (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.globalImageDefect t S + A.globalImageDefect t' S' = (logSumImpl fun ℓ => A.localImageDefectENNReal ℓ t S + A.localImageDefectENNReal ℓ t' S').toReal := by
  have e : (logSumImpl fun ℓ => A.localImageDefectENNReal ℓ t S + A.localImageDefectENNReal ℓ t' S') = A.globalImageDefectENNReal t S + A.globalImageDefectENNReal t' S' :=
    logSumIdentity _ _
  rw [e, ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), primesENNRealIdentity (d.summable t S hS),
    primesENNRealIdentity (d.summable t' S' hS')]

theorem addIdentity_376 {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.IsStepGenerated X) (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.localImageDefectENNReal ℓ u X = A.localImageDefectENNReal ℓ t S + A.localImageDefectENNReal ℓ t' S') : A.globalImageDefect u X = A.globalImageDefect t S + A.globalImageDefect t' S' := by
  rw [addEqPrimes d hS hS', primesENNRealIdentity (d.summable u X hX), primesENNRealEqLogSum]
  simp only [h]

theorem globalImageDefect_zsmul (hS : A.IsStepGenerated S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.globalImageDefect (q • t) S = A.globalImageDefect t S + FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |(q : ℝ)| := by
  have hlg : 0 ≤ FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |(q : ℝ)| := mul_nonneg ENNReal.toReal_nonneg (logNonneg_39 q)
  rw [primesENNRealIdentity (d.summable (q • t) S hS), primesENNRealIdentity_2 hq, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlg, primesENNRealIdentity (d.summable t S hS)]

theorem mulEqLog_3 [DecidableEq κ] (hS : A.IsStepGenerated S) {t : Matrix κ ι ℤ} (ht : rationalImage t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.globalImageDefect (p * t) S = A.globalImageDefect t S + Real.log |(p.det : ℝ)| := by
  have e : (logSumImpl fun ℓ => A.localImageDefectENNReal ℓ (p * t) S) = A.globalImageDefectENNReal t S + ENNReal.ofReal (Real.log |(p.det : ℝ)|) := by
    rw [primesENNRealEqLogSum, ← logSumEqENNReal, ← logSumIdentity]
    exact congrArg logSumImpl (funext fun ℓ => mulEqPadicValInt ℓ hp ht)
  rw [primesENNRealIdentity (d.summable (p * t) S hS), primesENNRealEqLogSum, e, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (logNonneg_39 _), primesENNRealIdentity (d.summable t S hS)]

theorem globalImageDefect_comp_add_restrictedKernel (hS : A.IsStepGenerated S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.globalImageDefect (s * t) S + A.globalImageDefect t (restrictedKernel (s * t) S) = A.globalImageDefect s (rationalImage t S) + A.globalImageDefect t S := by
  have loc : ∀ ℓ, A.localImageDefectENNReal ℓ (s * t) S + A.localImageDefectENNReal ℓ t (restrictedKernel (s * t) S) =
      A.localImageDefectENNReal ℓ s (rationalImage t S) + A.localImageDefectENNReal ℓ t S := fun ℓ => by
    rw [← relEqEvalDistinct ℓ s t S, ← evalDistinctIdentity_4]
    rfl
  rw [addEqPrimes d hS (subSubmoduleSystem _ hS), addEqPrimes d (subInProof_16 _ hS) hS]
  simp only [loc]

theorem integralIdentityIdentity_3 (hS : A.IsStepGenerated S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.integralMapDegreeDefect S (q • t) = d.integralMapDegreeDefect S t + FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [supportMonomialEqStep hq' (matrixIdentity_148 q t) S, idealEqRingHom hq' (matrixIdentity_148 q t) S, globalImageDefect_zsmul d hS hq t]
  ring

theorem integralIdentityIdentity_7 {t t' : Matrix κ ι ℤ} (h : S ≤ comap (intMatrixCast ℚ t - intMatrixCast ℚ t') ⊥) : d.integralMapDegreeDefect S t = d.integralMapDegreeDefect S t' := by
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [show restrictedKernel t S = restrictedKernel t' S from ker_congr h, show rationalImage t S = rationalImage t' S from coeInjectiveImageCongrEq h,
    summableEq fun ℓ => grpOverComapSubmoduleEq ℓ h]

theorem integralIdentityEqZero_3 {t : Matrix κ ι ℤ} (h : rationalImage t S = ⊥) : d.integralMapDegreeDefect S t = 0 := by
  have hk : restrictedKernel t S = S := inf_eq_left.2 (SubmoduleSystem.Sub.comapSubmoduleIff_3.1 h.le)
  have ht : A.globalImageDefect t S = 0 := valueEqZero_331 fun ℓ =>
    (A.pl ℓ).T.rel_eq_zero_of_le (((congrArg (A.realize ℓ) h).trans (subEqBot ℓ)).le.trans bot_le)
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [hk, h, ht, degEqZero d]
  ring

theorem integralIdentityEqDeg [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.integralMapDegreeDefect S t = d.deg S - d.deg (rationalImage t S) := by
  have hk : restrictedKernel t S = ⊥ := by
    simp only [ArithmeticGaussianGeometry.restrictedKernel, SubmoduleSystem.Sub.comapSubmoduleEqBot (s := intMatrixCast ℚ s) (by rw [← castIdentity_3, h, oneIdentity_8]), inf_bot_eq]
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [hk, degEqZero d, globalImageDefect_eq_zero_of_leftInverse h]
  ring

theorem integralIdentityIdentity_14 (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.integralMapDegreeDefect (directSumSubspace S S') (fromBlocks t 0 0 t') = d.integralMapDegreeDefect S t + d.integralMapDegreeDefect S' t' := by
  unfold ArakelovDegree.integralMapDegreeDefect
  simp only [ArithmeticGaussianGeometry.restrictedKernel, ArithmeticGaussianGeometry.rationalImage, matrixIdentity_140, directSumSubmodulesEqComap_2, SubmoduleSystem.Sub.directSumSubmodulesIdentity_6]
  rw [d.directSum _ _ hS hS', d.directSum _ _ (subSubmoduleSystem _ hS) (subSubmoduleSystem _ hS'),
    d.directSum _ _ (subInProof_16 _ hS) (subInProof_16 _ hS'),
    addIdentity_376 d (submoduleSystemDirectSumSubmodules hS hS') hS hS' fun ℓ => localImageDefectENNReal_blockDiagonal ℓ t t' S S']
  ring

theorem integralIdentityIdentity_23 (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) :
    d.integralMapDegreeDefect (reindexSubspace e S) (t.submatrix f.symm e.symm) = d.integralMapDegreeDefect S t := by
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [show restrictedKernel (t.submatrix f.symm e.symm) (reindexSubspace e S) = reindexSubspace e (restrictedKernel t S) from comapSubmoduleIdentity_37 e f (intMatrixCast ℚ t) S,
    show rationalImage (t.submatrix f.symm e.symm) (reindexSubspace e S) = reindexSubspace f (rationalImage t S) from submatrixIdentity_11 e f (intMatrixCast ℚ t) S,
    d.reindex e S hS, d.reindex e _ (subSubmoduleSystem t hS), d.reindex f _ (subInProof_16 _ hS),
    summableEq fun ℓ => submatrixIdentity_4 ℓ e f t S]

theorem integralIdentityIdentity_20 (g : renamingGroup MixedAlphabetIndex) (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) :
    d.integralMapDegreeDefect ((A.act.hom g).app ι S) t = d.integralMapDegreeDefect S t := by
  have hk : restrictedKernel t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (restrictedKernel t S) := by
    simp only [ArithmeticGaussianGeometry.restrictedKernel, SubmoduleSystem.Hom.appIdentity, SubmoduleSystem.Hom.app_comap, SubmoduleSystem.Hom.appEqBot]
  have hi : rationalImage t ((A.act.hom g).app ι S) = (A.act.hom g).app κ (rationalImage t S) :=
    ((A.act.hom g).app_map _ S).symm
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [hk, hi, d.act g S hS, d.act g _ (subSubmoduleSystem t hS), d.act g _ (subInProof_16 _ hS),
    summableEq fun ℓ => actIdentity_5 ℓ g t S]

theorem integralIdentityIdentity_19 [DecidableEq κ] (hS : A.IsStepGenerated S) {t : Matrix κ ι ℤ} (ht : rationalImage t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.integralMapDegreeDefect S (p * t) = d.integralMapDegreeDefect S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (intMatrixCast ℚ p).det := by
    rw [show (intMatrixCast ℚ p).det = (p.det : ℚ) from ((Int.castRingHom ℚ).map_det p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have hk : restrictedKernel (p * t) S = restrictedKernel t S := by
    simp only [ArithmeticGaussianGeometry.restrictedKernel, castIdentity_3, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleEqBot (Matrix.nonsing_inv_mul _ hu)]
  have hi : rationalImage (p * t) S = rationalImage t S := by
    rw [evalDistinctIdentity, ht]
    exact SubmoduleSystem.Sub.subEqTop_5 (Matrix.mul_nonsing_inv _ hu)
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [hk, hi, mulEqLog_3 d hS ht hp]
  ring

theorem integralIdentityEqDet (hS : A.IsStepGenerated S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.integralMapDegreeDefect S (s * t) + d.integralMapDegreeDefect (restrictedKernel (s * t) S) t = d.integralMapDegreeDefect S t + d.integralMapDegreeDefect (rationalImage t S) s := by
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [submoduleSystemIdentity_8, evalDistinctIdentity_4, evalDistinctIdentity]
  linarith [globalImageDefect_comp_add_restrictedKernel d hS s t]

theorem integralIdentityIdentity_22 [DecidableEq ι'] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : rationalImage t' S' ≤ rationalImage t S) :
    d.integralMapDegreeDefect (directSumSubspace S S') (fromCols t t') = d.integralMapDegreeDefect S t -
      d.integralMapDegreeDefect (restrictedKernel (fromCols t t') (directSumSubspace S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hkkImpl : restrictedKernel (fromCols (0 : Matrix ι' ι ℤ) 1) (restrictedKernel (fromCols t t') (directSumSubspace S S')) = directSumSubspace (restrictedKernel t S) ⊥ := by
    simp only [ArithmeticGaussianGeometry.restrictedKernel, matrixIdentity_118, matrixEqZero_27, oneIdentity_8, directSumSubmodulesEqComap_3]
  have e := addIdentity_376 d hS (submoduleSystemDirectSumSubmodules hS hS') (subSubmoduleSystem _ (submoduleSystemDirectSumSubmodules hS hS')) fun ℓ => fromColsIdentity_2 ℓ h
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [hkkImpl, evalDistinctIdentity_22 h, evalDistinctIdentity_21 h, d.directSum _ _ hS hS', d.directSum _ _ (subSubmoduleSystem t hS) (subInProof_21), degEqZero d]
  linarith

end MatrixDegreeCalculus
end ArithmeticProofFramework
