module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.EntropyEstimates.ScaleWindowEstimates.ScIdentity
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroMatrix3
public import P.ResidueBoxFamilies.OrderReduction.MulIdentity
public import P.GaloisReductionEstimates.PrimeDigitCones.DistLeMul
public import P.EntropyEstimates.ScaleWindowEstimates.InjectiveGtZMod
public import P.EntropyEstimates.ScaleWindowEstimates.LogBound
public import P.EntropyEstimates.ScaleWindowEstimates.XLePow
public import P.GaloisPrimeEstimates.TruncatedTowers.LeTransNotNonemptyIffEqEmpty
public import P.EntropyEstimates.ScaleWindowEstimates.RangeLeAdd
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ArtinLSeries.Filter.SubgroupEquivCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} [Fintype Γ]

theorem topIdentity_90 {X : MixedSampleSpace → Γ} {B : FamElimInrDepNilData} (hB : B.Is X) : entropyFiltration W X = B.top W := by
  unfold entropyFiltration FamElimInrDepNilData.top
  rw [show Setoid.ker X = B.existsArithmeticAbelianHeights from hB]

theorem topEqZero_7 (B : FamElimInrDepNilData) (θ : ℝ≥0) : θ • B.top W ⊞₂ θ • B.existsCharZeroIsAlgClosed W = 0 := by
  rw [← boxIdentity, boxMidIdentityEq, LevelLift.topEqZero, RadialMetricAction.valueEqZero_10]

theorem monoFderiv {n n' z : W.M.F} (h : RadialMetricAction.IdealIndRenameBindData n n' z) (θ : ℝ≥0) : RadialMetricAction.IdealIndRenameBindData (θ • n) (θ • n') z := by
  unfold RadialMetricAction.IdealIndRenameBindData at *
  rw [matrixIdentity_2, matrixIdentity_2, ← mul_add, h, mul_zero]

theorem unfoldMatrixIdentity {n n' z : W.M.F} (h : RadialMetricAction.IdealIndRenameBindData n n' z) (a : ℝ≥0) : IdealIndRenameBindData n n' (a • z) := by
  unfold RadialMetricAction.IdealIndRenameBindData at *
  rw [matrixIdentity_4, matrixIdentity_4, ← mul_add, h, mul_zero]

theorem leTransSumLeSum {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : UnivFilterCondition_2 K Q) (hK' : 0 ≤ K') (hK : K' ≤ K) :
    UnivFilterCondition_2 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

variable [W.IsDense]

theorem yIdentity_73 {X : MixedSampleSpace → Γ} {B : FamElimInrDepNilData} (hB : B.Is X) {y : W.M.F} (hy : IsFixedByStabilizer X y) (θ : ℝ≥0) :
    (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ⊞₂ θ • entropyFiltration W X = y := by
  have hdiscInProof_2 : B.subringInProof_3 y := IsFixedByStabilizer.on hy (show B.existsArithmeticAbelianHeights ≤ Setoid.ker X from le_of_eq (show Setoid.ker X = B.existsArithmeticAbelianHeights from hB).symm)
  have h0 : θ • B.top W ⊞₂ θ • B.existsCharZeroIsAlgClosed W = 0 := topEqZero_7 B θ
  have hy' : RadialMetricAction.IdealIndRenameBindData (θ • B.top W) (θ • B.existsCharZeroIsAlgClosed W) y := monoFderiv (LevelLift.topInProof_4 hdiscInProof_2) θ
  have hn : RadialMetricAction.IdealIndRenameBindData (θ • B.top W) (θ • B.existsCharZeroIsAlgClosed W) (θ • B.existsCharZeroIsAlgClosed W) :=
    unfoldMatrixIdentity (monoFderiv (LevelLift.topInProof_4 (FamElimInrDepNilData.subringTop (W := W) B).2) θ) θ
  rw [topIdentity_90 hB, RadialMetricAction.IdealIndRenameBindData.elimInProof h0 hy' hn, ← boxIdentity, LevelLift.topEqZero, RadialMetricAction.valueEqZero_10, RadialMetricAction.boxEqTop]

theorem distBound_298 {X : MixedSampleSpace → Γ} {B : FamElimInrDepNilData} (hB : B.Is X) {y : W.M.F} (hy : IsFixedByStabilizer X y) (θ : ℝ≥0) :
    dist y (projFixedByStabilizer X (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ⊞₂ θ • entropyFiltration W X) ≤
      dist (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W) (projFixedByStabilizer X (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W)) := by
  calc dist y (projFixedByStabilizer X (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ⊞₂ θ • entropyFiltration W X)
      = dist ((y ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ⊞₂ θ • entropyFiltration W X) (projFixedByStabilizer X (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ⊞₂ θ • entropyFiltration W X) := by
        rw [yIdentity_73 hB hy θ]
    _ ≤ dist (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W) (projFixedByStabilizer X (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W)) + dist (θ • entropyFiltration W X) (θ • entropyFiltration W X) :=
        distBound _ _ _ _
    _ = _ := by rw [dist_self, add_zero]

theorem matrixBound_276 {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) {B : FamElimInrDepNilData} (hB : B.Is X) (y : W.M.F) (θ : ℝ≥0) :
    conePairing (projFixedByStabilizer X (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W)) (entropyFiltration W X) ≤
      -conePairing y (B.existsCharZeroIsAlgClosed W) - θ * H X +
        Real.sqrt (H X) * dist (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W) (projFixedByStabilizer X (y ⊞₂ θ • B.existsCharZeroIsAlgClosed W)) := by
  set u := y ⊞₂ θ • B.existsCharZeroIsAlgClosed W with hu
  have hF : entropyFiltration W X = B.top W := topIdentity_90 hB
  have hAddBound_16 : radius (entropyFiltration W X) = Real.sqrt (H X) := by
    rw [← radius_sq_entropyFiltration_eq_entropy (W := W) hX.1, Real.sqrt_sq (valueNonneg _)]
  have e0 : B.top W ⊞₂ B.existsCharZeroIsAlgClosed W = 0 := by rw [boxMidIdentityEq]; exact LevelLift.topEqZero B
  have h1 : conePairing u (entropyFiltration W X) + conePairing u (B.existsCharZeroIsAlgClosed W) ≤ 0 := by
    have := matrixBound u (B.top W) (B.existsCharZeroIsAlgClosed W)
    rw [e0, matrixEqZero, ← hF] at this
    exact this
  have p1 := LevelLift.topInProof_4 (FamElimInrDepNilData.subringTop (W := W) B).2
  have p2 := LevelLift.topInProof_4 (FamElimInrDepNilData.subringTop (W := W) B).1
  unfold RadialMetricAction.IdealIndRenameBindData at p1 p2
  have d : conePairing (B.top W) (B.top W) = H X := by rw [matrixEqPow, ← hF, radius_sq_entropyFiltration_eq_entropy hX.1]
  have c : conePairing (B.existsCharZeroIsAlgClosed W) (B.top W) = conePairing (B.top W) (B.existsCharZeroIsAlgClosed W) := matrixIdentity _ _
  have hnn : conePairing (B.existsCharZeroIsAlgClosed W) (B.existsCharZeroIsAlgClosed W) = H X := by linarith
  have h2 : conePairing (B.existsCharZeroIsAlgClosed W) y + θ * H X ≤ conePairing (B.existsCharZeroIsAlgClosed W) u := by
    have := matrixBound (B.existsCharZeroIsAlgClosed W) y (θ • B.existsCharZeroIsAlgClosed W)
    rw [matrixIdentity_2, hnn] at this
    exact this
  have h3 : conePairing (entropyFiltration W X) (projFixedByStabilizer X u) - conePairing (entropyFiltration W X) u ≤ radius (entropyFiltration W X) * dist (projFixedByStabilizer X u) u := matrixLeDist _ _ _
  rw [matrixIdentity (entropyFiltration W X) (projFixedByStabilizer X u), matrixIdentity (entropyFiltration W X) u, hAddBound_16, dist_comm] at h3
  rw [matrixIdentity (B.existsCharZeroIsAlgClosed W) y, matrixIdentity (B.existsCharZeroIsAlgClosed W) u] at h2
  linarith

end ArtinLSeries.Filter.SubgroupEquivCondition

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem zModGtAdd_2 (hH : NeZeroMeasurableConditionCondition) (hR : PrimesCardCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, coeffGt v * ∑ i : Fin m,
          ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              toSubmoduleAlg v (artinLSeriesFilter (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (subringInProof_13 m : ℝ) * gam + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
      Function.Injective (matrixInProof_47 (matrixInProof_253 E) N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 (matrixInProof_253 E) N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R)
          (FamilyOperations.distDistBound ((5 * m : ℕ) : ℝ≥0) id (mulNotMemNonunits (matrixInProof_253 E) N ϖ R)) (ResidueFamilyEstimates.oneInProof sc 6) ∧
        ∀ X : MixedSampleSpace → CoeffEvalCondition (matrixInProof_253 E) N, IsUniformLocal X →
          conePairing ((mulNotMemNonunits (w := w) (matrixInProof_253 E) N ϖ R).Y X) (entropyFiltration w.A.toGaussianGeometry X) ≤
            5 * κ * (subringInProof_13 m : ℝ) * gam + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
              ResidueFamilyEstimates.oneInProof sc 6 := by
  obtain ⟨CardBoxCondition, cBImpl, hB⟩ := existsNeZeroMatrix_16 hH
  obtain ⟨CP, countablePolynomial, hP⟩ := mulIdentity_818 hH hR
  obtain ⟨hHrr_3, spanBoundSubmodule, hI⟩ := scIdentity_5 hH (cBImpl + countablePolynomial)
  obtain ⟨FiniteDimensionalStarCondition, countableMvPolynomial, hM⟩ := rangeLeAdd
  obtain ⟨c₀, hc₀⟩ := RpowNegRpowPosOfPosTheory_3.xLePow_33 CP
  refine ⟨CardBoxCondition + CP + hHrr_3 + FiniteDimensionalStarCondition, cBImpl + countablePolynomial + spanBoundSubmodule + countableMvPolynomial + c₀ + 1, ?_⟩
  intro w sc g hE ε Θ r κ m N hN ϖ i₀ kl hMap hS E hreg hEb hinj qInProof matrixInProof_955 hLogLePow_15 R hR1 hR2Impl
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have aevalInProof_82 : ∀ C' : ℕ, C' ≤ CardBoxCondition + CP + hHrr_3 + FiniteDimensionalStarCondition → (ϖ : ℝ) * Θ ^ C' ≤ R :=
    fun C' h => le_trans (powBoundInProof_232 ϖ hOneStrictBound_2 h) hR1
  set maxInProof_122 : ℝ := max qInProof 1 with maxInProof_132
  have hMatrixEqLeTrans_5 : ∀ x α, |(matrixInProof_47 (matrixInProof_253 E) N x α : ℝ)| ≤ maxInProof_122 := fun x α => le_trans (matrixInProof_955 x α) (le_max_left _ _)
  have hLogEqBy_270 : Real.log maxInProof_122 ≤ Θ ^ 2 := by
    rcases le_total qInProof 1 with h | h
    · rw [maxInProof_132, max_eq_right h, Real.log_one]; positivity
    · rw [maxInProof_132, max_eq_left h]; exact hLogLePow_15
  have hLeMaxRightIdentity_43 : 1 ≤ maxInProof_122 := le_max_right _ _
  obtain ⟨sc', g', k, hEImpl, hω, hT, hG, -, -, hn', hβ', hWithZeroIdentity, hWithZeroIdentity_2, hknImpl, hPowIdentity_101, hValueEqZero_15, hKeyIdentity, hDepConditionIdentity, topInProof_65, ⟨J⟩⟩ :=
    hI w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) maxInProof_122 hLeMaxRightIdentity_43 hLogEqBy_270
  have coefficientNormInProof : (1 : ℝ) ≤ sc'.T := by linarith [sc'.tEqLeSelfPowLe]
  have hTs : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hAddBound_15 : 1 ≤ g'.β := le_trans (one_le_pow₀ coefficientNormInProof) hEImpl.logBound.2.2.2.1
  have logInProof_149 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hpowImpl : ∀ a : ℕ, a ≤ cBImpl + countablePolynomial → (g'.β * sc'.T) ^ a ≤ (g'.β * sc'.T) ^ (cBImpl + countablePolynomial) :=
    fun a h => pow_le_pow_right₀ logInProof_149 h
  have hScIdentity_19 : ∀ a : ℕ, a ≤ cBImpl + countablePolynomial → UnivFilterCondition_2 ((g'.β * sc'.T) ^ a) (fun i => 2 ^ k i) :=
    fun a h => SubgroupEquivCondition.leTransSumLeSum hPowIdentity_101 (by positivity) (hpowImpl a h)
  have hScIdentity_16 : ∀ a : ℕ, a ≤ cBImpl + countablePolynomial → ∀ i, maxInProof_122 * (g'.β * sc'.T) ^ a ≤ (2 : ℝ) ^ k i :=
    fun a h i => le_trans (mul_le_mul_of_nonneg_left (hpowImpl a h) (by positivity)) (hValueEqZero_15 i)
  have hScIdentity_18 : ∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (countablePolynomial * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 (Nat.mul_le_mul_right _ (by omega)))
      (pow_nonneg sc'.valueNonneg_42 _)) (hKeyIdentity i)
  have hbelow := hB w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega))
    (matrixInProof_253 E) hinj maxInProof_122 hMatrixEqLeTrans_5 hLogEqBy_270 R (aevalInProof_82 CardBoxCondition (by omega)) hR2Impl sc' g' (hEImpl.mono (by omega)) hω hT hG hβ'
    hWithZeroIdentity hWithZeroIdentity_2 k (hScIdentity_19 cBImpl (by omega)) hDepConditionIdentity (hScIdentity_16 cBImpl (by omega)) hknImpl J
  have hMonoIdentity_9 := hP w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega))
    (matrixInProof_253 E) hinj maxInProof_122 hMatrixEqLeTrans_5 hLogEqBy_270 R (aevalInProof_82 CP (by omega)) hR2Impl sc' g' hn' (hEImpl.mono (by omega)) hω hT hG hβ'
    hWithZeroIdentity hWithZeroIdentity_2 k (hScIdentity_19 countablePolynomial (by omega)) hDepConditionIdentity (hScIdentity_16 countablePolynomial (by omega)) hknImpl hScIdentity_18 topInProof_65 J _ hbelow
  have hAddNeZero_3 : 2 * maxInProof_122 < (2 : ℝ) ^ sc'.n := by
    have memComplSingletonIff : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ hTs
    have : 2 * maxInProof_122 < 4 * maxInProof_122 * sc.T ^ 20 := by nlinarith
    exact lt_of_lt_of_le this hn'
  have hι := EqZeroOfAbsLtDvdIntCastEqIntCastTheory.injectiveGtZMod_8 (n := sc'.n) hinj hMatrixEqLeTrans_5 hAddNeZero_3
  have hErrBound : ResidueFamilyEstimates.oneInProof sc' 5 = ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; rw [hT]
  obtain ⟨hPowEqPowAdd_4, hAddIdentity_60⟩ := hc₀ _ (by omega) sc Θ hS.leTransLe hS.hPowBound_7
  have hθ : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by push_cast; ring
  have key : ∀ X : MixedSampleSpace → CoeffEvalCondition (matrixInProof_253 E) N, IsUniformLocal X → ∃ B : FamElimInrDepNilData, B.Is X ∧
      (mulNotMemNonunits (w := w) (matrixInProof_253 E) N ϖ R).Y X =
        projFixedByStabilizer X ((MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ∧
      dist ((MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
        (projFixedByStabilizer X ((MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)) ≤
        4 * (20 * ResidueFamilyEstimates.oneInProof sc 5 + Θ ^ CP * sc.T ^ (-(1 / 81 : ℝ))) := by
    intro X hX
    obtain ⟨B, hBX, hd⟩ := DistSmulAddRightCancelTheory.distLeMul_80 (w := w) hι hMonoIdentity_9 X hX
    rw [hErrBound] at hd
    exact ⟨B, hBX, iocIdentity hBX ((MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).fix X hX) _, hd⟩
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨B, hBX, hCutEqMin, hd⟩ := key X hX
    show dist ((MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).Y X)
      ((mulNotMemNonunits (w := w) (matrixInProof_253 E) N ϖ R).Y X ⊞₂ ((5 * m : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X) ≤ ResidueFamilyEstimates.oneInProof sc 6
    rw [hθ, hCutEqMin]
    exact le_trans (SubgroupEquivCondition.distBound_298 hBX ((MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).fix X hX) _)
      (hd.trans hPowEqPowAdd_4)
  · obtain ⟨B, hBX, hCutEqMin, hd⟩ := key X hX
    rw [hCutEqMin]
    have h1 := SubgroupEquivCondition.matrixBound_276 hX hBX ((MvPolynomialIsHomogeneousCondition (w := w) (matrixInProof_253 E) N ϖ R).Y X) (5 * m : ℝ≥0)
    have h2 := hM w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) E hreg hEb
      R (aevalInProof_82 FiniteDimensionalStarCondition (by omega)) hR2Impl X hX B hBX
    have hH0 : 0 ≤ H X := valueNonneg_20 X
    have hHLeAdd : H X ≤ κ * (m + 1) * Real.log (3 * maxInProof_122) := FloorNonnegCardIccTheory.logBound_91 hinj hLeMaxRightIdentity_43 hMatrixEqLeTrans_5 X hX
    have hLogIdentity_5 : Real.log (3 * maxInProof_122) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hκ : (κ : ℝ) ≤ Θ := hS.realInProof_6
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
    have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
    have hLogLeAdd_2 : 0 ≤ Real.log (3 * maxInProof_122) := Real.log_nonneg (by linarith)
    have hSizeIdentity : H X ≤ (2 * Θ ^ 2) ^ 2 := by
      have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by positivity)
      have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * maxInProof_122) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
        mul_le_mul e1 hLogIdentity_5 hLogLeAdd_2 (by positivity)
      nlinarith
    have hsq : Real.sqrt (H X) ≤ 2 * Θ ^ 2 := by
      rw [show 2 * Θ ^ 2 = Real.sqrt ((2 * Θ ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt hSizeIdentity
    have h3 := hAddIdentity_60 (Real.sqrt (H X)) (Real.sqrt_nonneg _) hsq
    have h4 := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (H X))
    push_cast at h1
    linarith

end ArtinLSeries.Filter
