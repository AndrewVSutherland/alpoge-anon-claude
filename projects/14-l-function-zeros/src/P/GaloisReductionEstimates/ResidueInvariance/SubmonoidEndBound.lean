module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.SubmonoidEndBound
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity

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

theorem distBound_279 {Γ : Type} (Z : MixedSampleSpace → Γ) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • entropyFiltration w.W Z) ≤ 3) :
    dist (t • D.repEqZero Z) (S.res.resInProof y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  change dist (t • S.res.resInProof (entropyFiltration w.W Z)) _ ≤ 3
  rw [← S.res.resIdentity t, dist_comm]
  exact (S.res.distBound_9 _ _).trans hy

theorem resIdentity_44 : D.submonoidEndRes = S.res.zModGtSub D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal := rfl

theorem resLeCur_2 : 3 * radius (S.res.submonoidEndHaveIPrime D.cur.D.saturatedFiltration) ≤ D.cur.err := by
  rw [S.res.submonoidEndOnePointEq D.cur.D.saturatedFiltration (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.cardBound_7

theorem powLeCur_3 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem rangeIoiEqDivisorsImage :
    ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.b (some (.inr D.divisorsImage.j), τ')) = D.divisorsImage.matrixInProof_19 * D.divisorsImageInr := by
  have hA : 0 ≤ D.divisorsImage.matrixInProof_19 := g.hValuePos.le.trans D.divisorsImage.hMatrixBound_3
  simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.divisorsImageIdentity_3 D.divisorsImage hA, NeZeroAlgebraicNumbersCurData.divisorsImageInr, Finset.mul_sum]

theorem divisorsImageBound_5 (t : ℝ≥0) (ht : D.hi ≤ t) :
    D.divisorsImage.matrixInProof_19 * (t * D.divisorsImageInr) + D.divisorsImage.D₁ ≤ D.divisorsImage.singleIdentityLeD t ∅ := by
  rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.divisorsImageIdentity_4 D.divisorsImage D.subInProof ht, D.rangeIoiEqDivisorsImage]
  exact le_of_eq (by ring)

variable {D}

theorem mulLeSubmonoidEnd (t : ℝ≥0) (ht1Impl : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.divisorsImageInr - D.o ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (t • D.repEqZero D.Y) D.submonoidEndRes - D.submonoidEndRes.ringHomEqSupport := by
  have hβ : 0 < g.β := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hA0Impl : 0 < D.divisorsImage.matrixInProof_19 := lt_of_lt_of_le hβ D.divisorsImage.hMatrixBound_3
  have hCoeffEqAlgebraMap : (1 : ℝ) ≤ t := by exact_mod_cast ht1Impl
  have hY : IsUniformLocal D.Y := D.divisorsImage.noneInProof (.inr ())
  obtain ⟨y, hyI, distInProof_13, hyg⟩ := D.cur.hTLePow (t : ℝ) hCoeffEqAlgebraMap ht' (expIdentity w.D (AlgebraicNumbersImpl (.inr ())))
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.cardLeExp_5 hT0Impl.le (D.divisorsImage.hPowLeAlgebraicNumbers (.inr ())).2) D.Y hY
    (fun x => lieLeNorm (w.linearIndependentMemSubmodule 1) x)
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.rBound_19 (fun o h => h rfl) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have hdetImpl : (toidealMvPowerSeries !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toidealMvPowerSeries, Matrix.det_fin_two]
  have hF : toF (toidealMvPowerSeries !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      toZeroMatrix (OnePoint.infty : OnePoint L) := by
    rw [supportMonomialEqMatrix_3]; ext i j; fin_cases i <;> fin_cases j <;> simp [toidealMvPowerSeries, toF]
  have hgx : (toidealMvPowerSeries !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      toZeroMatrix (OnePoint.infty : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    rw [supportMonomialEqMatrix_3]; ext i j; fin_cases i <;> fin_cases j <;> simp [toidealMvPowerSeries]
  have hc := S.res.toFLeSubmonoidEnd_4 D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal hdetImpl hgx hyI
    (D.distBound_279 D.Y t y distInProof_13)
  rw [hF, Real.coe_toNNReal _ hA0Impl.le] at hc
  rw [resIdentity_44]
  unfold NeZeroAlgebraicNumbersCurData.o
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.cardBound_90 hβ (by linarith) D.powLeCur_3 D.divisorsImage.hMatrixBound_3 D.cur.logLeMax hyg
    D.cur.curBound D.resLeCur_2 (D.divisorsImageBound_5 t ht) hc

theorem submonoidEndBound (t : ℝ≥0) (ht1Impl : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.divisorsImageInr - D.o ≤ submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (t • D.repEqZero D.divisorsImage.X) D.submonoidEndRes - D.submonoidEndRes.ringHomEqSupport := by
  have hβ : 0 < g.β := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hA0Impl : 0 < D.divisorsImage.matrixInProof_19 := lt_of_lt_of_le hβ D.divisorsImage.hMatrixBound_3
  have hCoeffEqAlgebraMap : (1 : ℝ) ≤ t := by exact_mod_cast ht1Impl
  have hX : IsUniformLocal D.divisorsImage.X := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E := D.divisorsImage.X)
    (E' := fun o => (D.divisorsImage.T₀ o, D.divisorsImage.T₁ o)) D.divisorsImage.valuationIdentity_2
  have hu : ∀ v, D.divisorsImage.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.hAddBound v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, distInProof_13, hyg⟩ := D.cur.hLogLePow_2 0 hu hh (t : ℝ) hCoeffEqAlgebraMap ht' (expIdentity w.D N)
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.cardLeExp_5 hT0Impl.le D.divisorsImage.hAlgebraicNumbersLeCard.2) D.divisorsImage.X hX (fun x => lieLeNorm (w.linearIndependentMemSubmodule 1) x)
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.rBound_19 (fun o h => h (by simp [NeZeroAlgebraicNumbersNoneData.V]))
      (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have hdetImpl : (matrixInProof_31 (D.divisorsImage.τ • (0 : 𝓞 L))).det = 1 := by simp [matrixInProof_31, Matrix.det_fin_two_of]
  have hgx : (matrixInProof_31 (D.divisorsImage.τ • (0 : 𝓞 L))).map p.1.ι =
      toZeroMatrix ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_31, toZeroMatrix]
  have hc := S.res.toFLeSubmonoidEnd_4 D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal hdetImpl hgx hyI
    (D.distBound_279 D.divisorsImage.X t y distInProof_13)
  rw [Real.coe_toNNReal _ hA0Impl.le] at hc
  rw [resIdentity_44]
  unfold NeZeroAlgebraicNumbersCurData.o
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory.cardBound_90 hβ (by linarith) D.powLeCur_3 D.divisorsImage.hMatrixBound_3 D.cur.logLeMax hyg
    D.cur.curBound D.resLeCur_2 (D.divisorsImageBound_5 t ht) hc

end NeZeroAlgebraicNumbersCurData

end ArtinLSeries.ResidueInvariance
