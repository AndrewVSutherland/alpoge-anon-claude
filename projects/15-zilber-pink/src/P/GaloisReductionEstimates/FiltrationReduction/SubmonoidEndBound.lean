module
public import P.GaloisReductionEstimates.FiltrationReduction.CurRes2
public import P.GaloisReductionEstimates.FiltrationReduction.MatrixBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.IntegralSubmoduleSystems.IntegralModelReduction.SupportMonomialEqMatrix
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rBound_19 {A : MixedSampleSpace → Prop} (h : ∀ o, ¬ A o) {r : ℝ} (hr : 0 ≤ r) : eventProbability A ≤ r := by
  have hA : {o | A o} = ∅ := by ext o; simp [h o]
  simp [eventProbability, hA, hr]

theorem cardLeExp_5 {D' : Type} [Fintype D'] [DecidableEq D'] {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (h : (Fintype.card D' : ℝ) * Real.log q ≤ T) : (Fintype.card (expIdentity D' q) : ℝ) ≤ Real.exp (2 * T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.2 (by linarith)

theorem cardBound_90 {K A e β T G D1 dg finrankEqProd ci X M : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) (hK : T ^ 60 ≤ K) (hA : β ≤ A)
    (he : e ≤ β ^ 2 * T ^ 30) (hSphereMembership : K * G - 2 * e ≤ ci) (torsionPoints : dg ≤ K * D1 + e) (hnr : 3 * finrankEqProd ≤ e)
    (hG : A * M + D1 ≤ G) (hc : (ci - dg - 6 * finrankEqProd) / (K * A) ≤ X) : M - 20 * β * T ^ (-20 : ℤ) ≤ X := by
  have hA0Impl : 0 < A := lt_of_lt_of_le hβ hA
  have hPowEqTEq : 0 < T ^ 60 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le hPowEqTEq hK
  have hKA : 0 < K * A := mul_pos hK0 hA0Impl
  have hnum : K * A * M - 5 * e ≤ ci - dg - 6 * finrankEqProd := by
    nlinarith [mul_le_mul_of_nonneg_left hG hK0.le]
  have h1 : T ^ (-20 : ℤ) * T ^ 60 = T ^ 40 := by
    rw [← zpow_natCast T 60, ← zpow_add₀ (ne_of_gt (by linarith)), show (-20 : ℤ) + ((60 : ℕ) : ℤ) = ((40 : ℕ) : ℤ) by norm_num,
      zpow_natCast]
  have h2 : T ^ 30 ≤ T ^ 40 := pow_le_pow_right₀ hT (by norm_num)
  have hTm : 0 ≤ T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
  have hbig : 5 * e ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) := by
    calc 5 * e ≤ 5 * (β ^ 2 * T ^ 30) := by linarith
      _ ≤ 20 * (β ^ 2 * T ^ 40) := by
        have h6Impl := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
        have h7 : 0 ≤ β ^ 2 * T ^ 30 := by positivity
        linarith
      _ = 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) := by
        rw [show 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) = 20 * β ^ 2 * (T ^ (-20 : ℤ) * T ^ 60) by ring, h1]; ring
      _ ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hK hA hβ.le hK0.le) (by positivity)
  have h3 : 5 * e / (K * A) ≤ 20 * β * T ^ (-20 : ℤ) := (div_le_iff₀ hKA).2 hbig
  have h4 : (K * A * M - 5 * e) / (K * A) = M - 5 * e / (K * A) := by
    rw [sub_div, mul_div_cancel_left₀ M hKA.ne']
  have h5 : (K * A * M - 5 * e) / (K * A) ≤ (ci - dg - 6 * finrankEqProd) / (K * A) :=
    div_le_div_of_nonneg_right hnum hKA.le
  linarith

section ValuationFilterCondition

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

theorem divisorsImageIdentity_3 (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) (hA : 0 ≤ divisorsImage.matrixInProof_19) (i) :
    rangeIoi_2 sc.n (divisorsImage.b i) = divisorsImage.matrixInProof_19 * rangeIoi_2 sc.n (divisorsImage.a i) := by
  simp only [rangeIoi_2, NeZeroAlgebraicNumbersNoneData.b, NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

theorem valueNonneg_220 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ rangeIoi_2 n a :=
  Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)

theorem divisorsImageIdentity_4 (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) {lo hi t : ℝ} (hIcoInclusion : divisorsImage.AddMonoidAlgebraCondition lo hi)
    (ht : hi ≤ t) :
    divisorsImage.singleIdentityLeD t ∅ = t * ∑ τ', rangeIoi_2 sc.n (divisorsImage.b (some (.inr divisorsImage.j), τ')) + divisorsImage.D₁ := by
  unfold NeZeroAlgebraicNumbersNoneData.singleIdentityLeD NeZeroAlgebraicNumbersNoneData.D₁ rangeIoi_7
  rw [Finset.sum_empty, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ => setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : 0 < μ := hμ
  have hb : ((divisorsImage.b (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ) m μ) =
      (divisorsImage.matrixInProof_19.toNNReal : ℝ) * ((divisorsImage.a (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.a (some (.inr divisorsImage.j), divisorsImage.τ) m μ) := by
    simp only [NeZeroAlgebraicNumbersNoneData.b, NNReal.coe_mul]; ring
  by_cases hd : (divisorsImage.a (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.a (some (.inr divisorsImage.j), divisorsImage.τ) m μ = 0
  · simp only [hb, hd, mul_zero, zero_mul, zero_div]
  · have hminImpl : min t μ = μ := min_eq_right ((hIcoInclusion m μ hd).2.trans ht)
    simp only [hminImpl]
    exact mul_div_cancel_right₀ _ hμ0.ne'

end ValuationFilterCondition

namespace DataImpl

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (D : DataImpl w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

theorem distBound_200 {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • entropyFiltration w.W Z) ≤ 3) :
    dist (t • entropyFiltration (w.A.res p.1.P) Z) ((w.res p).resInProof y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  rw [← ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.resIdentity_4 w.toSubmoduleMaskElimMaskData p hZImpl]
  change dist (t • (w.res p).resInProof (entropyFiltration w.W Z)) _ ≤ 3
  rw [← (w.res p).resIdentity t, dist_comm]
  exact (ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.distBound_3 w.toSubmoduleMaskElimMaskData p y _).trans hy

theorem resIdentity_39 : D.submonoidEndRes = (w.res p).zModGtSub D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal := rfl

theorem resLeCur : 3 * radius ((w.res p).submonoidEndHaveIPrime D.cur.D.saturatedFiltration) ≤ D.cur.err := by
  rw [(w.res p).submonoidEndOnePointEq D.cur.D.saturatedFiltration (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.cardBound_7

theorem powLeCur_2 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem divisorsImageIdentity_9 :
    ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.b (some (.inr D.divisorsImage.j), τ')) = D.divisorsImage.matrixInProof_19 * D.divisorsImageInr := by
  have hA : 0 ≤ D.divisorsImage.matrixInProof_19 := g.hValuePos.le.trans D.divisorsImage.hMatrixBound_3
  simp only [divisorsImageIdentity_3 D.divisorsImage hA, DataImpl.divisorsImageInr, Finset.mul_sum]

theorem mulLeSubmonoidEnd (t : ℝ≥0) (ht1Impl : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.divisorsImageInr - D.o ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (t • D.repEqZero D.Y) D.submonoidEndRes - D.submonoidEndRes.ringHomEqSupport := by
  have hβ : 0 < g.β := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hA0Impl : 0 < D.divisorsImage.matrixInProof_19 := lt_of_lt_of_le hβ D.divisorsImage.hMatrixBound_3
  have hCoeffEqAlgebraMap : (1 : ℝ) ≤ t := by exact_mod_cast ht1Impl
  have hY : IsUniformLocal D.Y := D.divisorsImage.noneInProof (.inr ())
  obtain ⟨y, hyI, distInProof_13, hyg⟩ := D.cur.hTLePow (t : ℝ) hCoeffEqAlgebraMap ht' (expIdentity w.D (AlgebraicNumbersImpl (.inr ())))
    (cardLeExp_5 hT0Impl.le (D.divisorsImage.hPowLeAlgebraicNumbers (.inr ())).2) D.Y hY (fun x => lieLeNorm (w.linearIndependentMemSubmodule 1) x)
    (rBound_19 (fun o h => h rfl) (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have hdetImpl : (toidealMvPowerSeries !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toidealMvPowerSeries, Matrix.det_fin_two]
  have hF : toF (toidealMvPowerSeries !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) = toZeroMatrix (OnePoint.infty : OnePoint L) := by
    rw [supportMonomialEqMatrix_3]; ext i j; fin_cases i <;> fin_cases j <;> simp [toidealMvPowerSeries, toF]
  have hgx : (toidealMvPowerSeries !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      toZeroMatrix (OnePoint.infty : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    rw [supportMonomialEqMatrix_3]; ext i j; fin_cases i <;> fin_cases j <;> simp [toidealMvPowerSeries]
  have hc := (w.res p).toFLeSubmonoidEnd_4 D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal hdetImpl hgx hyI
    (distBound_200 hY.1 t y distInProof_13)
  rw [hF, Real.coe_toNNReal _ hA0Impl.le] at hc
  rw [resIdentity_39]
  have hG : D.divisorsImage.matrixInProof_19 * (t * D.divisorsImageInr) + D.divisorsImage.D₁ ≤ D.divisorsImage.singleIdentityLeD t ∅ := by
    rw [divisorsImageIdentity_4 D.divisorsImage D.subInProof ht, D.divisorsImageIdentity_9]; exact le_of_eq (by ring)
  unfold DataImpl.o
  exact cardBound_90 hβ (by linarith) D.powLeCur_2 D.divisorsImage.hMatrixBound_3 D.cur.logLeMax hyg D.cur.curBound D.resLeCur hG hc

theorem submonoidEndBound (t : ℝ≥0) (ht1Impl : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (t • D.repEqZero D.divisorsImage.X) D.submonoidEndRes - D.submonoidEndRes.ringHomEqSupport := by
  have hβ : 0 < g.β := g.hValuePos
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hA0Impl : 0 < D.divisorsImage.matrixInProof_19 := lt_of_lt_of_le hβ D.divisorsImage.hMatrixBound_3
  have hCoeffEqAlgebraMap : (1 : ℝ) ≤ t := by exact_mod_cast ht1Impl
  have hX : IsUniformLocal D.divisorsImage.X := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E := D.divisorsImage.X) (E' := fun o => (D.divisorsImage.T₀ o, D.divisorsImage.T₁ o)) D.divisorsImage.valuationIdentity_2
  have hu : ∀ v, D.divisorsImage.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.hAddBound v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, distInProof_13, hyg⟩ := D.cur.hLogLePow_2 0 hu hh (t : ℝ) hCoeffEqAlgebraMap ht' (expIdentity w.D N)
    (cardLeExp_5 hT0Impl.le D.divisorsImage.hAlgebraicNumbersLeCard.2) D.divisorsImage.X hX (fun x => lieLeNorm (w.linearIndependentMemSubmodule 1) x)
    (rBound_19 (fun o h => h (by simp [NeZeroAlgebraicNumbersNoneData.V])) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have hdetImpl : (matrixInProof_31 (D.divisorsImage.τ • (0 : 𝓞 L))).det = 1 := by simp [matrixInProof_31, Matrix.det_fin_two_of]
  have hgx : (matrixInProof_31 (D.divisorsImage.τ • (0 : 𝓞 L))).map p.1.ι =
      toZeroMatrix ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_31, toZeroMatrix]
  have hc := (w.res p).toFLeSubmonoidEnd_4 D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal hdetImpl hgx hyI
    (distBound_200 hX.1 t y distInProof_13)
  rw [Real.coe_toNNReal _ hA0Impl.le] at hc
  rw [resIdentity_39]
  have hG : D.divisorsImage.matrixInProof_19 * 0 + D.divisorsImage.D₁ ≤ D.divisorsImage.singleIdentityLeD t ∅ := by
    rw [divisorsImageIdentity_4 D.divisorsImage D.subInProof ht, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg t.2 (Finset.sum_nonneg fun _ _ => valueNonneg_220 _ _))
  have h := cardBound_90 hβ (by linarith) D.powLeCur_2 D.divisorsImage.hMatrixBound_3 D.cur.logLeMax hyg D.cur.curBound D.resLeCur hG hc
  unfold DataImpl.o
  linarith

end DataImpl

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory
