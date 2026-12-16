module
public import P.GaloisReductionEstimates.FiltrationReduction.CurRes
public import P.GaloisReductionEstimates.FiltrationReduction.CurLeSubmonoidEnd
public import P.GaloisReductionEstimates.FiltrationReduction.DistLeCur
public import P.GaloisReductionEstimates.FiltrationReduction.PolynomialIdentityLeSubmonoidEnd2
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.AddBound
public import P.GaloisReductionEstimates.FiltrationReduction.SumBoundLe
public import P.GaloisReductionEstimates.FiltrationReduction.ToFLeSubmonoidEnd
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_289 {T β a hi realInProof_3 e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ realInProof_3) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (realInProof_3 + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (realInProof_3 + T ^ (-8 : ℤ)) := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with hAlgebraMapEqEval
  have hClosedBallMembership : 0 < X := zpow_pos hT0Impl _
  have hPowEqOneLePow_3 : T ^ (-8 : ℤ) = T * X := by
    rw [hAlgebraMapEqEval, ← zpow_one_add₀ hT0Impl.ne']; norm_num
  have hNormLeT : T ^ 9 * X = 1 := by
    rw [hAlgebraMapEqEval, ← zpow_natCast, ← zpow_add₀ hT0Impl.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hsTImpl : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt hT0Impl.le
    nlinarith
  rw [hPowEqOneLePow_3]
  have h1 : hi * a * realInProof_3 ≤ a * (β * T ^ 2) * realInProof_3 := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsTImpl hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hPowEqLeTrans_35 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have k1Impl : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have k2Impl : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [k2Impl, hNormLeT, mul_one] at k1Impl
    have k3 : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

namespace NeZeroAlgebraicNumbersCurData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

def hyyHy (realInProof_3 : ℝ) : ℝ := D.cur.k * D.divisorsImage.matrixInProof_19 * (g.β * sc.T ^ 2) * (realInProof_3 + sc.T ^ (-8 : ℤ))

theorem resLeHyyHy (w₀ : C) (V₀ : MixedSampleSpace → 𝓞 L) (locInl : Loc V₀)
    (hpr : eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + D.ul w₀ * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x) (realInProof_3 : ℝ) (hθ₀ : 0 ≤ realInProof_3)
    (hθ : conePairing (w.resInProof p x) (D.repEqZero D.divisorsImage.X) ≤ realInProof_3) (q : ℕ) (hq : 2 * matrixInProof_92 sc g ≤ q) :
    (w.res p).ValuationLamCondition D.cur.D.saturatedFiltration OnePoint.infty q ≤ D.hyyHy realInProof_3 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have isCoprimeAlgebraMap_2 : g.β ≤ D.divisorsImage.matrixInProof_19 := D.divisorsImage.hMatrixBound_3
  have hMatrixNonneg_3 : 0 < D.divisorsImage.matrixInProof_19 := lt_of_lt_of_le filterInProof_54 isCoprimeAlgebraMap_2
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) D.logBound.1.2.2.2.1
  have hLeTransIdentity_25 : 1 ≤ D.hi := le_trans hAddBound_15 (le_trans D.mulBoundInProof_2 D.lo_le)
  have hHiNonneg : 0 ≤ D.hi := by linarith
  obtain ⟨hXLeExp, -, -⟩ := indepIff.1 D.divisorsImage.valuationIdentity_2
  have hLocIdentity_16 : Loc D.divisorsImage.X := hXLeExp.1
  have hoff : ∀ v, D.divisorsImage.τ • (0 : 𝓞 L) ≠ ((D.cur.cN v : ℤ) : 𝓞 L) := by
    intro v h
    rw [_root_.smul_zero] at h
    have h1 : D.cur.cN v = 0 := by exact_mod_cast h.symm
    have := (D.cur.hAddBound v).2
    omega
  have logMax_18 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    simp [NumberField.house]; positivity
  have hcard : (Fintype.card (expIdentity w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [w.cardIdentity_3, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [← Real.exp_log (pow_pos hN _), Real.log_pow]
    exact Real.exp_le_exp.2 (by linarith [D.divisorsImage.hAlgebraicNumbersLeCard.2])
  have hDivisorsImageDistinct_2 : eventProbability (fun o => (fun v => lieLeNorm (w.linearIndependentMemSubmodule 1) v) (D.divisorsImage.X o) ≠
      D.divisorsImage.V none o + (0 : 𝓞 L) * D.divisorsImage.V (some (.inr D.divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    have : (fun o => (fun v => lieLeNorm (w.linearIndependentMemSubmodule 1) v) (D.divisorsImage.X o) ≠
        D.divisorsImage.V none o + (0 : 𝓞 L) * D.divisorsImage.V (some (.inr D.divisorsImage.j)) o) = fun _ => False := by
      funext o; simp [NeZeroAlgebraicNumbersNoneData.V]
    rw [this, ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun _ h => h)]
    positivity
  obtain ⟨y, hy, distInProof_13, hyc⟩ := D.cur.hLogLePow_2 0 hoff logMax_18 D.hi hLeTransIdentity_25 D.lamBound_5 (expIdentity w.D N) hcard D.divisorsImage.X hXLeExp
    (fun v => lieLeNorm (w.linearIndependentMemSubmodule 1) v) hDivisorsImageDistinct_2 ∅ (by simp) (by simp)
  have hMatrixBound : D.divisorsImage.D₁ ≤ D.divisorsImage.singleIdentityLeD D.hi ∅ := by
    have hm : 0 ≤ D.hi * ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.b (some (.inr D.divisorsImage.j), τ')) := by
      refine mul_nonneg hHiNonneg (Finset.sum_nonneg fun τ' _ => Finset.sum_nonneg fun m _ => ?_)
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
        div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
    have heq : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
        ((D.divisorsImage.b (none, D.divisorsImage.τ) m μ : ℝ) - D.divisorsImage.b (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ) * min D.hi μ / μ) =
        D.divisorsImage.D₁ := by
      unfold NeZeroAlgebraicNumbersNoneData.D₁ rangeIoi_7
      refine Finset.sum_congr rfl fun m _ => ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      by_cases hd : (D.divisorsImage.a (none, D.divisorsImage.τ) m μ : ℝ) - D.divisorsImage.a (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ = 0
      · have : (D.divisorsImage.b (none, D.divisorsImage.τ) m μ : ℝ) - D.divisorsImage.b (some (.inr D.divisorsImage.j), D.divisorsImage.τ) m μ = 0 := by
          simp only [NeZeroAlgebraicNumbersNoneData.b, NNReal.coe_mul]; rw [← mul_sub, hd, mul_zero]
        simp [this]
      · have hw := (D.subInProof m μ hd).2
        rw [min_eq_right hw, mul_div_assoc, div_self hμ0.ne', mul_one]
    unfold NeZeroAlgebraicNumbersNoneData.singleIdentityLeD
    rw [heq]
    simp
    linarith
  have hg0 : (matrixInProof_31 (0 : 𝓞 L)).det = 1 := by simp [matrixInProof_31, Matrix.det_fin_two]
  have hMatrixIdentity_64 : (matrixInProof_31 (0 : 𝓞 L)).map p.1.ι = toZeroMatrix (((0 : AlgebraicClosureZMod p.1.P)) : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_31, toZeroMatrix]
  have hcon := (w.res p).toFLeSubmonoidEnd_3 D.cur.D.saturatedFiltration hg0 hMatrixIdentity_64 hy hq
  rw [_root_.smul_zero] at hyc
  set a : ℝ≥0 := (D.cur.k : ℝ≥0) * D.divisorsImage.matrixInProof_19.toNNReal with mvPowerSeriesSlice
  have ha0 : a ≠ 0 := by
    rw [mvPowerSeriesSlice]; refine mul_ne_zero ?_ ?_
    · have : (0 : ℝ) < D.cur.k := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this.ne'
    · exact (Real.toNNReal_pos.2 hMatrixNonneg_3).ne'
  have haR : (a : ℝ) = D.cur.k * D.divisorsImage.matrixInProof_19 := by
    rw [mvPowerSeriesSlice, NNReal.coe_mul, Real.coe_toNNReal _ hMatrixNonneg_3.le]; simp
  set s : OnePoint (AlgebraicClosureZMod p.1.P) := D.mvPolynomialEqAeval w₀ with hs_defImpl
  have hSLeUniv : ((w.res p).submonoidEndHaveIPrime D.cur.D.saturatedFiltration).ringHomBound s = a • D.submonoidEndRes.ringHomBound s := by
    rw [NeZeroAlgebraicNumbersCurData.submonoidEndRes, (w.res p).resIdentity_19, ← mvPowerSeriesSlice, smul_inv_smul₀ ha0, (w.res p).resIdentity_23]
  have valuationAlgebraMap_5 := D.distBound_32 (D.ul w₀) (D.off w₀) ?hh w₀ rfl V₀ locInl hpr x hx
  case hh =>
    have h1 := D.normLeHeight w₀
    have h0 : 0 ≤ NumberField.house ((D.ul w₀ : 𝓞 L) : L) := NumberField.house_nonneg _
    have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
    have hle : 1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 62 * 2 ≤ sc.T ^ 63 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hLogIdentity_14 : 1 ≤ sc.T ^ 62 := one_le_pow₀ coefficientNormInProof
      linarith
    calc Real.log (1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L)) ≤ Real.log (sc.T ^ 63) :=
          Real.log_le_log (by linarith) hle
      _ = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * (sc.T - 1) := by linarith [Real.log_le_sub_one_of_pos hT0Impl]
      _ ≤ sc.T ^ 2 := by nlinarith
  set repEqZero : (w.A.res p.1.P).M.F := D.repEqZero D.divisorsImage.X with modelInProof_49
  have hHLeAdd : H D.divisorsImage.X ≤ sc.T := by
    rw [hXLeExp.H, w.cardIdentity_3, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.divisorsImage.hAlgebraicNumbersLeCard.2]
  have hDerivIdentity : radius repEqZero ≤ √sc.T := by
    have h2 : radius repEqZero ^ 2 = H D.divisorsImage.X := radius_sq_entropyFiltration_eq_entropy hLocIdentity_16
    rw [← Real.sqrt_sq (RadialMetricAction.valueNonneg repEqZero)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact hHLeAdd)
  have hred : D.hi.toNNReal • repEqZero = (w.res p).resInProof (D.hi.toNNReal • entropyFiltration w.W D.divisorsImage.X) := by
    rw [(w.res p).resIdentity]
    have := resIdentity_4 w.toSubmoduleMaskElimMaskData p hLocIdentity_16
    simp only [SubmoduleMaskElimMaskData.resInProof] at this
    rw [this]
  have hdy : dist ((w.res p).resInProof y) (D.hi.toNNReal • repEqZero) ≤ 3 := by
    rw [hred]; exact le_trans ((w.res p).distBound_9 _ _) distInProof_13
  set hSubmoduleMatrixEqPos := D.submonoidEndRes.ringHomBound s with hFromSpecIdentity
  have hMatrixEqBy_11 : conePairing hSubmoduleMatrixEqPos repEqZero ≤ realInProof_3 + √sc.T * D.curInProof := by
    have e1 := RadialMetricAction.matrixLeDist repEqZero hSubmoduleMatrixEqPos (w.resInProof p x)
    have e2 : radius repEqZero * dist hSubmoduleMatrixEqPos (w.resInProof p x) ≤ √sc.T * D.curInProof :=
      mul_le_mul hDerivIdentity valuationAlgebraMap_5 dist_nonneg (Real.sqrt_nonneg _)
    rw [RadialMetricAction.matrixIdentity hSubmoduleMatrixEqPos repEqZero]
    rw [RadialMetricAction.matrixIdentity] at hθ
    linarith
  set hh := (w.res p).submonoidEndHaveIPrime D.cur.D.saturatedFiltration with permInProof_12
  have hw : conePairing (hh.ringHomBound s) ((w.res p).resInProof y) ≤
      D.hi * (a * (realInProof_3 + √sc.T * D.curInProof)) + 3 * radius hh := by
    have e1 := RadialMetricAction.matrixLeDist (hh.ringHomBound s) ((w.res p).resInProof y) (D.hi.toNNReal • repEqZero)
    have e2 : radius (hh.ringHomBound s) * dist ((w.res p).resInProof y) (D.hi.toNNReal • repEqZero) ≤ radius hh * 3 := by
      rw [BinaryForms.submonoidEnd.matrixIdentityMatrixEq]; exact mul_le_mul_of_nonneg_left hdy (RadialMetricAction.valueNonneg _)
    have e3Impl : conePairing (hh.ringHomBound s) (D.hi.toNNReal • repEqZero) = D.hi * (a * conePairing hSubmoduleMatrixEqPos repEqZero) := by
      rw [RadialMetricAction.matrixIdentity_2, hSLeUniv, RadialMetricAction.matrixIdentity_4, Real.coe_toNNReal _ hHiNonneg]
    have e4 : D.hi * (a * conePairing hSubmoduleMatrixEqPos repEqZero) ≤ D.hi * (a * (realInProof_3 + √sc.T * D.curInProof)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMatrixEqBy_11 a.2) hHiNonneg
    linarith
  have h0 : D.cur.D.saturatedFiltration.ringHomEqSupport - 3 * D.cur.err ≤
      submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) ((1 : ℝ≥0) • (w.res p).resInProof y) hh +
        (w.res p).ValuationLamCondition D.cur.D.saturatedFiltration ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) q := by
    rw [one_smul]
    have torsionPoints := D.cur.curBound
    have hk0Impl : (0 : ℝ) ≤ D.cur.k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hMatrixBound hk0Impl
    linarith
  have hNeInProof : ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have torsionPoints : hh.ringHomEqSupport + ((w.res p).ValuationLamCondition D.cur.D.saturatedFiltration ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) q +
      (w.res p).ValuationLamCondition D.cur.D.saturatedFiltration OnePoint.infty q) ≤ D.cur.D.saturatedFiltration.ringHomEqSupport + 3 * D.cur.err := by
    have hb := (w.res p).sumBound_42 D.cur.D.saturatedFiltration {((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair hNeInProof] at hb
    linarith [D.cur.valueNonneg_13]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hmainImpl := ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.addBound_227 (K := AlgebraicClosureZMod p.1.P) (p.1.P : ℕ) s 1 (hb := hh) ((w.res p).haveIPrimeNNRealLe _).1
    h0 hw torsionPoints le_rfl
  have hH : 3 * radius hh ≤ D.cur.err := by
    rw [permInProof_12, (w.res p).submonoidEndOnePointEq D.cur.D.saturatedFiltration (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.cardBound_7
  have hfin := powBoundInProof_289 hT filterInProof_54 (a := D.cur.k * D.divisorsImage.matrixInProof_19) (mul_le_mul hk isCoprimeAlgebraMap_2 filterInProof_54.le (Nat.cast_nonneg _))
    D.lamBound_5 hθ₀ D.cur.valueNonneg_13 D.cur.logLeMax hH
  rw [haR] at hmainImpl
  simp only [NeZeroAlgebraicNumbersCurData.curInProof, NNReal.coe_one, one_mul] at hmainImpl
  unfold NeZeroAlgebraicNumbersCurData.hyyHy
  linarith [hmainImpl, hfin]

theorem hyyHyLeSubmonoidEnd {hyyHy : ℝ}
    (hOr : ∀ q, 2 * matrixInProof_92 sc g ≤ q → (w.res p).ValuationLamCondition D.cur.D.saturatedFiltration OnePoint.infty q ≤ hyyHy)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.rangeIoiDivisorsImage - D.o - hyyHy / (D.cur.k * D.divisorsImage.matrixInProof_19) ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (t • D.repEqZero D.Y) D.submonoidEndRes :=
  ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.LoLeZpowOfNatTheory.curLeSubmonoidEnd D hOr t ht

theorem distLeHyyHy {hyyHy : ℝ}
    (hOr : ∀ q, 2 * matrixInProof_92 sc g ≤ q → (w.res p).ValuationLamCondition D.cur.D.saturatedFiltration OnePoint.infty q ≤ hyyHy) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc (D.divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.divisorsImage.τ) (some (.inr ()), D.divisorsImage.τ))
      D.divisorsImage.V x) :
    dist (D.submonoidEndRes.ringHomBound OnePoint.infty) (w.resInProof p x) ≤ D.curInProof + √(2 * hyyHy / D.cur.k) / D.divisorsImage.matrixInProof_19 :=
  ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.SqrtDivDecEqTheory.distLeCur D hOr x hx

theorem resLeSubmonoidEnd {hyyHy : ℝ}
    (hOr : ∀ q, 2 * matrixInProof_92 sc g ≤ q → (w.res p).ValuationLamCondition D.cur.D.saturatedFiltration OnePoint.infty q ≤ hyyHy) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc (D.divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.divisorsImage.τ) (some (.inr ()), D.divisorsImage.τ))
      D.divisorsImage.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.divisorsImage.matrixInProof_19) :
    t * radius (w.resInProof p x) ^ 2 - t * (radius (w.resInProof p x) + 1) * sc.T ^ (-8 : ℤ) - t * hyyHy / (D.cur.k * D.divisorsImage.matrixInProof_19 ^ 2) ≤
      submonoidEnd.isIntegralToSubring OnePoint.infty (t • w.resInProof p x) D.submonoidEndRes :=
  ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.AbsDistSubLeDecEqTheory.polynomialIdentityLeSubmonoidEnd_2 D hOr x hx t ht

end NeZeroAlgebraicNumbersCurData

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
