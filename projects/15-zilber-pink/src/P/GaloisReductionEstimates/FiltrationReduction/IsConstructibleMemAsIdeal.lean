module
public import P.GaloisReductionEstimates.FiltrationReduction.CurRes2
public import P.GaloisReductionEstimates.FiltrationReduction.AMemT
public import P.GaloisReductionEstimates.FiltrationReduction.DivisorsImageIdentity
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.FiltrationReduction.TopEqRes
public import P.GaloisReductionEstimates.FiltrationReduction.MonotoneGt
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.MatrixBound
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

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

namespace DataImpl

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (D : DataImpl w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

theorem logLePow_21 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ coefficientNormInProof
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hT0Impl
  push_cast at h3
  nlinarith

theorem mulLeSubmonoidEnd_3 (x : OnePoint (AlgebraicClosureZMod p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = toZeroMatrix x) {Γ : Type} (Z : MixedSampleSpace → Γ) (hZImpl : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : IsIntegerStepWithin y (matrixInProof_92 sc g)) (hdy : dist y (D.lo.toNNReal • entropyFiltration w.W Z) ≤ 3)
    (hSphereMembership : D.cur.k * (D.lo * D.divisorsImage.matrixInProof_19 * m) - 2 * D.cur.err ≤
      D.cur.D.saturatedFiltration.matrixLimUnder (toF g₀) y (matrixInProof_92 sc g))
    (hOr : (w.res p).ValuationLamCondition D.cur.D.saturatedFiltration x (2 * matrixInProof_92 sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ submonoidEnd.isIntegralToSubring x (t • D.repEqZero Z) D.submonoidEndRes := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hPowLeC
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hAddBound_15 : 1 ≤ g.β := by
    obtain ⟨-, -, hPowBound_72, -⟩ := D.logBound.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hPowBound_72
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have isCoprimeAlgebraMap_2 : g.β ≤ D.divisorsImage.matrixInProof_19 := D.divisorsImage.hMatrixBound_3
  have hMatrixNonneg_3 : 0 < D.divisorsImage.matrixInProof_19 := by linarith
  have hOneLeLo : 1 ≤ D.lo := hAddBound_15.trans D.mulBoundInProof_2
  have hLoNonneg_2 : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.repEqZero Z) ((w.res p).resInProof y) ≤ 3 := by
    have hF : D.repEqZero Z = (w.res p).resInProof (entropyFiltration w.W Z) := (resIdentity_4 w.toSubmoduleMaskElimMaskData p hZImpl).symm
    rw [hF, ← DepSubalgebraEndDegreeDepData.resIdentity]
    exact ((w.res p).distBound_9 _ _).trans (by rw [dist_comm]; exact hdy)
  have elimNode := DepSubalgebraEndDegreeDepData.toFLeSubmonoidEnd_2 (Z := w.res p) D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal hg₀ hgx hy hw
    (le_refl (2 * matrixInProof_92 sc g)) hOr
  have hAddBound_20 : 6 * radius ((w.res p).submonoidEndHaveIPrime D.cur.D.saturatedFiltration) ≤ 2 * D.cur.err := by
    rw [(w.res p).submonoidEndOnePointEq D.cur.D.saturatedFiltration (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.cardBound_7]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) hMatrixNonneg_3
  have hErrBound : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
    have hOrderBound : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have filterInProof_54 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← hOrderBound]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [DataImpl.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h3 := D.cur.logLeMax
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have h6Impl : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have hMatrixLePow_2 : ((D.divisorsImage.matrixInProof_19.toNNReal : ℝ≥0) : ℝ) = D.divisorsImage.matrixInProof_19 := Real.coe_toNNReal _ hMatrixNonneg_3.le
  have hScIdentity_5 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ hLoNonneg_2.le
  have hmainImpl : D.lo * m - D.o ≤ submonoidEnd.isIntegralToSubring x (D.lo.toNNReal • D.repEqZero Z) D.submonoidEndRes := by
    refine le_trans ?_ elimNode
    rw [hMatrixLePow_2, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.divisorsImage.matrixInProof_19) = D.cur.k * (D.lo * D.divisorsImage.matrixInProof_19 * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with loToNNReal
  have hLoEqNNReal : 0 < lo' := by rw [← NNReal.coe_pos, hScIdentity_5]; exact hLoNonneg_2
  set s : ℝ≥0 := t / lo' with hsdef
  have hs1 : s ≤ 1 := by
    rw [hsdef, div_le_one hLoEqNNReal, ← NNReal.coe_le_coe, hScIdentity_5]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ hLoEqNNReal.ne'
  have hcc := BinaryForms.submonoidEnd.leOfTendstoOfTendstoConstMul D.submonoidEndRes x 0 (lo' • D.repEqZero Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [RadialMetricAction.ZeroSmulMetricSpaceTheory.zeroSmulOneSmulEq _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [BinaryForms.submonoidEnd.valueEqZero_29] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← hScIdentity_5, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [DataImpl.o]; have := g.hValuePos; positivity
  have hm := mul_le_mul_of_nonneg_left hmainImpl hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have e3Impl : s * D.o ≤ D.o := mul_le_of_le_one_left hE hs1'
  have e4 : (1 - (s : ℝ)) * 0 + s * submonoidEnd.isIntegralToSubring x (lo' • D.repEqZero Z) D.submonoidEndRes = s * submonoidEnd.isIntegralToSubring x (lo' • D.repEqZero Z) D.submonoidEndRes := by ring
  rw [e4] at hcc
  linarith

theorem mulLeSubmonoidEnd_2 (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.gMemIdeal - D.o ≤ submonoidEnd.isIntegralToSubring (D.mvPolynomialEqAeval v) (t • D.repEqZero fun o => (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o)) D.submonoidEndRes := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hPowLeC
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hAddBound_15 : 1 ≤ g.β := by
    obtain ⟨-, -, hPowBound_72, -⟩ := D.logBound.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hPowBound_72
  have hOneLeLo : 1 ≤ D.lo := hAddBound_15.trans D.mulBoundInProof_2
  have hLogEqBy_2 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.lamBound_5
  have hPullEqCover : IsDeterminedBy (w.submoduleInProof_5 1 (D.divisorsImage.U (.inr D.divisorsImage.j))) D.divisorsImage.T₁ := fun o o' h => by
    simp only [PairMemDomUpperData.submoduleInProof_5]; rw [D.divisorsImage.inrInProof_3 D.divisorsImage.j o o' h]
  obtain ⟨hUniformPointsDivisorsImage, _, _, uniformPoints_4⟩ := InrApplyIntegrableOnIocTheory.topEqRes w p D.divisorsImage.X D.divisorsImage.T₀ D.divisorsImage.T₁ D.divisorsImage.valuationIdentity_2 D.divisorsImage.hAlgebraicNumbersLeCard.2
    D.divisorsImage.hCardLeExp D.divisorsImage.hCardLeExp_2 (w.submoduleInProof_5 1 (D.divisorsImage.U (.inr D.divisorsImage.j))) hPullEqCover
  have hZu : IsUniformLocal (fun o => (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o)) := (uniformPoints_4 (D.ul v)).1
  have hcard : (Fintype.card (expIdentity w.D N × carrierInProof_13) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hNdImpl : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos inlInr _), Real.log_pow]
      exact Real.exp_le_exp.2 D.divisorsImage.hAlgebraicNumbersLeCard.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul hNdImpl D.divisorsImage.hCardLeExp (by positivity) (Real.exp_pos _).le
  have differentiableOnEqExp := logLePow_21 hT (NumberField.house_nonneg _) (D.normLeHeight v)
  have hκ : eventProbability (fun o => (fun z : expIdentity w.D N × carrierInProof_13 => lieLeNorm (w.linearIndependentMemSubmodule 1) z.1) (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o) ≠
      D.divisorsImage.V none o + D.ul v * D.divisorsImage.V (some (.inr D.divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ := PowAbsReprSumSelfTheory_2.aMemT D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      IsDeterminedBy (D.divisorsImage.U γ) fun o => (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.divisorsImage.inlInProof_10 a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, distInProof_13, hyc⟩ := D.cur.hLogLePow_2 (D.ul v) (D.off v) differentiableOnEqExp D.lo hOneLeLo hLogEqBy_2 (expIdentity w.D N × carrierInProof_13) hcard
    _ hZu (fun z => lieLeNorm (w.linearIndependentMemSubmodule 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [IntegrableOnIocInlApplyTheory.divisorsImageIdentity_2 D] at hyc
  have hg₀ : (matrixInProof_31 (D.divisorsImage.τ • D.ul v)).det = 1 := by simp [matrixInProof_31, Matrix.det_fin_two_of]
  have hgx : (matrixInProof_31 (D.divisorsImage.τ • D.ul v)).map p.1.ι = toZeroMatrix (D.mvPolynomialEqAeval v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_31, toZeroMatrix, DataImpl.mvPolynomialEqAeval]
  exact D.mulLeSubmonoidEnd_3 (D.mvPolynomialEqAeval v) _ hg₀ hgx _ hZu.1 D.gMemIdeal y hyI distInProof_13 hyc (D.ord v _) t ht

theorem isConstructibleMemAsIdeal (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.rangeIoiDivisorsImage - D.o ≤ submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (t • D.repEqZero D.divisorsImage.X) D.submonoidEndRes := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hPowLeC
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hAddBound_15 : 1 ≤ g.β := by
    obtain ⟨-, -, hPowBound_72, -⟩ := D.logBound.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hPowBound_72
  have hOneLeLo : 1 ≤ D.lo := hAddBound_15.trans D.mulBoundInProof_2
  have hLogEqBy_2 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.lamBound_5
  obtain ⟨hX, -, -⟩ := indepIff.1 D.divisorsImage.valuationIdentity_2
  have hcard : (Fintype.card (expIdentity w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hNdImpl : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos inlInr _), Real.log_pow]
      exact Real.exp_le_exp.2 D.divisorsImage.hAlgebraicNumbersLeCard.2
    exact hNdImpl.trans (Real.exp_le_exp.2 (by linarith))
  have differentiableOnEqExp := logLePow_21 hT (NumberField.house_nonneg _) (D.normLeHeight D.c₀)
  have hκ : eventProbability (fun o => (fun z : expIdentity w.D N => lieLeNorm (w.linearIndependentMemSubmodule 1) z) (D.divisorsImage.X o) ≠
      D.divisorsImage.V none o + D.ul D.c₀ * D.divisorsImage.V (some (.inr D.divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun o h => h (by simp [D.hValueEqZero, NeZeroAlgebraicNumbersNoneData.V, PairMemDomUpperData.submoduleInProof_5]))]
    positivity
  obtain ⟨y, hyI, distInProof_13, hyc⟩ := D.cur.hLogLePow_2 (D.ul D.c₀) (D.off D.c₀) differentiableOnEqExp D.lo hOneLeLo hLogEqBy_2 (expIdentity w.D N) hcard
    D.divisorsImage.X hX (fun z => lieLeNorm (w.linearIndependentMemSubmodule 1) z) hκ ∅ (by simp) (by simp)
  rw [IntegrableOnIocInlApplyTheory.divisorsImageIdentity D] at hyc
  have hptImpl : D.mvPolynomialEqAeval D.c₀ = ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := by simp [DataImpl.mvPolynomialEqAeval, D.hValueEqZero]
  have hg₀ : (matrixInProof_31 (D.divisorsImage.τ • D.ul D.c₀)).det = 1 := by simp [matrixInProof_31, Matrix.det_fin_two_of]
  have hgx : (matrixInProof_31 (D.divisorsImage.τ • D.ul D.c₀)).map p.1.ι = toZeroMatrix ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    rw [← hptImpl]; ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_31, toZeroMatrix, DataImpl.mvPolynomialEqAeval]
  have hOr : (w.res p).ValuationLamCondition D.cur.D.saturatedFiltration (D.mvPolynomialEqAeval D.c₀) (2 * matrixInProof_92 sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [hptImpl] at hOr
  exact D.mulLeSubmonoidEnd_3 _ _ hg₀ hgx D.divisorsImage.X hX.1 D.rangeIoiDivisorsImage y hyI distInProof_13 hyc hOr t ht

end DataImpl

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CurToNNRealTheory
