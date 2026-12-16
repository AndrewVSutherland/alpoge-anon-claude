module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.ResidueInvariance.DivisorsImageIdentity
public import P.GaloisReductionEstimates.ResidueInvariance.AMemT
public import P.GaloisReductionEstimates.FiltrationReduction.MulLeSubmonoidEnd
public import P.GaloisReductionEstimates.FiltrationReduction.TopEqRes
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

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
  have differentiableOnEqExp := LoCurTheory.logLePow_21 hT (NumberField.house_nonneg _) (D.normLeHeight v)
  have hκ : eventProbability (fun o => (fun z : expIdentity w.D N × carrierInProof_13 => lieLeNorm (w.linearIndependentMemSubmodule 1) z.1) (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o) ≠
      D.divisorsImage.V none o + D.ul v * D.divisorsImage.V (some (.inr D.divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ := PowAbsReprSumSelfTheory_3.aMemT D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      IsDeterminedBy (D.divisorsImage.U γ) fun o => (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.divisorsImage.inlInProof_10 a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, distInProof_13, hyc⟩ := D.cur.hLogLePow_2 (D.ul v) (D.off v) differentiableOnEqExp D.lo hOneLeLo hLogEqBy_2 (expIdentity w.D N × carrierInProof_13) hcard
    _ hZu (fun z => lieLeNorm (w.linearIndependentMemSubmodule 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [IntegrableOnIocInlApplyTheory_2.divisorsImageIdentity_2 D] at hyc
  have hg₀ : (matrixInProof_31 (D.divisorsImage.τ • D.ul v)).det = 1 := by simp [matrixInProof_31, Matrix.det_fin_two_of]
  have hgx : (matrixInProof_31 (D.divisorsImage.τ • D.ul v)).map p.1.ι = toZeroMatrix (D.mvPolynomialEqAeval v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_31, toZeroMatrix, NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval]
  exact LoCurTheory.mulLeSubmonoidEnd_3 D (D.mvPolynomialEqAeval v) _ hg₀ hgx _ hZu.1 D.gMemIdeal y hyI distInProof_13 hyc (D.ord v _) t ht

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
  have differentiableOnEqExp := LoCurTheory.logLePow_21 hT (NumberField.house_nonneg _) (D.normLeHeight D.c₀)
  have hκ : eventProbability (fun o => (fun z : expIdentity w.D N => lieLeNorm (w.linearIndependentMemSubmodule 1) z) (D.divisorsImage.X o) ≠
      D.divisorsImage.V none o + D.ul D.c₀ * D.divisorsImage.V (some (.inr D.divisorsImage.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun o h => h (by simp [D.hValueEqZero, NeZeroAlgebraicNumbersNoneData.V, PairMemDomUpperData.submoduleInProof_5]))]
    positivity
  obtain ⟨y, hyI, distInProof_13, hyc⟩ := D.cur.hLogLePow_2 (D.ul D.c₀) (D.off D.c₀) differentiableOnEqExp D.lo hOneLeLo hLogEqBy_2 (expIdentity w.D N) hcard
    D.divisorsImage.X hX (fun z => lieLeNorm (w.linearIndependentMemSubmodule 1) z) hκ ∅ (by simp) (by simp)
  rw [IntegrableOnIocInlApplyTheory_2.divisorsImageIdentity D] at hyc
  have hptImpl : D.mvPolynomialEqAeval D.c₀ = ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := by simp [NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval, D.hValueEqZero]
  have hg₀ : (matrixInProof_31 (D.divisorsImage.τ • D.ul D.c₀)).det = 1 := by simp [matrixInProof_31, Matrix.det_fin_two_of]
  have hgx : (matrixInProof_31 (D.divisorsImage.τ • D.ul D.c₀)).map p.1.ι = toZeroMatrix ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := by
    rw [← hptImpl]; ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_31, toZeroMatrix, NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval]
  have hOr : S.res.ValuationLamCondition D.cur.D.saturatedFiltration (D.mvPolynomialEqAeval D.c₀) (2 * matrixInProof_92 sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [hptImpl] at hOr
  exact LoCurTheory.mulLeSubmonoidEnd_3 D _ _ hg₀ hgx D.divisorsImage.X hX.1 D.rangeIoiDivisorsImage y hyI distInProof_13 hyc hOr t ht

end NeZeroAlgebraicNumbersCurData

end ArtinLSeries.ResidueInvariance
