module

public import P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
public import P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd
import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import P.Framework.GaussianModels.StepRankIntegrals.YIdentity
import P.Framework.GaussianModels.StepRankIntegrals.IntegralLeReal

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.SkelGaussSumVertexParData
open RadialMetricAction
universe u

theorem measureEqGaussianReal (p q r : ℝ) :
    (measureInProof_5 p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  rw [measureInProof_5, Measure.map_map measurable_fst (by fun_prop),
    show (Prod.fst ∘ fun z : ℝ × ℝ => (p * z.1, q * z.1 + r * z.2)) = (fun z => p * z) ∘ Prod.fst
      from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem maxIdentity_56 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} (hm : M.mass = 1) (y : M.F)
    {y' : M.F} (h0 : y'.firstMoment = 0) (ϑ : ℝ) :
    jd (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y)
      (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ L2Filtration.jointRankMeasure y y' := by
  have hX : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (L2Filtration.jointRankMeasure y y') :=
    (L2Filtration.integrableGt_2 y y').sub (L2Filtration.integrableGtMeasure_2 y y')
  have pt : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) = fun p => p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 :=
    by
    funext p; rw [max_def, max_def]; split_ifs <;> linarith
  rw [maxIdentity_9 hm, pt, integral_add (f := fun p : ℝ × ℝ => p.2 + ϑ)
    ((L2Filtration.integrableGtMeasure_2 y y').add (integrable_const ϑ))
    (IntegrableConstIsFiniteMeasureTheory.integrableGtVolume hX ϑ), integral_add (L2Filtration.integrableGtMeasure_2 y y') (integrable_const ϑ),
    ← L2Filtration.measureIdentity_6 y y', h0, integral_const, L2Filtration.measureIdentity_5, FiniteMassSubmoduleSystem.matrixEqRange, hm]
  simp

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K}
  {Q : PartitionPath N → Prop} {F : PartitionPath N → M.F} (h : HasGaussianChainLaw Q F) {I : Finset N} {x x' : PartitionPath N}
include h

theorem measureIdentity_37 (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    ∃ q r, L2Filtration.jointRankMeasure (F x) (F x') = measureInProof_5 x.norm q r ∧
      PartitionPath.entropyProfileDist I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have hA := hc.1.normEqValuationBound
  obtain ⟨-, h2, h3⟩ := CongrDistLimUnderTheory.powIdentity_56 (hA ▸ sq_nonneg _)
    (hc.2.1.normEqValuationBound ▸ sq_nonneg _) (PartitionPath.valuationBoundBound_3 hc.1 hc.2.1)
  rw [← hA, Real.sqrt_sq (PartitionPath.normNonneg x)] at h2 h3
  refine ⟨_, _, L2Filtration.measureIdentity _ _ fun a b =>
    (realIdentity_2 _ _ _ a b).trans (h I x x' hx hx' hc _ _ _ hA h2 h3 a b).symm, ?_⟩
  linear_combination PartitionPath.valuationBoundIdentity_2 hc.1 hc.2.1 + 2 * h2 - hA - h3

theorem distIdentity_11 (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    dist (F x) (F x') = PartitionPath.entropyProfileDist I x x' := by
  obtain ⟨q, r, hl, hd⟩ := measureIdentity_37 h hx hx' hc
  rw [← sq_eq_sq₀ dist_nonneg (show 0 ≤ PartitionPath.entropyProfileDist I x x' from Real.sqrt_nonneg _), L2Filtration.dist_sq_eq_integral_sq_sub,
    hl, integralEqPow, hd]

theorem gaussianRealIdentity_7 (hx : Q x) (hI : x.IsFiltrationOn I) :
    (F x).rankMeasure = (gaussianReal 0 1).map fun z => x.norm * z := by
  have hc := hI.evalIff_13 one_pos one_pos
  rw [PartitionPath.evalIffEqX] at hc
  obtain ⟨q, r, hl, -⟩ := measureIdentity_37 h hx hx hc
  rw [L2Filtration.rankMeasure, hl, measureEqGaussianReal]

theorem addEqRange (hx : Q x) (hI : x.IsFiltrationOn I) : (F x).firstMoment = 0 := by
  rw [L2Filtration.firstMoment, gaussianRealIdentity_7 h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem addMonoidAlgebraEqSupport (hx : Q x) (hI : x.IsFiltrationOn I) : radius (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using
      variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [← sq_eq_sq₀ (valueNonneg _) (PartitionPath.normNonneg x), L2Filtration.powEqIntegral, gaussianRealIdentity_7 h hx hI,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem stepEqNorm (hx : Q x) (hI : x.IsFiltrationOn I) (b : ℝ) :
    FiniteMassSubmoduleSystem.rank ((F x).step b) = gaussianRealReal x.norm b := by
  rw [← FiniteMassSubmoduleSystem.subCardEq, ← L2Filtration.rankMeasure_Ici_eq_val_step, gaussianRealIdentity_7 h hx hI, SubmoduleZModCondition_7.gaussianRealIdentity_3]

theorem valueEqZero_25 (h₀ : Q PartitionPath.zero) : F PartitionPath.zero = 0 := by
  exact iffDistEqZeroDistIdentity.1 ((addMonoidAlgebraEqSupport h h₀ (PartitionPath.aevalIff_6 (I := ∅))).trans PartitionPath.aevalIffEqZero)

theorem lowIdentity (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    conePairing (F x) (F x') = PartitionPath.entropyProfilePairing I x x' := by
  rw [conePairing, addMonoidAlgebraEqSupport h hx hc.1, addMonoidAlgebraEqSupport h hx' hc.2.1, distIdentity_11 h hx hx' hc, PartitionPath.valuationBoundIdentity_2 hc.1 hc.2.1,
    hc.1.normEqValuationBound, hc.2.1.normEqValuationBound]
  ring

theorem evalIffEqScaleRoots (hQ : PlusAevalIffScaleMoveAddData Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) :
    F (x.dilate ξ) = ξ • F x := by
  obtain ⟨J, hJImpl⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hc := hJImpl.evalIff_13 pos one_pos
  have d := hJImpl.valuationBoundEqNorm_2 pos one_pos
  rw [PartitionPath.evalIffEqX] at hc d
  exact SubmoduleZModCondition_7.yIdentity_17
    (by rw [addMonoidAlgebraEqSupport h (hQ.scale hx pos) (hJImpl.evalIff pos), addMonoidAlgebraEqSupport h hx hJImpl,
      (hQ.plus hx).evalIffEqNorm pos])
    (by rw [distIdentity_11 h (hQ.scale hx pos) hx hc, d, addMonoidAlgebraEqSupport h hx hJImpl])

theorem valuationBoundIdentity_22 (hm : M.mass = 1) (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x')
    (ϑ : ℝ) :
    integratedColumnRank F (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ := by
  obtain ⟨q, r, hl, hd⟩ := measureIdentity_37 h hx hx' hc
  simp only [diteEqLeftOfFintypeGt, FilteredColumnSystem.twoColumnTest, apply_ite F]
  rw [maxIdentity_56 hm (F x) (addEqRange h hx' hc.2.1) ϑ, hl, maxIdentity_6 hd]

theorem boxValuationBoundEq {w y z : PartitionPath N} (hw : Q w) (hy : Q y) (hz : Q z)
    (wyImpl : PartitionPath.OnCommonChain I w y) (wz : PartitionPath.OnCommonChain I w z) (yz : PartitionPath.OnCommonChain I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.IsFiltrationOn I →
      PartitionPath.entropyProfilePairing I w u = ϱ * PartitionPath.entropyProfilePairing I z u + PartitionPath.entropyProfilePairing I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have subringInProof_25 := add w wyImpl.1
  rw [PartitionPath.valuationBoundIdentity_4 I z w, PartitionPath.valuationBoundIdentity_4 I y w] at subringInProof_25
  have box : radius ((ϱ • F z) ⊞₂ F y) ^ 2 = PartitionPath.entropyProfilePairing I w w := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_4, addMonoidAlgebraEqSupport h hz yz.2.1, addMonoidAlgebraEqSupport h hy yz.1,
      lowIdentity h hz hy yz.symm]
    linear_combination (ϱ : ℝ) ^ 2 * yz.2.1.normEqValuationBound + yz.1.normEqValuationBound - subringInProof_25 - ϱ * add z yz.2.1 -
      add y yz.1 - ϱ * PartitionPath.valuationBoundIdentity_4 I y z
  refine wIdentity (le_of_eq ((sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1
    (by rw [box, addMonoidAlgebraEqSupport h hw wyImpl.1, wyImpl.1.normEqValuationBound]))) (le_of_eq ?_)
  rw [box, matrixIdentity_2, lowIdentity h hw hz wz, lowIdentity h hw hy wyImpl]
  linear_combination subringInProof_25

end ArithmeticProofFramework.SkelGaussSumVertexParData
