module

public import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x : PartitionPath N}

private theorem valueNonneg_43 (I : Finset N) (Y : SamplePartition N) : 0 ≤ partitionEntropy I Y := by
  unfold partitionEntropy
  refine Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)
  exact_mod_cast Finset.dens_le_one

private theorem valueNonneg_53 (I : Finset N) (x : PartitionPath N) :
    0 ≤ PartitionPath.entropyProfilePairing I x x :=
  intervalIntegral.integral_nonneg (valueNonneg_43 I _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem leTotalImp (h : x.IsFiltrationOn I) : PartitionPath.OnCommonChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => sup_le_sup_right (h.mono st) _)
    fun existsSubalgebraIsAlgebraic => sup_le_sup_right (h.mono existsSubalgebraIsAlgebraic) _⟩

theorem valueEqZero_158 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {Q : PartitionPath N → Prop}
    {F : PartitionPath N → M.F}
    (h : HasGaussianChainLaw Q F) (hx : Q x) (hI : x.IsFiltrationOn I) : (F x).firstMoment = 0 := by
  set p := √(PartitionPath.entropyProfilePairing I x x)
  have hp : p ^ 2 = PartitionPath.entropyProfilePairing I x x := Real.sq_sqrt (valueNonneg_53 I x)
  have hc := h I x x hx hx (leTotalImp hI) p p 0 hp (by rw [← sq, hp]) (by simpa using hp)
  have hPowEqMatrix : (F x).rankMeasure = (gaussianReal 0 1).map (p * ·) := by
    refine L2Filtration.measureExtOfIciEq _ fun a => ?_
    have e := hc a a
    rw [inf_idem] at e
    have hs : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} =
        ((p * ·) ⁻¹' Set.Ici a) ×ˢ Set.univ := by
      ext; simp
    rw [FiniteMassSubmoduleSystem.subCardEq, e, bivariateGaussianTail, hs, measureReal_prod_prod,
      map_measureReal_apply (measurable_const_mul p) measurableSet_Ici]
    simp
  rw [L2Filtration.firstMoment, hPowEqMatrix, gaussianReal_map_const_mul, integral_id_gaussianReal, mul_zero]

end ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
