module
public import P.GaloisPrimeEstimates.BumpProfiles.IterateOneLeIffNeZero
public import P.GaloisPrimeEstimates.TowerConstants.Restrict

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace MvPolynomialReflMoveIntegerCases
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem primesGt_4 {ω : TotalDegreeRegularCondition} {S l : ℝ} (hS : 1 ≤ S) (hLogLeS : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : MeasurableIccCondition l e) :
    MeasurableConditionCardCondition ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => e (μ / l)) := by
  obtain ⟨hm, h1, -, -⟩ := he
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm1 => ?_⟩, fun _ m μ => ?_⟩, ?_⟩
  · unfold digitsInProof
    dsimp only
    split_ifs
    · exact hm.comp (measurable_id.div_const l)
    · exact measurable_const
  · unfold digitsInProof
    dsimp only
    split_ifs
    · exact h1 _
    · exact zero_le_one
  · unfold digitsInProof
    simp
  · unfold digitsInProof
    dsimp only
    rw [if_neg (by omega)]
  · unfold digitsInProof
    dsimp only
    split_ifs
    · exact le_trans (by exact_mod_cast h1 _) hS
    · simp only [Pi.zero_apply, NNReal.coe_zero]; linarith
  · exact ⟨by simpa using hS, fun P hP => by simpa using hLogLeS P hP⟩

theorem errHq {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G l : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G)
    (hLogLeS : ∀ P ∈ ω.S, Real.log P ≤ S) : NeZeroErrCondition w ω S G l := by
  intro e q q' _ _ B err he hq hq' hqqImpl hB hErrBound h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h' := PairMemDomUpperData.SrcCompatAevalIffTgtData.restrictImpl_2 hreg (primesGt_4 hS1 hLogLeS he) (by simp; linarith [hreg.1]) hq hq' (fun _ => hqqImpl) hB hErrBound h
  refine monoInProof w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end MvPolynomialReflMoveIntegerCases
end ZeroFreeHalfPlane
