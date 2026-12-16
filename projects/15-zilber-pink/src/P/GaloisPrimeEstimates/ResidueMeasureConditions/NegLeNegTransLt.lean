module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.negLeNegTransLt (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} (hω : w.subalgebraInProof ω) {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε τ' h : ℝ} (J : w.NeZeroSubmoduleZModDigitsData ω β q n a R B e τ ε) (ha : MeasurableCondition n a)
    (ha1Impl : ∀ m μ, a m μ ≤ 1) (hτ : τ ≤ τ') (hτ' : 2 * τ' ≤ 1) (hq : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n / q ≤ τ)
    (hh : ∀ P ∈ ω.S, n * Real.log P ≤ h) :
    ∃ J' : w.NeZeroSubmoduleZModDigitsData ω β q n a R B (e + 4 * toFunToLex (2 * τ') h) τ' ε, J'.Y = J.Y := by
  have hκ : ∀ t s, 0 ≤ toFunToLex t s := fun _ _ => Real.sqrt_nonneg _
  refine ⟨⟨J.Y, J.eqv, J.topInProof_2, J.fix,
    fun X hX => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w (J.approx X hX) le_rfl le_rfl
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hκ (2 * τ') h))),
    fun X hX => ?_⟩, rfl⟩
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (J.names X hX) le_rfl ?_
  intro P hP hJImpl E hE
  have inlInProof_57 : 0 ≤ τ := le_trans (by positivity) (hq P hP)
  obtain ⟨E₀, distInProof_12⟩ := zModLePow w (hω hP) (n := n) (β := β) hX
  have markedIdealWithBoundarySame_5 : w.DigitsCondition P n τ E₀ (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) := distInProof_12.mono (by push_cast; exact hq P hP)
  have hNeInProof : eventProbability (fun o => E o ≠ E₀ o) ≤ 2 * τ' := by linarith [hE.integralBoundEqZero markedIdealWithBoundarySame_5]
  have hU : ∀ F : MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal F → IsUniformLocal fun o (_ : Unit) => F o := fun F hF => by
    have h' := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hF (Equiv.funUnique Unit (ZMod ((P : ℕ) ^ n))).symm
    convert h' using 1
    funext o u
    simp
  have hd := w.derivationInProof.distLeCard P (a := fun _ => a) (fun _ => ha) (ϱ := 1) (fun _ m μ => by exact_mod_cast ha1Impl m μ)
    (E := fun _ => E) (E' := fun _ => E₀) (hU E hE.valuationIdentity_2) (hU E₀ distInProof_12.valuationIdentity_2) (by linarith) hτ' (fun _ => hNeInProof)
  have mkRep : ∀ F : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.derivationInProof.lNeCard P n (fun _ => a) F = w.derivationInProof.coneImpl P n a (F ()) := by
    intro F
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard, Finset.univ_unique]
    exact spanIdentity_8 _ _
  rw [mkRep, mkRep] at hd
  have hk : toFunToLex (2 * τ') (n * Real.log P) ≤ toFunToLex (2 * τ') h := by
    unfold toFunToLex
    gcongr
    · linarith
    · exact hh P hP
  calc dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P n a E)
      ≤ dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P n a E₀) + dist (w.derivationInProof.coneImpl P n a E₀) (w.derivationInProof.coneImpl P n a E) :=
        dist_triangle _ _ _
    _ ≤ e + 4 * toFunToLex (2 * τ') h := by
      rw [dist_comm (w.derivationInProof.coneImpl P n a E₀)]
      have := hJImpl E₀ markedIdealWithBoundarySame_5
      simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hd
      linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
