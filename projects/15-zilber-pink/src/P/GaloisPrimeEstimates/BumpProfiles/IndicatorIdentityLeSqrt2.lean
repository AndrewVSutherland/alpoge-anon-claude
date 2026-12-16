module
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.BumpProfiles.IndicatorIdentityLeSqrt
public import P.GaloisPrimeEstimates.BumpProfiles.ConeIdentity
public import P.ResidueConePoints.ProfileLinks.SpanRangeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleConditionGt {w : PairMemDomUpperData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : MixedSampleSpace → 𝓞 L} (h : w.DigitsCondition P n τ E V) :
    w.SubmoduleCondition_2 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨ZeroFreeHalfPlane.singleSumEqSingleGt h.1, fun _ => h.2⟩

theorem elimGt_10 {w : PairMemDomUpperData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E E' : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V V' : MixedSampleSpace → 𝓞 L} (h : w.DigitsCondition P n τ E V) (h' : w.DigitsCondition P n τ E' V')
    (hp : IsUniformLocal (pairVariables E E')) :
    w.SubmoduleCondition_2 P n τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨ZeroFreeHalfPlane.elimGt_19 hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem PairMemDomUpperData.indicatorIdentityLeSqrt (w : PairMemDomUpperData L) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (measurableInProof_42 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : MixedSampleSpace → ZMod (P : ℕ)} (he : IsUniformLocal e) :
    radius (w.derivationInProof.indicatorIdentity P γ e) ≤ Real.sqrt (Real.log P) :=
  ZeroFreeHalfPlane.PairMemDomUpperData.indicatorIdentityLeSqrt w.derivationInProof P measurableInProof_42 hγ he

end ZeroFreeHalfPlane.Field.QuantitativeImpl
