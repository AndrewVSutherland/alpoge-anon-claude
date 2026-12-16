module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisPrimeEstimates.BumpProfiles.ConeIdentity
public import P.ResidueConePoints.ProfileLinks.SpanRangeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction

variable {Γ : Type} [Fintype Γ]

theorem singleSumEqSingleGt {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : IsUniformLocal fun o (_ : Unit) => E o :=
  submoduleIndep h (Equiv.funUnique Unit Γ).symm

theorem elimGt_19 {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal fun o (α : Unit ⊕ Unit) => Sum.elim (fun _ => E) (fun _ => E') α o := by
  have := submoduleIndep h (((Equiv.funUnique Unit Γ).symm.prodCongr (Equiv.funUnique Unit Γ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit Unit Γ).symm)
  convert this using 1
  funext o α
  cases α <;> rfl

theorem submoduleConditionGt {m : ℕ} [NeZero m] {τ : ℝ} {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : ZModCondition_2 τ E V) :
    SubmoduleCondition_2 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨singleSumEqSingleGt h.1, fun _ => h.2⟩

theorem elimGt_10 {m : ℕ} [NeZero m] {τ : ℝ} {E E' : MixedSampleSpace → ZMod m} {V V' : MixedSampleSpace → ℤ} (h : ZModCondition_2 τ E V)
    (h' : ZModCondition_2 τ E' V') (hp : IsUniformLocal (pairVariables E E')) :
    SubmoduleCondition_2 τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨elimGt_19 hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem PairMemDomUpperData.indicatorIdentityLeSqrt (w : PairMemDomUpperData) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (measurableInProof_42 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : MixedSampleSpace → ZMod (P : ℕ)} (he : IsUniformLocal e) :
    radius (w.indicatorIdentity P γ e) ≤ Real.sqrt (Real.log P) := by
  have hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B := ⟨1, hγ⟩
  have hMulBound_31 : IsBoundedWeight (P : ℕ) (aevalEqRange P γ) := by
    have := Cone.MeasurableConstEqvTheory.indicatorMeasurableSetIoo (p := (P : ℕ)) (measurableCondition measurableInProof_42 hb) 0
    simpa [digitsInProof] using this
  have hCutEqMin : ∀ μ, (aevalEqRange P γ μ : ℝ) ≤ 1 := by
    intro μ
    unfold aevalEqRange
    by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ)
    · rw [Set.indicator_of_mem hμ]
      exact_mod_cast hγ μ
    · rw [Set.indicator_of_notMem hμ]
      simp
  unfold PairMemDomUpperData.indicatorIdentity
  rw [((w.core P).isometryDistEqEq_2 ((w.digits P).weightedFiltration (aevalEqRange P γ) e) ((w.digits P).weightedFiltration (aevalEqRange P γ) e)).2]
  have hip := (w.digits P).lowIdentity hMulBound_31 hMulBound_31 he
  have hsq : radius ((w.digits P).weightedFiltration (aevalEqRange P γ) e) ^ 2 = conePairing ((w.digits P).weightedFiltration (aevalEqRange P γ) e) ((w.digits P).weightedFiltration (aevalEqRange P γ) e) := by
    unfold conePairing
    rw [dist_self]
    ring
  obtain ⟨hfin, -, hENNRealGt⟩ := (w.digits P).isFiniteMeasureEqReal
  have hle : ∫ μ, ((aevalEqRange P γ μ : ℝ) * (aevalEqRange P γ μ : ℝ)) ∂(w.digits P).m ≤ Real.log P := by
    rw [← hENNRealGt]
    have : ∫ μ, ((aevalEqRange P γ μ : ℝ) * (aevalEqRange P γ μ : ℝ)) ∂(w.digits P).m ≤ ∫ _μ, (1 : ℝ) ∂(w.digits P).m := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      · exact integrable_const 1
      · exact Filter.Eventually.of_forall fun μ => by
          have h1 := hCutEqMin μ
          have h0 : (0 : ℝ) ≤ aevalEqRange P γ μ := NNReal.coe_nonneg _
          nlinarith
    simpa [Measure.real] using this
  rw [← Real.sqrt_sq (valueNonneg _)]
  exact Real.sqrt_le_sqrt (by rw [hsq, hip]; exact hle)

end ZeroFreeHalfPlane
