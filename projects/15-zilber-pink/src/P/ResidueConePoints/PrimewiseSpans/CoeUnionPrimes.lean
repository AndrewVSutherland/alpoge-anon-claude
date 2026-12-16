module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.CoeUnionPrimesTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleIndepEquivGt_2 {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : IsUniformLocal fun o (_ : Unit) => E o := by
  have h' := ExportDependsOnTheory.submoduleIndep h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem submoduleConditionGt_3 {w : PairMemDomUpperData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : MixedSampleSpace → 𝓞 L} (h : w.DigitsCondition P n τ E V) :
    w.SubmoduleCondition_2 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨submoduleIndepEquivGt_2 h.1, fun _ => h.2⟩

theorem coneIdentity_26 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) : w.lNeCard P n (fun _ : Unit => a) E = w.coneImpl P n a (E ()) := by
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard boxSum
  simp [Finset.univ_unique, boxEqTop]

theorem coneIdentity_25 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)) : w.lNeCard P n (fun _ : Unit => a) (fun _ => E) = w.coneImpl P n a E := by
  simp [ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard, boxSum, boxEqTop]

theorem polynomialIdentityEqRes_4 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (y : w.W.M.F) :
    w.polynomialIdentity P y = w.resInProof (w.pairNode P hP) y := by
  unfold PairMemDomUpperData.polynomialIdentity
  rw [dif_pos hP]
  rfl

theorem polynomialIdentityIdentity_18 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (g : mixedRenamingGroup) (y : w.W.M.F) :
    w.polynomialIdentity P (g • y) = g • w.polynomialIdentity P y := by
  rw [polynomialIdentityEqRes_4 w hP, polynomialIdentityEqRes_4 w hP]
  exact SubmoduleMaskElimMaskData.resIdentity_5 _ _ g y

theorem locInProof_44 {w : PairMemDomUpperData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : MixedSampleSpace → 𝓞 L} (hV : Loc V) (g : mixedRenamingGroup)
    (h : w.DigitsCondition P n τ E (moveVar g V)) : w.DigitsCondition P n τ (moveVar g⁻¹ E) V := by
  refine ⟨h.1.locInProof g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ w.fractionRingAlgebraMap P n (moveVar g V o) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, hJImpl⟩ := hV.locInProof g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : moveVar g V o = moveVar g V o' :=
      hJImpl fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => moveVar g⁻¹ E o ≠ w.fractionRingAlgebraMap P n (V o)) = moveVar g⁻¹ (fun o => E o ≠ w.fractionRingAlgebraMap P n (moveVar g V o)) := by
    conv_lhs => rw [← ExportDependsOnTheory.zIdentity_4 g⁻¹ V, inv_inv]
    rfl
  rw [e, locIdentity_2 g⁻¹ hA]
  exact h.2

theorem locInProof_33 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} (hω : w.subalgebraInProof ω) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, MeasurableCondition n a) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X)
    {x : w.W.M.F} {e τ ε : ℝ} (h : w.NameSpanChartKindData ω n a β X x e τ ε) (g : mixedRenamingGroup) :
    w.NameSpanChartKindData ω n a β (moveVar g X) (g • x) e τ ε := by
  have hV : Loc (w.submoduleInProof_5 β X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      simp only [PairMemDomUpperData.submoduleInProof_5, h']⟩
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  have hSp : P ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 hP)
  have hEImpl : w.DigitsCondition P n τ (moveVar g⁻¹ E) (w.submoduleInProof_5 β X) := locInProof_44 hV g hE
  have hU : IsUniformLocal fun o (_ : Unit) => moveVar g⁻¹ E o := submoduleIndepEquivGt_2 hEImpl.1
  have hm := w.derivationInProof.locIdentity_9 P h7 (fun _ : Unit => ha P hP) g hU
  rw [coneIdentity_26, coneIdentity_26] at hm
  simp only [ExportDependsOnTheory.zIdentity_4] at hm
  rw [polynomialIdentityIdentity_18 w hSp, ← hm]
  calc _ = dist (w.polynomialIdentity P x) (w.derivationInProof.coneImpl P n a (moveVar g⁻¹ E)) := _root_.dist_smul g _ _
    _ ≤ e := hQ _ hEImpl

end ZeroFreeHalfPlane.Field.QuantitativeImpl.CoeUnionPrimesTheory
