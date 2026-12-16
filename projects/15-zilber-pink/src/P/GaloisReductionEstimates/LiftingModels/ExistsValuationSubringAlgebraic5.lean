module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.LiftingModels.ResTop
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.GaloisReductionEstimates.EquivariantFamilies.ZilberPinkHeightsIdentity
import P.GaloisReductionEstimates.LiftingModels.Surjective
import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleMatrixSpan_6 (w : PairMemDomUpperData L) {Δ : Type} {Z : MixedSampleSpace → Δ} {ι : Type} (s : Finset ι) {u : ι → w.W.M.F}
    (hu : ∀ i ∈ s, ResidueGeometry.IsFixedByStabilizer Z (u i)) : ResidueGeometry.IsFixedByStabilizer Z (boxSum s u) := by
  unfold boxSum
  have key : ∀ l : List ι, (∀ i ∈ l, ResidueGeometry.IsFixedByStabilizer Z (u i)) →
      ResidueGeometry.IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact valueEqZero_4 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ENNRealIsDenseTheory.submoduleMatrixGt (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem existsValuationSubringAlgebraic_8 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
      (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W →
    ∀ (k : mixedRenamingGroup) (TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData), (∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) → (∀ α, moveVar k (W α) = W α) →
      TrdegSubmoduleCondition.Is (fun o α => X (pos α) o) → BallEvalCondition.Is (fun o α => W α o) → BallEvalCondition.LocSetoidCondition (fun o γ => X γ o) →
      TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      ∀ C, ExpIdentitySpanCondition w p W C → 0 ≤ conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG k TrdegSubmoduleCondition BallEvalCondition _ _ _ hBMemW _ _ C hC
  classical
  haveI : w.W.IsDense := Ext.isDense w.toSubmoduleMaskElimMaskData.toExt
  obtain ⟨n, Γ, f, s, rfl⟩ := hC
  set submoduleZModEqCol : MixedSampleSpace → ∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ) := fun o γ => X γ o with algebraicClosureInProof_18
  set submoduleInProof_3 : MixedSampleSpace → κ → expIdentity w.D ω := fun o α => W α o with hWt
  have overIndep_2 : Indep submoduleZModEqCol submoduleInProof_3 := IsUniformLocal.pEqZero (E := submoduleZModEqCol) (E' := submoduleInProof_3) hG.hGt
  have hU : ∀ γ, IsUniformLocal (X γ) := fun γ => ((iffCardSubmoduleIndep (E := X)).mp hG.hGt_2).1 γ
  set y := Λ.mvPolynomialEqAeval X with hy
  have nonnegativeGt : ResidueGeometry.IsFixedByStabilizer submoduleZModEqCol y := by
    rw [hy]; unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.FamImpl.mvPolynomialEqAeval
    exact submoduleMatrixSpan_6 w _ fun γ _ => (Λ.fix γ (X γ) (hU γ)).mono (fun o o' h => congrFun h γ)
  have hLocIdentity : Loc submoduleInProof_3 := FamElimInrDepNilData.Is.detLog hBMemW
  have htermImpl : ∀ i, 0 ≤ conePairing (w.resInProof p y) (entropyFiltration (w.A.res p.1.P) fun o => f i (submoduleInProof_3 o)) := by
    intro i
    have hI : Indep submoduleZModEqCol (fun o => f i (submoduleInProof_3 o)) :=
      overIndep_2.mono (fun _ _ h => h) (fun o o' h => congrArg (f i) h)
    have h0 : conePairing y (entropyFiltration w.W fun o => f i (submoduleInProof_3 o)) = 0 := (matrixIdentity_19 (W := w.W) hI nonnegativeGt).2
    have hle : conePairing y (entropyFiltration w.W fun o => f i (submoduleInProof_3 o)) ≤
        conePairing (w.toSubmoduleMaskElimMaskData.resInProof p y) (w.toSubmoduleMaskElimMaskData.resInProof p (entropyFiltration w.W fun o => f i (submoduleInProof_3 o))) :=
      (L2Filtration.matrixIdentity_18 _ (fun S => (w.toSubmoduleMaskElimMaskData.res p).finrankBoundPolynomialIdentity S) (w.toSubmoduleMaskElimMaskData.res p).redEqTop _ _).1
    have hloc : Loc fun o => f i (submoduleInProof_3 o) := hLocIdentity.comp (f i)
    rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.resIdentity_4 w.toSubmoduleMaskElimMaskData p hloc, h0] at hle
    exact hle
  refine le_trans ?_ (ResidueGeometry.matrixBound_2 (w.resInProof p y) Finset.univ _)
  refine Finset.sum_nonneg fun i _ => ?_
  rw [RadialMetricAction.matrixIdentity_2]
  exact mul_nonneg (s i).2 (htermImpl i)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResNeZeroTheory
