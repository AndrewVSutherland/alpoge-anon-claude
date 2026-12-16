module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
import P.GaloisPrimeEstimates.ScaleParameters.Mono
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def revAevalIdentity {m : ℕ} : SpecAlgebraicClosureCarrier → (Fin (m + 1) → ℤ) → Fin (m + 1) → ℤ
  | none, Z => Z ∘ Fin.rev
  | some v, Z => aevalIdentity_6 v Z

def artinLSeriesFilter_3 {Φ : Type} {m : ℕ} (v : SpecAlgebraicClosureCarrier) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) :
    Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => revAevalIdentity v (fun l => x (p.1, l)) p.2

section SubmoduleConditionMatrixCondition

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def spanRange_16 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : MixedSampleSpace → Γ) : w.A.M.F :=
  boxSum (Finset.range m) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o))

theorem eqvSpanRange (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) : Eqv (spanRange_16 (w := w) v T) := by
  intro g X hX
  simp only [spanRange_16]
  rw [spanIdentity_2]
  exact spanIdentity fun i _ => locIdentity g (hX.1.comp fun x => artinLSeriesFilter_3 v i (T x))

theorem spanRange_24 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    (spanRange_16 (w := w) v T X).firstMoment = 0 := by
  simp only [spanRange_16]
  rw [ZeroFreeHalfPlane.spanEqZero_2]
  exact Finset.sum_eq_zero fun i _ =>
    (w.A.toGaussianGeometry.normIdentity (setoidKer (hX.1.comp fun x => artinLSeriesFilter_3 v i (T x)))).1

theorem submoduleMatrixSpan_11 {Δ τ : Type} {Z : MixedSampleSpace → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, IsFixedByStabilizer Z (u i)) : IsFixedByStabilizer Z (boxSum s u) := by
  intro g hg
  rw [spanIdentity_2]
  exact spanIdentity fun i hi => hu i hi g hg

theorem submoduleMatrixSpanRange_3 (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    IsFixedByStabilizer X (spanRange_16 (w := w) v T X) := by
  simp only [spanRange_16]
  exact submoduleMatrixSpan_11 _ fun i _ => (submoduleMatrix_3 (hX.1.comp fun x => artinLSeriesFilter_3 v i (T x))).mono
    fun ω ω' h => congrArg (fun x => artinLSeriesFilter_3 v i (T x)) h

def famInProof (m : ℕ) (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ) : FamImpl w Γ where
  Y := spanRange_16 v T
  eqv := eqvSpanRange v T
  mean := spanRange_24 v T
  fix := submoduleMatrixSpanRange_3 v T

end SubmoduleConditionMatrixCondition

section someInProof_5

variable {Γ : Type} [Fintype Γ]

def artinLSeriesFilter_2 : Fin 3 → SpecAlgebraicClosureCarrier := ![none, some (-2), some (-1)]

def padicIntDistinct : SpecAlgebraicClosureCarrier → ℝ≥0
  | none => 4
  | some _ => 3

theorem injectiveInProof_2 : Function.Injective (![0, 1, 2] : Fin 3 → ℤ) := by
  unfold Function.Injective
  decide

def famInProof_3 (ϖ : ℝ≥0) (R : ℕ) (z : SpecAlgebraicClosureCarrier → FamImpl w Γ) : FamImpl w Γ :=
  FamImpl.smul 3 (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (z (artinLSeriesFilter_2 i)))

end someInProof_5

end ArtinLSeries.Filter
