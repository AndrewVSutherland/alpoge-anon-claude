module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.PiOptionEquivProdEmptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixLePow_31 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : Option ι → MeasurableBddAboveCarrier L) (q : Option ι → ℕ)
      [∀ i, NeZero (q i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → E.LocalResolutionDataCondition X →
      conePairing (E.rangeInclusion (a none) (q none) (X none))
               (E.S.polynomialIdentity (E.spanUniv (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i)))) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hDistGtToNNReal⟩ := LocalResolutionData.toExtLeMatrix (L := L) k
  obtain ⟨c₂, depCondition_7⟩ := LocalResolutionData.valuationPrimesBound (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m a q _ X hcard ha hJImpl
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_max_right _ _)
  have hZImpl : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.hZBound) κ
  let T' : MixedSampleSpace → ∀ i : ι, expIdentity E.w.D (q (some i)) := fun ω i => X (some i) ω
  have sigmaInProof_5 : IsUniformLocal (fun ω => (X none ω, T' ω)) :=
    ExportDependsOnTheory.submoduleIndep hJImpl (Equiv.piOptionEquivProd (β := fun o => expIdentity E.w.D (q o)))
  have hJs : E.LocalResolutionDataCondition (fun i : ι => X (some i)) := ExportDependsOnTheory.submoduleHASubmodule (E := X none) (E' := T') sigmaInProof_5
  have hXs : ∀ i : ι, IsUniformLocal (X (some i)) :=
    fun i => ((iffCardSubmoduleIndep (E := fun i : ι => X (some i))).1 hJs).1 i
  have hcs : (Fintype.card ι : ℝ) ≤ E.Z ^ κ := by
    have h := hcard
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h
    linarith
  have primeFactorsInProof_6 : ∀ i : ι, lamInProof E.w E.sc E.matrixInProof_11 E.B m (a (some i)) :=
    fun i => ⟨(ha (some i)).1, (ha (some i)).2.1, E.g, E.logBound, E.hMulLeB, (ha (some i)).2.2.2.1⟩
  set v := E.spanUniv (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
  have hSubmoduleMatrixEqMono_3 : IsFixedByStabilizer T' v :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.submoduleMatrixGtSpan hJs _ (fun i => E.ℛ.topInProof_2 (X (some i)) (primeFactorsInProof_6 i) (ha (some i)).2.2.2.2 (hXs i))
      (fun i => E.ℛ.fix (X (some i)) (primeFactorsInProof_6 i) (ha (some i)).2.2.2.2 (hXs i))
  have hSubmoduleMatrixIdentity_6 : IsFixedByStabilizer T' (0 : E.w.W.M.F) := fun g _ => by
    have h := spanIdentity_2 g (∅ : Finset Empty) (fun j : Empty => (j.elim : E.w.W.M.F))
    simpa [boxSum] using h
  have h0 : ∀ u : Empty → E.w.W.M.F, boxSum Finset.univ u = 0 := fun u => by simp [boxSum]
  have htv : E.valuationPrimes v := by
    have ht := depCondition_7 E monicInProof_35 (μ := Empty) m (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs (by simpa using hZImpl) (fun i => ha (some i)) hXs
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simp only [one_smul, h0, RadialMetricAction.boxEqTop] at ht
    exact ht
  have ht0Impl : E.valuationPrimes 0 := by
    have ht := depCondition_7 E monicInProof_35 (ν := Empty) (μ := Empty) m (fun _ => 0) (fun _ => 1)
      (fun j => j.elim) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) (by simpa using hZImpl)
      (by simpa using hZImpl) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim)
    simpa only [h0, RadialMetricAction.boxEqTop] using ht
  have hs := hDistGtToNNReal E hCoeffMemExpBound m (q none) (a none) (X none) T' 0 v (ha none) sigmaInProof_5 hSubmoduleMatrixIdentity_6 hSubmoduleMatrixEqMono_3 ht0Impl htv
  rw [RadialMetricAction.boxEqTop] at hs
  have hRedIffValuation : E.S.polynomialIdentity (0 : E.w.W.M.F) = 0 := by
    have h := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.polynomialIdentityEqResidue E.S 0 (0 : E.w.W.M.F)
    simpa [zero_smul] using h
  have hMatrixIdentity_6 : conePairing (0 : E.S.R.F) (E.S.polynomialIdentity v) = 0 := by simp [conePairing, radius, dist_comm]
  rw [hRedIffValuation, hMatrixIdentity_6, zero_add] at hs
  exact hs

end ArtinLSeries.LocalResolutionData.PiOptionEquivProdEmptyTheory

end
