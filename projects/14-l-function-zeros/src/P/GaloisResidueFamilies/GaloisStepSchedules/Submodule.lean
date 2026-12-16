module

public import P.GaloisResidueFamilies.GaloisStepSchedules.AlgebraMapValuationSubringLabSize
public import P.GaloisPrimeEstimates.PrimeDigitElements.Submodule2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance.CardLeToExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.ResidueInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {matrixInProof_11 : ℕ} {B : ℝ}

def spanRange_21 (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (a : ℕ → MeasurableBddAboveCarrier L) (submoduleMatrixProjectiveVarieties : ℕ → ℕ) [∀ j, NeZero (submoduleMatrixProjectiveVarieties j)]
    (v : ℕ → MixedSampleSpace → 𝓞 L) (h : ℕ) : w.W.M.F :=
  boxSum (Finset.range G.n) fun j =>
    if j < h then ℛ.fractionRingAlgebraMap (a (G.n - j)) (G.submoduleInProof_18 j) (G.X j) else ℛ.fractionRingAlgebraMap (a (G.n - j)) (submoduleMatrixProjectiveVarieties j) fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties j) (v j o)

def zMod_18 (w : PairMemDomUpperData L) (c' : ℤ) {q : ℕ} (ConstAlgebraMapMemCondition : MixedSampleSpace → expIdentity w.D q) : MixedSampleSpace → 𝓞 L := fun o => (c' : 𝓞 L) * w.submoduleInProof_5 1 ConstAlgebraMapMemCondition o

def inlInr_63 (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) {g : TendstoFinsetSumCondition} {n R : ℕ} {lab : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ}
    (C : LabLogPosExpSizeLeData g n R lab ϑ) (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => C.coneAckMembershipNe (G.n - G.inlInr_16 k i.1) i.2

def submoduleInProof_292 (w : PairMemDomUpperData L) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (c' : ℤ) {q : ℕ} (ConstAlgebraMapMemCondition : MixedSampleSpace → expIdentity w.D q) :
    ℕ → MixedSampleSpace → 𝓞 L :=
  fun j => if j = G.n then w.submoduleInProof_5 1 ConstAlgebraMapMemCondition else G.small (zMod_18 w c' ConstAlgebraMapMemCondition) j

theorem spanRangeEqSpan_2 (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (a : ℕ → MeasurableBddAboveCarrier L) (submoduleMatrixProjectiveVarieties : ℕ → ℕ)
    [∀ j, NeZero (submoduleMatrixProjectiveVarieties j)] (v : ℕ → MixedSampleSpace → 𝓞 L) :
    spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v 0 = boxSum (Finset.range G.n) fun j =>
      ℛ.fractionRingAlgebraMap (a (G.n - j)) (submoduleMatrixProjectiveVarieties j) fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (submoduleMatrixProjectiveVarieties j) (v j o) := by
  simp only [spanRange_21, Nat.not_lt_zero, if_false]

theorem spanRangeIdentity_25 (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (a : ℕ → MeasurableBddAboveCarrier L) :
    spanRange_21 ℛ G a G.M G.factorialBound 0 = spanRange_19 ℛ G a := by
  rw [spanRangeEqSpan_2]
  rfl

theorem spanRangeIdentity_31 (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (a : ℕ → MeasurableBddAboveCarrier L) (submoduleMatrixProjectiveVarieties : ℕ → ℕ)
    [∀ j, NeZero (submoduleMatrixProjectiveVarieties j)] (v : ℕ → MixedSampleSpace → 𝓞 L) : spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v G.n = spanRange_14 ℛ G a := by
  unfold spanRange_21 spanRange_14 boxSum
  rw [List.map_congr_left fun j hj => if_pos (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem distLeMul_59 {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p₀ : valuationSubringInProof L} (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p₀) (β : ℝ≥0) (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B)
    (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (a : ℕ → MeasurableBddAboveCarrier L) (submoduleMatrixProjectiveVarieties : ℕ → ℕ) [∀ j, NeZero (submoduleMatrixProjectiveVarieties j)] (v : ℕ → MixedSampleSpace → 𝓞 L) (ε : ℝ)
    (hstepImpl : ∀ k < G.n, dist (S.isUnitIffEval (β • spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v (k + 1))) (S.isUnitIffEval (β • spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v k)) ≤ ε) :
    dist (S.isUnitIffEval (β • spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v 0)) (S.isUnitIffEval (β • spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v G.n)) ≤ G.n * ε := by
  calc dist (S.isUnitIffEval (β • spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v 0)) (S.isUnitIffEval (β • spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v G.n))
      ≤ ∑ k ∈ Finset.range G.n, dist (S.isUnitIffEval (β • spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v k)) (S.isUnitIffEval (β • spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v (k + 1))) :=
        dist_le_range_sum_dist (fun k => S.isUnitIffEval (β • spanRange_21 ℛ G a submoduleMatrixProjectiveVarieties v k)) G.n
    _ ≤ ∑ _k ∈ Finset.range G.n, ε :=
        Finset.sum_le_sum fun k hk => by rw [dist_comm]; exact hstepImpl k (Finset.mem_range.mp hk)
    _ = G.n * ε := by simp

end ArtinLSeries.ResidueInvariance.CardLeToExtTheory
