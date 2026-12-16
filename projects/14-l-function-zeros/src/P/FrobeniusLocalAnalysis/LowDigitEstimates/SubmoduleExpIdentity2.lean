module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.ExpIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow4
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.GaloisReductionEstimates.UniformModularVariables.DistLeAdd

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.HsomeHnoneTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData.ReduceCtorEqCastEqValTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def submoduleExpIdentity_26 (E : LocalResolutionData L) {μ : Type} [DecidableEq μ] {q : Option μ → ℕ} (S : Finset μ)
    (V : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)
  | none => V none
  | some k => if k ∈ S then E.coeffIdentity (V (some k)) (V none) else V (some k)

theorem distLePow_42 (E : LocalResolutionData L) {μ : Type} [Fintype μ] [DecidableEq μ] {m r e : ℕ} {s : MeasurableBddAboveCarrier L}
    {q : Option μ → ℕ} [∀ i, NeZero (q i)] (V : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (hc : 1 ≤ E.matrixInProof_11)
    (hnone : q none = E.P ^ e) (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2)
    (hcard : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T) (elimSym_2 : ∀ i, E.MatrixPosCardBitsData m s (q i))
    (hCardBound_12 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) (hV : E.LocalResolutionDataCondition V) (S : Finset μ) (k : μ) (hk : k ∉ S)
    (hInrGt_2 : eventProbability (fun o => E.w.submoduleInProof_5 1 (E.coeffIdentity (V (some k)) (V none)) o ≠
      E.w.submoduleInProof_5 1 (V (some k)) o + E.w.submoduleInProof_5 1 (V none) o) ≤ E.sc.τ / 8) :
    dist (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q (submoduleExpIdentity_26 E (insert k S) V)))
      (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q (submoduleExpIdentity_26 E S V))) ≤ E.sc.e * E.sc.T ^ 2 := by
  have hJImpl : ∀ T : Finset μ, E.LocalResolutionDataCondition (submoduleExpIdentity_26 E T V) := by
    intro T
    have h := ExportDependsOnTheory.submoduleIndep hV (InjIffSubtypeUnivEquivTheory.expIdentity_129 E.w.D T q)
    have he : (fun o i => submoduleExpIdentity_26 E T V i o) =
        fun o => InjIffSubtypeUnivEquivTheory.expIdentity_129 E.w.D T q (fun i => V i o) := by
      funext o i
      cases i with
      | none => rfl
      | some j =>
        by_cases hj : j ∈ T
        · simp only [submoduleExpIdentity_26, InjIffSubtypeUnivEquivTheory.expIdentity_129, InjIffSubtypeUnivEquivTheory.expIdentity_104, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
          rfl
        · simp only [submoduleExpIdentity_26, InjIffSubtypeUnivEquivTheory.expIdentity_129, InjIffSubtypeUnivEquivTheory.expIdentity_104, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
    unfold LocalResolutionData.LocalResolutionDataCondition
    rw [he]
    exact h
  have hNeInProof : (some k : Option μ) ≠ none := Option.some_ne_none k
  have hsplit : ∀ T : Finset μ, E.spanUniv (fun _ => s) q (submoduleExpIdentity_26 E T V) =
      (E.ℛ.fractionRingAlgebraMap s (q (some k)) (submoduleExpIdentity_26 E T V (some k)) ⊞₂ E.ℛ.fractionRingAlgebraMap s (q none) (V none)) ⊞₂
        boxSum ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.fractionRingAlgebraMap s (q i) (submoduleExpIdentity_26 E T V i)) := by
    intro T
    unfold LocalResolutionData.spanUniv
    exact (InjIffSubtypeUnivEquivTheory.univGt_6 E (fun _ => s) q (submoduleExpIdentity_26 E T V) elimSym_2 (hJImpl T)).spanIdentity_39
      (Finset.mem_univ _) (Finset.mem_univ _) hNeInProof
  have hrestImpl : boxSum ((Finset.univ.erase (some k)).erase none)
        (fun i => E.ℛ.fractionRingAlgebraMap s (q i) (submoduleExpIdentity_26 E (insert k S) V i)) =
      boxSum ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.fractionRingAlgebraMap s (q i) (submoduleExpIdentity_26 E S V i)) := by
    apply SupportSingleSubsetIsDenseTheory.spanIdentity
    intro i hi
    rcases i with _ | j
    · simp at hi
    · have hjk : j ≠ k := by
        rintro rfl
        simp at hi
      have h1 : submoduleExpIdentity_26 E (insert k S) V (some j) = submoduleExpIdentity_26 E S V (some j) := by
        by_cases hj : j ∈ S <;> simp [submoduleExpIdentity_26, hj, hjk]
      rw [h1]
  have hk1Impl : submoduleExpIdentity_26 E (insert k S) V (some k) = E.coeffIdentity (V (some k)) (V none) := by
    simp [submoduleExpIdentity_26]
  have hk0Impl : submoduleExpIdentity_26 E S V (some k) = V (some k) := by
    simp [submoduleExpIdentity_26, hk]
  rw [hsplit (insert k S), hsplit S, hrestImpl, hk1Impl, hk0Impl]
  refine (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _).trans ?_
  refine (ZeroFreeHalfPlane.distBound_136 _ _ _).trans ?_
  have hXY : IsUniformLocal (pairVariables (V (some k)) (V none)) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.PiSplitAtProdAssocTheory.equivPiSplitAt V hV hNeInProof
  have hX' : IsUniformLocal (E.coeffIdentity (V (some k)) (V none)) :=
    (hXY.addGt (fun y j => (((y j).val : ℕ) : ZMod (q (some k))))).computableGt
  have ht := AndTruePowDvdPowTheory.lamMatrix E (elimSym_2 (some k))
  exact E.ℛ.distLePow_2 hc ht ht (fun _ _ _ => le_rfl) (elimSym_2 (some k)).2.2.2.2 (elimSym_2 none).2.2.2.2
    (elimSym_2 (some k)).2.2.2.2 hXY hX' 1 (Or.inl rfl) (by simpa only [one_mul] using hInrGt_2)

end ArtinLSeries.LocalResolutionData.HsomeHnoneTheory

end
