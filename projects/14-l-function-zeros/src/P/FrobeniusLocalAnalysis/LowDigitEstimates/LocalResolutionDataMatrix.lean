module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LogPowPowPos
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound3
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MulInvIsGaloisTheory

theorem localResolutionDataMatrix_7 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : MeasurableBddAboveCarrier L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i))
      (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), G = matrixInProof_183 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.MatrixPosCardBitsData m s (q i)) → (∀ i, E.MatrixPosCardBitsData m s (q' i)) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q' i)) → E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W →
      (∀ i, eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.submoduleExpIdentity_6 G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q' W)) (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := finrankBoundBound (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := CardInsertEqIteHsomeTheory.distLePow_56 (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := IsGaloisNeZeroTheory_5.existsLocalResolutionData_2 (L := L)
  obtain ⟨c₄, h₄⟩ := IsGaloisNeZeroTheory_5.tEq_2 (L := L)
  obtain ⟨diagonalInProof_6, h₅⟩ := MeasureRealBiUnionFinsetLeReprSelfTheory.expIdentityBound_8 (L := L)
  refine ⟨max k₁ k₂, max (max c₁ c₂) (max c₃ (max c₄ diagonalInProof_6)), fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX
    hfW flagInProof hSumMemSupport hsWImpl hRatFuncEqHahnSeries hjW hres => ?_⟩
  subst hG
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hPowIdentity_342 : ∀ k₀ ≤ max k₁ k₂, E.NeZeroSubmoduleCondition m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    NeZeroSubmoduleCondition.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ1 hk)) flagInProof
  obtain ⟨hm1, hmn, realInProof_34, hon, -⟩ := hfX none
  obtain ⟨e, constantZeroNumberField, hMonoInProof_9, -⟩ := h₃ E (hE.mono (by omega)) m r hm1 realInProof_34 hmn hr
  have hP0 : E.P ≠ 0 := E.p.1.P.prop.ne_zero
  let quantitativeInProof_4 : Option μ → ℕ := fun i => Option.elim i (E.P ^ e) (fun _ => E.P ^ e * E.Υ ^ 2)
  have hqnImpl : ∀ i, NeZero (quantitativeInProof_4 i) := fun i => ⟨by
    cases i with
    | none => exact pow_ne_zero _ hP0
    | some _ => exact mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (NeZero.ne E.Υ))⟩
  have hCardBound_12 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r (quantitativeInProof_4 i) := fun i => by
    cases i with
    | none => exact constantZeroNumberField
    | some _ => exact hMonoInProof_9
  have elimSym_2 : ∀ i, E.MatrixPosCardBitsData m s (quantitativeInProof_4 i) := fun i =>
    ⟨hm1, hmn, realInProof_34, hon, h₄ E (hE.mono (by omega)) m r (quantitativeInProof_4 i) hm1 realInProof_34 hmn hr (hCardBound_12 i)⟩
  have hreImpl : r ≤ e := by
    have h1 : E.P ^ r * E.Υ ^ 2 ≤ E.P ^ e := constantZeroNumberField.2.1
    have h2 : E.P ^ r ≤ E.P ^ e :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) h1
    exact (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by norm_num) E.mBound)).1 h2
  have primeInProof_32 : ∀ k : μ, E.P ^ r ∣ quantitativeInProof_4 (some k) := fun _ =>
    Dvd.dvd.mul_right (pow_dvd_pow _ hreImpl) _
  obtain ⟨V, hjVImpl, hV⟩ := h₅ E (hE.mono (by omega)) m r q quantitativeInProof_4 X hSumMemSupport hCardBound_12 hRatFuncEqHahnSeries
  have hτ := E.sc.valuePos_2
  have d1 := h₁ E (hE.mono (by omega)) m r (fun _ => s) q quantitativeInProof_4 X V hcard (fun i => hfX i) elimSym_2
    (fun _ => hPowIdentity_342 k₁ (le_max_left _ _)) hSumMemSupport hCardBound_12 hRatFuncEqHahnSeries hjVImpl (fun i => (hV i).trans (by linarith))
  have d2 := h₂ E (hE.mono (by omega)) m r e s quantitativeInProof_4 V rfl (fun _ => rfl) hcard hr elimSym_2
    (hPowIdentity_342 k₂ (le_max_right _ _)) hCardBound_12 hjVImpl
  have hIsProbabilityMeasureEqUnfold : ∀ i, eventProbability (fun o => E.finrankBound r (ReduceCtorEqCastEqValTheory.submoduleExpIdentity_25 E V i) o ≠ E.finrankBound r (W i) o) ≤ E.sc.τ / 8 := by
    intro i
    cases i with
    | none =>
      calc _ ≤ eventProbability (fun o => E.finrankBound r (X none) o ≠ E.finrankBound r (V none) o ∨
            E.finrankBound r (W none) o ≠ E.submoduleExpIdentity_6 (matrixInProof_183 μ) r X none o) := by
            apply ReduceCtorEqCastEqValTheory.unfoldMeasureRealMonoLe_3
            intro o ho
            rw [ReduceCtorEqCastEqValTheory.finrankBoundIdentity_18]
            by_contra hc
            push Not at hc
            exact ho (hc.1.symm.trans hc.2.symm)
        _ ≤ _ := (ReduceCtorEqCastEqValTheory.addBound_10 _ _).trans (by linarith [hV none, hres none])
    | some k =>
      calc _ ≤ eventProbability (fun o => (E.finrankBound r (X (some k)) o ≠ E.finrankBound r (V (some k)) o ∨
            E.finrankBound r (X none) o ≠ E.finrankBound r (V none) o) ∨
            E.finrankBound r (W (some k)) o ≠ E.submoduleExpIdentity_6 (matrixInProof_183 μ) r X (some k) o) := by
            apply ReduceCtorEqCastEqValTheory.unfoldMeasureRealMonoLe_3
            intro o ho
            rw [ReduceCtorEqCastEqValTheory.finrankBoundIdentity_23]
            by_contra hc
            push Not at hc
            apply ho
            rw [ReduceCtorEqCastEqValTheory.finrankBoundIdentity_32 E V r k (primeInProof_32 k) o, ← hc.1.1, ← hc.1.2, hc.2]
        _ ≤ eventProbability (fun o => E.finrankBound r (X (some k)) o ≠ E.finrankBound r (V (some k)) o ∨
            E.finrankBound r (X none) o ≠ E.finrankBound r (V none) o) +
            eventProbability (fun o => E.finrankBound r (W (some k)) o ≠ E.submoduleExpIdentity_6 (matrixInProof_183 μ) r X (some k) o) :=
          ReduceCtorEqCastEqValTheory.addBound_10 _ _
        _ ≤ (eventProbability (fun o => E.finrankBound r (X (some k)) o ≠ E.finrankBound r (V (some k)) o) +
            eventProbability (fun o => E.finrankBound r (X none) o ≠ E.finrankBound r (V none) o)) +
            eventProbability (fun o => E.finrankBound r (W (some k)) o ≠ E.submoduleExpIdentity_6 (matrixInProof_183 μ) r X (some k) o) := by
          gcongr
          exact ReduceCtorEqCastEqValTheory.addBound_10 _ _
        _ ≤ E.sc.τ / 8 := by linarith [hV (some k), hV none, hres (some k)]
  have d3 := h₁ E (hE.mono (by omega)) m r (fun _ => s) quantitativeInProof_4 q' (ReduceCtorEqCastEqValTheory.submoduleExpIdentity_25 E V) W hcard elimSym_2
    (fun i => hfW i) (fun _ => hPowIdentity_342 k₁ (le_max_left _ _)) hCardBound_12 hsWImpl (ReduceCtorEqCastEqValTheory.submoduleIndepZMod E hjVImpl) hjW hIsProbabilityMeasureEqUnfold
  have hz : E.Z⁻¹ * 3 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith [E.hZBound]
  have hPowEqPowPos_16 : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
  have hPowEqPowAdd : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    calc 3 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = (E.Z ^ k)⁻¹ * (E.Z⁻¹ * 3) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz hPowEqPowPos_16
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have t1 := dist_triangle (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q' W))
    (E.S.polynomialIdentity (E.spanUniv (fun _ => s) quantitativeInProof_4 (ReduceCtorEqCastEqValTheory.submoduleExpIdentity_25 E V))) (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X))
  have t2 := dist_triangle (E.S.polynomialIdentity (E.spanUniv (fun _ => s) quantitativeInProof_4 (ReduceCtorEqCastEqValTheory.submoduleExpIdentity_25 E V)))
    (E.S.polynomialIdentity (E.spanUniv (fun _ => s) quantitativeInProof_4 V)) (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X))
  rw [dist_comm] at d1 d3
  linarith

end MulInvIsGaloisTheory

end ArtinLSeries.LocalResolutionData

end
