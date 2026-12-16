module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NormLeBoundedContinuousFunction
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.DisjointKeyEq
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ExistsLocalResolutionData
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.MatrixBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_587 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval (E.A • normLeBoundedContinuousFunction F 0)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := IsGaloisPiOptionEquivProdTheory.existsLocalResolutionData_3 (L := L) hH
  obtain ⟨c₂, h₂⟩ := IsGaloisPiOptionEquivProdTheory.matrixBound_217 (L := L)
  refine ⟨max (max c₁ c₂) (k + 3), fun E hE F => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMonoIdentity : E.SubringLamCondition (k + 3) := hE.mono (le_max_right _ _)
  have hip := h₁ E hCoeffMemExpBound F
  have hb := h₂ E monicInProof_35 F
  have hg := IsGaloisPiOptionEquivProdTheory.disjointKeyEq F
  obtain ⟨hcR, hZT, -⟩ := hMonoIdentity
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have he0 : 0 ≤ E.sc.e := E.sc.valuePos.le
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have logInProof_149 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
  have hAddBound_15 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) logInProof_149
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [LocalResolutionData.A]
    exact Real.coe_toNNReal _ (by positivity)
  have hToRealEqENNReal : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hγ : F.γ = (E.A : ℝ) * rangeIoi_5 F.m' (E.coneAckMembershipNe F.v) (F.e 0) := by
    rw [hg]; field_simp
  have hLeTransIdentity_36 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega)) hZT
  have hEBound : E.sc.e * E.sc.T ^ (k + 3) ≤ 1 := by
    have h1 : E.sc.T ^ (k + 3) ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hcR
    have h2 : E.sc.e * E.sc.T ^ E.matrixInProof_11 ≤ 1 := by
      have hPowEqPolynomial : 0 < E.sc.T ^ E.matrixInProof_11 := by positivity
      calc E.sc.e * E.sc.T ^ E.matrixInProof_11 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ E.matrixInProof_11 :=
            mul_le_mul_of_nonneg_right he hPowEqPolynomial.le
        _ = 1 := inv_mul_cancel₀ hPowEqPolynomial.ne'
    exact le_trans (mul_le_mul_of_nonneg_left h1 he0) h2
  have hkeyImpl : E.Z * E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have hPowEqPowAdd : 0 < E.Z ^ k := by positivity
    have h3 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := pow_le_pow_left₀ (by linarith) hLeTransIdentity_36 _
    rw [inv_eq_one_div, le_div_iff₀ hPowEqPowAdd]
    calc E.Z * E.sc.e * E.sc.T ^ 2 * E.Z ^ k = E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = E.sc.e * E.sc.T ^ (k + 3) := by ring
      _ ≤ 1 := hEBound
  have hErrBound : (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2) = E.g.β * (E.Z * E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hkeyImpl (by linarith)
  have hlowImpl : rangeIoi_5 F.m' (E.coneAckMembershipNe F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2 ≤ conePairing F.B (normLeBoundedContinuousFunction F 0) := by
    have := (abs_le.1 hip).1
    linarith
  have hmul : (E.A : ℝ) * (rangeIoi_5 F.m' (E.coneAckMembershipNe F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2) ≤
      (E.A : ℝ) * conePairing F.B (normLeBoundedContinuousFunction F 0) := mul_le_mul_of_nonneg_left hlowImpl hToRealEqENNReal.le
  rw [hγ]
  nlinarith [hmul, hb, hErrBound]

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory

end
