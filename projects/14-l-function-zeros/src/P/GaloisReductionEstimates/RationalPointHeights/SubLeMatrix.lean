module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem LamDenseIsDenseLamData.subLeMatrix_7 {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData h c p) {F z p₂ y₂ : h.W.M.F}
    (t ρ : ℝ≥0) (hρ : 0 < ρ) (hF : F.firstMoment = 0) (hz : z.firstMoment = 0) (hp₂ : p₂.firstMoment = 0) (hy₂ : y₂.firstMoment = 0) :
    S.b p₂ (S.isUnitIffEval (t • F)) - S.b y₂ (S.isUnitIffEval (t • F)) ≤
      t * (conePairing z F + radius z ^ 2 / (2 * ρ)) + t * radius F * (dist p₂ (z ⊞₂ ρ • F) + dist y₂ (ρ • F)) := by
  have hn : S.integralIdentity (S.isUnitIffEval (t • F)) = 0 := (S.surjectiveIffValuation.integralIdentityIdentity (t • F) (t • F)).2.1
  have htF : (t • F).firstMoment = 0 := by rw [ArithmeticProofFramework.L2Filtration.mulIdentity_2, hF, mul_zero]
  have toWInProof : (ρ • F).firstMoment = 0 := by rw [ArithmeticProofFramework.L2Filtration.mulIdentity_2, hF, mul_zero]
  have iooCarrier_4 : (z ⊞₂ ρ • F).firstMoment = 0 := by rw [ArithmeticProofFramework.L2Filtration.addIdentity, hz, toWInProof, add_zero]
  have hdn : dist (S.isUnitIffEval (t • F)) L2Point.o = t * radius F := by
    have h0 := S.surjectiveIffValuation.distIdentity_5 (t • F)
    rw [ZeroFreeHalfPlane.xIdentity_3 htF, valuationIdentity_3] at h0
    exact h0
  have e1 : |S.b p₂ (S.isUnitIffEval (t • F)) - S.b (z ⊞₂ ρ • F) (S.isUnitIffEval (t • F))| ≤
      dist p₂ (z ⊞₂ ρ • F) * (t * radius F) := by
    rw [← hdn]; exact ZeroFreeHalfPlane.subLeDist_6 S.surjectiveIffValuation hp₂ iooCarrier_4 hn
  have e2 : |S.b y₂ (S.isUnitIffEval (t • F)) - S.b (ρ • F) (S.isUnitIffEval (t • F))| ≤ dist y₂ (ρ • F) * (t * radius F) := by
    rw [← hdn]; exact ZeroFreeHalfPlane.subLeDist_6 S.surjectiveIffValuation hy₂ toWInProof hn
  have e3Impl : S.b (z ⊞₂ ρ • F) (S.isUnitIffEval (t • F)) ≤ radius (z ⊞₂ ρ • F) * (t * radius F) := by
    have h0 := S.surjectiveIffValuation.distBound_13 (z ⊞₂ ρ • F) (S.isUnitIffEval (t • F))
    rw [ZeroFreeHalfPlane.xIdentity_3 iooCarrier_4] at h0
    rw [← hdn]
    exact (le_abs_self _).trans h0
  have e4 : (ρ : ℝ) * (t * radius F ^ 2) ≤ S.b (ρ • F) (S.isUnitIffEval (t • F)) := by
    have h0 := (S.surjectiveIffValuation.matrixEqDist (ρ • F) (t • F)).1
    rw [ZeroFreeHalfPlane.xIdentity_3 toWInProof, ZeroFreeHalfPlane.xIdentity_3 htF, matrixIdentity_4, matrixIdentity_2, matrixEqPow] at h0
    exact h0
  have e5 : radius (z ⊞₂ ρ • F) ^ 2 = radius z ^ 2 + (ρ : ℝ) ^ 2 * radius F ^ 2 + 2 * ρ * conePairing z F := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2]
    ring
  have hLamBound_4 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have e6 : radius F * radius (z ⊞₂ ρ • F) ≤ ρ * radius F ^ 2 + conePairing z F + radius z ^ 2 / (2 * ρ) := by
    have hsq := sq_nonneg ((ρ : ℝ) * radius F - radius (z ⊞₂ ρ • F))
    have hr : (ρ : ℝ) * (ρ * radius F ^ 2 + conePairing z F + radius z ^ 2 / (2 * ρ)) =
        ρ ^ 2 * radius F ^ 2 + ρ * conePairing z F + radius z ^ 2 / 2 := by
      field_simp
    have key : (ρ : ℝ) * (radius F * radius (z ⊞₂ ρ • F)) ≤
        (ρ : ℝ) * (ρ * radius F ^ 2 + conePairing z F + radius z ^ 2 / (2 * ρ)) := by
      rw [hr]
      nlinarith [hsq, e5]
    exact le_of_mul_le_mul_left key hLamBound_4
  have e7Impl := mul_le_mul_of_nonneg_left e6 t.2
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, e3Impl, e4, e7Impl]

end ArtinLSeries
