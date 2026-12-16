module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.ProjectiveLinePoints.Matrix2
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixBound
public import P.ResidueConePoints.ProjectiveLinePoints.LabLeMass
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LastCasesCastSuccTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.LogZeroIsGaloisTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {lab : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : BinaryForms.Data w.W.M k}

theorem quantitativeEq_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {m : ℕ} (D₁ D₂ : BinaryForms.Data M m) (hg : D₁.g = D₂.g)
    (hz : D₁.z = D₂.z) (hR : D₁.R = D₂.R) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hg; cases hz; cases hR; rfl

open Classical in
theorem lastIdentity_2 (hI : MatrixLabSubmoduleSomeData w ω n T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B j lab b k V cN D)
    (h3 : 3 * τ ≤ matrixInProof_981)
    {t : ℝ} (ht1Impl : 1 ≤ t) (ht : t ≤ matrixInProof_20) {Θ : Type} [Fintype Θ] (Z : MixedSampleSpace → Θ) (hZImpl : IsUniformLocal Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : eventProbability (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ matrixInProof_981 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hMvPolynomialLeMax : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsIntegerStepWithin y (matrixInProof_105 matrixInProof_20 T) ∧ dist y (t.toNNReal • entropyFiltration w.W Z) ≤ 3 ∧
      radius y ^ 2 ≤ matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ∧
      ∀ supportMonomialData_12 : BinaryForms.Data w.W.M (k + 1), (∀ v : Fin k, supportMonomialData_12.g v.castSucc = D.g v) →
        (∀ v : Fin k, supportMonomialData_12.z v.castSucc = D.z v) → (∀ v : Fin k, supportMonomialData_12.R v.castSucc = D.R v) →
        supportMonomialData_12.g (Fin.last k) = BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint L) → supportMonomialData_12.z (Fin.last k) = y →
        supportMonomialData_12.R (Fin.last k) = matrixInProof_105 matrixInProof_20 T →
        2 * k * rangeIoiInr n b j lab A₀ t -
            matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          radius (supportMonomialData_12.saturatedFiltration.fiber (0, 1)) ^ 2 - radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
  classical
  have hT := hI.hT
  have hk0Impl : 0 < k := by have := hI.hk; omega
  have hValueEqZero_15 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have hSubMemPow : ε < 1 := by
    by_contra h
    push_neg at h
    have h1 := hI.hε
    nlinarith
  have hLeTransIdentity_2 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (hI.hlab ⟨0, hk0Impl⟩) hSubMemPow
    obtain ⟨E, hE⟩ := hI.submoduleZMod_7 P hP
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨y, hyf, hyI, hyh, hdy, hAlgebraicNumbersDivisibility, hny⟩ := matrixBound_89 w hI.hT hI.hMatrixBound_4 hI.hAlgebraMapLeT ht1Impl ht Z hZImpl hΘ
  have hMatrixCardEqBy : 0 ≤ matrixCard_3 matrixInProof_20 T matrixInProof_981 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold matrixCard_3 binEntropyBound; positivity
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by linarith [hI.hMatrixBound_4]
  refine ⟨y, hyI, hdy, ?_, ?_⟩
  · unfold matrixCard_2
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * T := by
      have : 0 ≤ e₁ + 3 := by linarith
      have : (0 : ℝ) ≤ T := by linarith
      positivity
    linarith
  intro supportMonomialData_12 hDiscrEqOne hzDImpl hRD hgl hzlImpl lastInProof_6
  have hMatrixLeR := hI.hMatrixLeR
  have hR1 : 1 ≤ R := by nlinarith [sq_nonneg (matrixInProof_20 * T)]
  have hB0 : 0 ≤ B := (ZeroFreeHalfPlane.Field.Ext.heightNonneg _ (hI.hfin ⟨0, hk0Impl⟩)).trans (hI.hD ⟨0, hk0Impl⟩)
  have hComputableGt : (Fintype.card w.D : ℝ) ≤ T := by
    have h1 := hI.hcard
    have h2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
      exact_mod_cast Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))
    have h3 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hR₁ : (matrixInProof_105 matrixInProof_20 T : ℝ) ≤ R := by
    unfold matrixInProof_105
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ matrixInProof_20 ^ 2 * T ^ 2 by positivity)
    linarith
  have hHeightIdentity_3 : w.heightImpl y ≤ R := by linarith
  obtain ⟨E₁, hCastSuccEqMatrix, lastInProof_10, hCastSuccIdentity_3, hLast_2, hLast_4, hLast_3, hexc⟩ :=
    castSuccEqMatrix w cN D hI.hg hI.hfin hI.hT hI.hk hR1 hB0 hI.hR hI.hD hI.differentiableOnEqExp hI.hAlgebraMapLeT hComputableGt hI.hΛ y hyf hyI hR₁ hHeightIdentity_3
  obtain ⟨-, htrImpl⟩ := primesOnePoint w ω hI.hω E₁
  have hallImpl := TotalDegreeRegularCondition.inductionOnEmptyMem ω Finset.univ (fun _ => ε) _ fun v _ => hI.hlab v
  have hc := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hI.hInjectiveGt hallImpl) htrImpl
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, errInProof_14, ⟨hLast, distPolynomialIdentity⟩, hCore_32⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.hInjectiveGt
      unfold TotalDegreeRegularCondition.EvalGtNcardCondition at h
      exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
    nlinarith)
  have hPrimesEqMemCoe : P ∈ w.submoduleAddSubmonoid := hI.hω errInProof_14
  obtain ⟨optionInProof_2, idealSpan_49⟩ := hI.submoduleZMod_7 P errInProof_14
  have key := labLeMass hI h3 errInProof_14 optionInProof_2 idealSpan_49 hLast (fun v => distPolynomialIdentity v (Finset.mem_univ v) optionInProof_2 idealSpan_49) ht1Impl ht Z
    hZImpl hΘ κ hκ A₀ hMvPolynomialLeMax hA E₁ hCastSuccEqMatrix lastInProof_10 hCastSuccIdentity_3 (by rw [hLast_4]; exact hAlgebraicNumbersDivisibility P hPrimesEqMemCoe)
    (fun hP nd hnd mulLeAdd z hz s p hp => hCore_32 hP nd hnd mulLeAdd z hz s p hp)
  have hEqImpl : E₁.toData = supportMonomialData_12 := by
    apply quantitativeEq_2
    · funext v
      induction v using Fin.lastCases with
      | last => rw [E₁.cast, lastInProof_10, hgl, toFMatrix]
      | cast v => rw [E₁.cast, hCastSuccEqMatrix, hDiscrEqOne, hI.hg]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [hLast_4, hzlImpl]
      | cast v => rw [hCastSuccIdentity_3, hzDImpl]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [hLast_3, lastInProof_6]
      | cast v => rw [hLast_2, hRD]
  have hh : E₁.h w.W.mass = supportMonomialData_12.saturatedFiltration := by rw [← hEqImpl]
  rw [hh] at key
  exact key

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LastCasesCastSuccTheory
