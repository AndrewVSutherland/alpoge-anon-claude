module
public import P.ResidueConePoints.ProjectiveLinePoints.LastIdentity
public import P.RationalPointApproximation.FamilyResidueBounds.PowBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {lab : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : BinaryForms.Data w.W.M k}

open Classical in
theorem matrixLeLab_2 (hI : MatrixLabSubmoduleSomeData w ω n T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B j lab b k V cN D)
    (h3 : 3 * τ ≤ matrixInProof_981)
    {t : ℝ} (ht1Impl : 1 ≤ t) (ht : t ≤ matrixInProof_20) {Θ : Type} [Fintype Θ] (Z : MixedSampleSpace → Θ) (hZImpl : IsUniformLocal Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : eventProbability (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ matrixInProof_981 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hMvPolynomialLeMax : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsIntegerStepWithin y (matrixInProof_105 matrixInProof_20 T) ∧ dist y (t.toNNReal • entropyFiltration w.W Z) ≤ 3 ∧
      k * rangeIoiInr n b j lab A₀ t - 2 * matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.saturatedFiltration.matrixLimUnder (BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint L)) y (matrixInProof_105 matrixInProof_20 T) := by
  obtain ⟨y, hyI, distInProof_13, hynImpl, hSphereMembership⟩ := LastCasesCastSuccTheory.lastIdentity_2 hI h3 ht1Impl ht Z hZImpl hΘ κ hκ A₀ hMvPolynomialLeMax hA
  refine ⟨y, hyI, distInProof_13, ?_⟩
  have hap : ∀ v, D.g v 0 0 * BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint L) 0 1 ≠
      D.g v 0 1 * BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint L) 0 0 := by
    intro v
    simp [hI.hg v, toF, matrixInProof_31, BinaryForms.toZeroMatrix, Matrix.map_apply]
  let supportMonomialData_12 : BinaryForms.Data w.W.M (k + 1) :=
    { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (BinaryForms.toZeroMatrix OnePoint.infty)
      det := fun v => by
        induction v using Fin.lastCases with
        | last => simp [BinaryForms.toZeroMatrix, Matrix.det_fin_two]
        | cast v => simpa using D.det v
      pairwise_point_ne := fun v u hvu => by
        induction v using Fin.lastCases with
        | last =>
          induction u using Fin.lastCases with
          | last => exact absurd rfl hvu
          | cast u =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h
            exact hap u (by linear_combination -h)
        | cast v =>
          induction u using Fin.lastCases with
          | last => simpa using hap v
          | cast u =>
            simp only [Fin.snoc_castSucc]
            exact D.pairwise_point_ne fun h => hvu (by rw [h])
      z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
      R := Fin.snoc (α := fun _ => ℕ) D.R (matrixInProof_105 matrixInProof_20 T)
      int := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyI
        | cast v => simpa using D.int v }
  have hp : ((0 : L), (1 : L)) ≠ 0 := by simp
  have hci := lastBound_2 D supportMonomialData_12 (fun v => by simp [supportMonomialData_12]) (fun v => by simp [supportMonomialData_12])
    (fun v => by simp [supportMonomialData_12]) hp
  have hg := hSphereMembership supportMonomialData_12 (fun v => by simp [supportMonomialData_12]) (fun v => by simp [supportMonomialData_12]) (fun v => by simp [supportMonomialData_12])
    (by simp [supportMonomialData_12]) (by simp [supportMonomialData_12]) (by simp [supportMonomialData_12])
  have hgl : supportMonomialData_12.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty := by simp [supportMonomialData_12]
  have hzlImpl : supportMonomialData_12.z (Fin.last k) = y := by simp [supportMonomialData_12]
  have lastInProof_6 : supportMonomialData_12.R (Fin.last k) = matrixInProof_105 matrixInProof_20 T := by simp [supportMonomialData_12]
  rw [hgl, hzlImpl, lastInProof_6] at hci
  have hy0 : 0 ≤ radius y ^ 2 := sq_nonneg _
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
