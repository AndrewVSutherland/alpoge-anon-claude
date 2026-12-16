import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private theorem yIdentity_87 {n : Type} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace ∧ ((X * Y).trace = 0 → Y = 0) := by
  obtain ⟨m, v, hvImpl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.posSemidef
  have htermImpl : ∀ i, (vecMulVec (v i) (star (v i)) * Y).trace = star (v i) ⬝ᵥ Y *ᵥ v i := by
    intro i
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  have htrImpl : (X * Y).trace = ∑ i, star (v i) ⬝ᵥ Y *ᵥ v i := by
    rw [hvImpl, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => htermImpl i
  have hnn : ∀ i, 0 ≤ star (v i) ⬝ᵥ Y *ᵥ v i := fun i => hY.dotProduct_mulVec_nonneg _
  refine ⟨htrImpl ▸ Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [htrImpl, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  have topInProof_64 : ∀ i, Y *ᵥ v i = 0 := fun i =>
    hY.dotProduct_mulVec_zero_iff.mp (h0 i (Finset.mem_univ _))
  have hYX : Y * X = 0 := by
    rw [hvImpl, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    ext a b
    have := congrFun (topInProof_64 i) a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply, ← mul_assoc, ← Finset.sum_mul,
      this, zero_mul]
  have hXLeExp : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  calc Y = Y * X * X⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv X hXLeExp, Matrix.mul_one]
    _ = 0 := by rw [hYX, Matrix.zero_mul]

private theorem dEqZero_33 {p r : Type} [Fintype p] [Fintype r]
    {H : Matrix p p ℝ} (hH : H.PosDef) {D : Matrix p r ℝ} (hD : Dᵀ * H * D = 0) : D = 0 := by
  have hvImpl : ∀ x : r → ℝ, D *ᵥ x = 0 := by
    intro x
    by_contra hx
    have hpos := hH.dotProduct_mulVec_pos hx
    have hzeroImpl : star (D *ᵥ x) ⬝ᵥ H *ᵥ (D *ᵥ x) = x ⬝ᵥ (Dᵀ * H * D) *ᵥ x := by
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Dᵀ, vecMul_transpose]
    rw [hzeroImpl, hD, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  classical
  have := congrFun (hvImpl (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

theorem isHermitianIsHermitian : MatrixPosDefCondition_5 := by
  intro p r _ _ _ _ H A B hH zeroRe_2 hB
  have hHt : Hᵀ = H := by
    have h := hH.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have isIntegralInProof_181 : Aᵀ * H = H * A := by
    have h : (H * A)ᵀ = H * A := zeroRe_2
    rwa [transpose_mul, hHt] at h
  obtain ⟨G, hGdef⟩ : ∃ G, G = Bᵀ * H * B := ⟨_, rfl⟩
  have hG : G.PosDef := by
    have h := hH.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial, ← hGdef] at h
  have hIdealIdentityNotMem : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have evalRingHomInProof_6 : Gᵀ = G := by rw [hGdef, transpose_mul, transpose_mul, hHt, transpose_transpose, Matrix.mul_assoc]
  have hTransposeNonsingInvIdentity : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, evalRingHomInProof_6]
  obtain ⟨P, hPdef⟩ : ∃ P, P = continuousLinearMapProj H B := ⟨_, rfl⟩
  have hP : P = B * G⁻¹ * Bᵀ * H := by rw [hPdef, hGdef]; rfl
  rw [← hPdef]
  have logHeightInProof_11 : P * P = P := by
    calc P * P = B * (G⁻¹ * (Bᵀ * H * B)) * G⁻¹ * Bᵀ * H := by
          rw [hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [← hGdef, nonsing_inv_mul G hIdealIdentityNotMem, Matrix.mul_one, hP]
  have hMulIdentity_510 : Pᵀ * H = H * P := by
    rw [hP]
    simp only [transpose_mul, transpose_transpose, hHt, hTransposeNonsingInvIdentity, Matrix.mul_assoc]
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q, Q = 1 - P := ⟨_, rfl⟩
  rw [← hQEqAdd]
  have hMulIdentity_245 : Qᵀ * H = H * Q := by
    rw [hQEqAdd, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, hMulIdentity_510,
      Matrix.one_mul, Matrix.mul_one]
  have hAddBound_19 : Q * Q = Q := by
    calc Q * Q = 1 - P - P + P * P := by rw [hQEqAdd]; noncomm_ring
      _ = Q := by rw [logHeightInProof_11, hQEqAdd]; abel
  obtain ⟨D, denInProof_12⟩ : ∃ D, D = Q * A * B := ⟨_, rfl⟩
  have hY : Dᵀ * H * D = Bᵀ * H * A * Q * A * B := by
    calc Dᵀ * H * D = Bᵀ * Aᵀ * (Qᵀ * H) * Q * A * B := by
          rw [denInProof_12]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Aᵀ * H) * (Q * Q) * A * B := by rw [hMulIdentity_245]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * H * A * Q * A * B := by rw [isIntegralInProof_181, hAddBound_19]; simp only [Matrix.mul_assoc]
  have htrImpl : (P * A * Q * A).trace = (G⁻¹ * (Dᵀ * H * D)).trace := by
    rw [hY, hP, show B * G⁻¹ * Bᵀ * H * A * Q * A = B * (G⁻¹ * Bᵀ * H * A * Q * A) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hPosSemidefEqBy : (Dᵀ * H * D).PosSemidef := by
    have h := hH.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hnn, hzeroImpl⟩ := yIdentity_87 hG.inv hPosSemidefEqBy
  refine ⟨htrImpl ▸ hnn, fun h0 => ⟨G⁻¹ * Bᵀ * H * A * B, ?_⟩⟩
  have hD0 : D = 0 := dEqZero_33 hH (hzeroImpl (htrImpl ▸ h0))
  have hAB : A * B = P * A * B := by
    have h : (1 - P) * A * B = 0 := by rw [← hQEqAdd, ← denInProof_12, hD0]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  rw [hAB, hP]
  simp only [Matrix.mul_assoc]

end SiegelModularVarieties.SequenceOfBlowupsCondition
