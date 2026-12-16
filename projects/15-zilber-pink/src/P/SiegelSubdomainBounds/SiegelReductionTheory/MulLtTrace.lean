import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.SIdentityIsUnitIffNeZero
import P.SiegelSubdomainBounds.SiegelReductionTheory.AddIdentity
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.PrimeCharPCondition_10
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

lemma traceEqZero_22 {g : ℕ} (J W : matrixSymplecticGroup g ℝ) (hJImpl : J * J = -1)
    (hW : J * W = -(W * J)) : W.trace = 0 := by
  have h1 : (W * J * J).trace = -W.trace := by
    rw [Matrix.mul_assoc, hJImpl, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h2 : (W * J * J).trace = W.trace := by
    rw [Matrix.trace_mul_comm (W * J) J, ← Matrix.mul_assoc, hW, Matrix.neg_mul,
      Matrix.mul_assoc, hJImpl, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  linarith

lemma tracePos_9 {n : Type} [Fintype n] [DecidableEq n]
    (Z P : Matrix n n ℝ) (hP : P.PosDef) (hZImpl : Z ≠ 0) : 0 < (Z * P * Zᵀ).trace := by
  have key : ∀ i, (Z * P * Zᵀ).diag i = Z i ⬝ᵥ (P *ᵥ Z i) := fun i => by
    simp [Matrix.diag, Matrix.mul_mul_apply]
  obtain ⟨i, hi⟩ : ∃ i, Z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hZImpl (funext h)
  unfold Matrix.trace
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [key]
    by_cases hj : Z j = 0
    · simp [hj]
    · simpa using (hP.dotProduct_mulVec_pos hj).le
  · rw [key]
    simpa using hP.dotProduct_mulVec_pos hi

open scoped MatrixOrder in
lemma tracePos_8 {g : ℕ} (Q Y P : matrixSymplecticGroup g ℝ) (hQ : Q.PosDef) (hP : P.PosDef)
    (hMulIdentity_19 : Q * Y = Yᵀ * Q) (hY : Y ≠ 0) : 0 < (Y * Y * (P * Q)).trace := by
  obtain ⟨C, hC⟩ : ∃ C : matrixSymplecticGroup g ℝ, Q = Cᵀ * C := by
    refine ⟨CFC.sqrt Q, ?_⟩
    have h0 : 0 ≤ Q := hQ.posSemidef.nonneg
    have hs : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      have := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [hs, CFC.sqrt_mul_sqrt_self Q h0]
  have hAddEqAbsNonneg : C * Y ≠ 0 := by
    intro h
    apply hY
    have hMulEqMatrix_12 : Q * Y = 0 := by rw [hC, Matrix.mul_assoc, h, Matrix.mul_zero]
    have hu := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
    calc Y = Q⁻¹ * Q * Y := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, hMulEqMatrix_12, Matrix.mul_zero]
  have e : (Y * Y * (P * Q)).trace = (C * Y * P * (C * Y)ᵀ).trace := by
    rw [show Y * Y * (P * Q) = (Y * Y * P) * Q by noncomm_ring,
      Matrix.trace_mul_comm (Y * Y * P) Q,
      show Q * (Y * Y * P) = (Q * Y) * Y * P by noncomm_ring, hMulIdentity_19, hC, Matrix.transpose_mul,
      show Yᵀ * (Cᵀ * C) * Y * P = (Yᵀ * Cᵀ) * (C * Y * P) by noncomm_ring,
      Matrix.trace_mul_comm (Yᵀ * Cᵀ) (C * Y * P)]
  rw [e]
  exact tracePos_9 (C * Y) P hP hAddEqAbsNonneg

lemma traceIdentity_56 {g : ℕ} (J₀ J Y N : matrixSymplecticGroup g ℝ) (hJ₀ : J₀ * J₀ = -1)
    (hanti : J₀ * Y + Y * J₀ = 0) (hrel : J * (1 + Y) = (1 + Y) * J₀)
    (hMN : (1 - Y * Y) * N = 1) (hNM : N * (1 - Y * Y) = 1) :
    -(J₀ * J).trace = (2 * g : ℝ) + 2 * (Y * Y * N).trace := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hMulIdentity_129 : J₀ * (Y * Y) = Y * Y * J₀ := by
    calc J₀ * (Y * Y) = J₀ * Y * Y := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * Y := by rw [hJY]
      _ = -(Y * (J₀ * Y)) := by noncomm_ring
      _ = -(Y * -(Y * J₀)) := by rw [hJY]
      _ = Y * Y * J₀ := by noncomm_ring
  have argumentInProof_8 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    calc J₀ * (1 - Y * Y) = J₀ - J₀ * (Y * Y) := by noncomm_ring
      _ = J₀ - Y * Y * J₀ := by rw [hMulIdentity_129]
      _ = (1 - Y * Y) * J₀ := by noncomm_ring
  have hJEqVolume : J₀ * N = N * J₀ := by
    calc J₀ * N = (N * (1 - Y * Y)) * J₀ * N := by rw [hNM, Matrix.one_mul]
      _ = N * ((1 - Y * Y) * J₀) * N := by noncomm_ring
      _ = N * (J₀ * (1 - Y * Y)) * N := by rw [argumentInProof_8]
      _ = N * J₀ * ((1 - Y * Y) * N) := by noncomm_ring
      _ = N * J₀ := by rw [hMN, Matrix.mul_one]
  have hJImpl : J = (1 + Y) * J₀ * (1 - Y) * N := by
    calc J = J * ((1 - Y * Y) * N) := by rw [hMN, Matrix.mul_one]
      _ = J * (1 + Y) * (1 - Y) * N := by noncomm_ring
      _ = (1 + Y) * J₀ * (1 - Y) * N := by rw [hrel]
  have hAddEqMul_5 : J₀ * (1 + Y) = (1 - Y) * J₀ := by
    calc J₀ * (1 + Y) = J₀ + (J₀ * Y + Y * J₀) - Y * J₀ := by noncomm_ring
      _ = (1 - Y) * J₀ := by rw [hanti]; noncomm_ring
  have key : J₀ * J = -((1 - Y * Y) * N + Y * Y * N + Y * Y * N - Y * N - Y * N) := by
    rw [hJImpl]
    calc J₀ * ((1 + Y) * J₀ * (1 - Y) * N) = (J₀ * (1 + Y)) * J₀ * (1 - Y) * N := by noncomm_ring
      _ = (1 - Y) * (J₀ * J₀) * (1 - Y) * N := by rw [hAddEqMul_5]; noncomm_ring
      _ = _ := by rw [hJ₀]; noncomm_ring
  have hTraceIdentity : (Y * N).trace = 0 := by
    refine traceEqZero_22 J₀ (Y * N) hJ₀ ?_
    calc J₀ * (Y * N) = (J₀ * Y) * N := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * N := by rw [hJY]
      _ = -(Y * (J₀ * N)) := by noncomm_ring
      _ = -(Y * (N * J₀)) := by rw [hJEqVolume]
      _ = -(Y * N * J₀) := by noncomm_ring
  rw [key, Matrix.trace_neg, neg_neg, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, hMN, Matrix.trace_one, hTraceIdentity]
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

lemma mulLtTrace {g : ℕ} (τ₀ τ : Pt g) (h₀ : τ₀ ∈ pNeEval g) (h : τ ∈ pNeEval g)
    (hNeInProof : τ ≠ τ₀) : (2 * g : ℝ) < -(ofRealIdentity τ₀ * ofRealIdentity τ).trace := by
  obtain ⟨mvPowerSeries_50, mvPowerSeries_48, sumCondition_6, -⟩ := sIdentityIsUnitIffNeZero g τ₀ h₀
  obtain ⟨hPowEqLeRfl_10, hAddIdentity_462, hAddIdentity_463, -⟩ := addIdentity_50 g τ₀ h₀
  obtain ⟨hSymplecticGroup_5, hCoefficientNorm_7, inrInProof_38, -⟩ := (coefficientNormInProof_2 g).1 τ₀ h₀
  have hsdImpl : co τ₀ τ ∈ metricStrictBound τ₀ := (mvPowerSeries_50 τ h).1
  have hus : grpOverComplexOrder τ₀ (co τ₀ τ) = τ := (mvPowerSeries_50 τ h).2
  obtain ⟨hNoncommRing, hNoncommRing_2⟩ := hPowEqLeRfl_10 (co τ₀ τ) hsdImpl.1
  obtain ⟨hrel, hR⟩ := hAddIdentity_463 (co τ₀ τ) hsdImpl
  rw [hus] at hrel
  unfold matrixInProof_17 at hR inrInProof_38
  have hanti : ofRealIdentity τ₀ * complexOrderIsSymm τ₀ (co τ₀ τ) + complexOrderIsSymm τ₀ (co τ₀ τ) * ofRealIdentity τ₀ = 0 := by
    simpa [normLeSingle, LinearMap.mem_ker] using hNoncommRing_2
  have hY0Impl : complexOrderIsSymm τ₀ (co τ₀ τ) ≠ 0 := by
    intro hY
    have hz : complexOrderIsSymm τ₀ 0 = 0 := by ext i j; simp [complexOrderIsSymm, xiImpl]
    obtain ⟨s', -, huniq⟩ := hAddIdentity_462 0 (Submodule.zero_mem _) (by simp [SubringIsHomogeneousOneData])
    have hs0 : co τ₀ τ = 0 :=
      (huniq _ ⟨hsdImpl.1, hY⟩).trans (huniq 0 ⟨Matrix.isSymm_zero, hz⟩).symm
    apply hNeInProof
    calc τ = grpOverComplexOrder τ₀ (co τ₀ τ) := hus.symm
      _ = grpOverComplexOrder τ₀ (co τ₀ τ₀) := by rw [hs0, sumCondition_6]
      _ = τ₀ := (mvPowerSeries_50 τ₀ h₀).2
  generalize complexOrderIsSymm τ₀ (co τ₀ τ) = Y at hNoncommRing hanti hrel hR hY0Impl
  generalize ofRealIdentity τ₀ = J₀ at hSymplecticGroup_5 hCoefficientNorm_7 hanti hrel hR inrInProof_38 ⊢
  generalize ofRealIdentity τ = J at hrel ⊢
  generalize hQEqAdd : -(Matrix.J (Fin g) ℝ * J₀) = Q₀ at hR inrInProof_38
  have hMulIdentity_19 : Q₀ * Y = Yᵀ * Q₀ := by
    have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
    have hMatrixIdentity_159 : Matrix.J (Fin g) ℝ * Y = -(Yᵀ * Matrix.J (Fin g) ℝ) :=
      eq_neg_of_add_eq_zero_right hNoncommRing
    rw [← hQEqAdd]
    calc -(Matrix.J (Fin g) ℝ * J₀) * Y = -(Matrix.J (Fin g) ℝ * (J₀ * Y)) := by noncomm_ring
      _ = -(Matrix.J (Fin g) ℝ * -(Y * J₀)) := by rw [hJY]
      _ = (Matrix.J (Fin g) ℝ * Y) * J₀ := by noncomm_ring
      _ = -(Yᵀ * Matrix.J (Fin g) ℝ) * J₀ := by rw [hMatrixIdentity_159]
      _ = Yᵀ * -(Matrix.J (Fin g) ℝ * J₀) := by noncomm_ring
  have hIsUnitIdentity_11 : IsUnit (Q₀ * (1 - Y * Y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  have hNM : ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) * (1 - Y * Y) = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hIsUnitIdentity_11]
  have hMN : (1 - Y * Y) * ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) = 1 := mul_eq_one_comm.1 hNM
  have e := traceIdentity_56 J₀ J Y _ hSymplecticGroup_5 hanti hrel hMN hNM
  have hpos := tracePos_8 Q₀ Y _ inrInProof_38 hR.inv hMulIdentity_19 hY0Impl
  linarith

end SiegelModularVarieties.PrimeCharPCondition_10
