import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.SIdentityIsUnitIffNeZero
import P.SiegelSubdomainBounds.SiegelReductionTheory.AddIdentity
import P.SiegelSubdomainBounds.SiegelReductionTheory.MulIdentityConjTransposeEq
set_option autoImplicit false

namespace SiegelModularVarieties
open Matrix Polynomial

section Algebra
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma aevalIdentity_699 (M : Matrix n n ℝ) (h : IsUnit M.det) :
    ∃ p : ℝ[X], M⁻¹ = aeval M p := by
  have hc : M.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have hdetImpl := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, mul_zero] at hdetImpl
    exact h.ne_zero hdetImpl
  have h2 : aeval M (X * M.charpoly.divX + C (M.charpoly.coeff 0)) = 0 := by
    rw [X_mul_divX_add]; exact Matrix.aeval_self_charpoly M
  simp only [map_add, map_mul, aeval_X, aeval_C] at h2
  refine ⟨-C (M.charpoly.coeff 0)⁻¹ * M.charpoly.divX, Matrix.inv_eq_right_inv ?_⟩
  rw [map_mul, map_neg, aeval_C, Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul,
    mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left h2, Algebra.algebraMap_eq_smul_one, smul_neg,
    neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma aevalMemV_5 (V : Submodule ℝ (Matrix n n ℝ)) {J₀ Y : Matrix n n ℝ}
    (hbrImpl : ∀ a ∈ V, ∀ b ∈ V, a * b - b * a ∈ V) (hJImpl : ∀ a ∈ V, J₀ * a - a * J₀ ∈ V)
    (hY : Y ∈ V) (hanti : J₀ * Y + Y * J₀ = 0) (p : ℝ[X]) : Y * aeval Y p * J₀ ∈ V := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hpowImpl : ∀ k : ℕ, Y ^ (k + 1) * J₀ ∈ V := by
    intro k
    induction k with
    | zero =>
      have h := hJImpl Y hY
      rw [hJY, ← neg_add', ← two_smul ℝ, ← smul_neg] at h
      simpa using (V.smul_mem_iff two_ne_zero).mp h
    | succ k ih =>
      have h := hbrImpl Y hY _ ih
      have hc : Y ^ (k + 1) * J₀ * Y = -(Y ^ (k + 2) * J₀) := by
        rw [mul_assoc, hJY, mul_neg, ← mul_assoc, ← pow_succ]
      rw [hc, sub_neg_eq_add, ← mul_assoc, ← pow_succ', ← two_smul ℝ] at h
      exact (V.smul_mem_iff two_ne_zero).mp h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul]; exact V.add_mem hp hq
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      smul_mul_assoc, ← pow_succ']
    exact V.smul_mem a (hpowImpl k)


private lemma mulIdentity_1198 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) : J₀ * (1 - Y * Y)⁻¹ = (1 - Y * Y)⁻¹ * J₀ := by
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hWr : W * (1 - Y * Y) = 1 := nonsing_inv_mul _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hMulIdentity_129 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hJY, neg_mul, mul_assoc, hJY, mul_neg,
      neg_neg, mul_assoc]
  calc J₀ * W = W * (1 - Y * Y) * J₀ * W := by rw [hWr, one_mul]
    _ = W * (J₀ * (1 - Y * Y)) * W := by rw [hMulIdentity_129]; simp only [mul_assoc]
    _ = W * J₀ * ((1 - Y * Y) * W) := by simp only [mul_assoc]
    _ = W * J₀ := by rw [hWl, mul_one]

private lemma subEqAdd_9 {J J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJImpl : J * (1 + Y) = (1 + Y) * J₀) (hu : IsUnit (1 - Y * Y).det) :
    J - J₀ = (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ := by
  have hPullIdentity_3 := mulIdentity_1198 hanti hu
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have e1 : J = (1 + Y) * (J₀ * (1 - Y)) * W := by
    calc J = J * ((1 + Y) * (1 - Y) * W) := by
          rw [show (1 + Y) * (1 - Y) = 1 - Y * Y by noncomm_ring, hWl, mul_one]
      _ = J * (1 + Y) * (1 - Y) * W := by simp only [mul_assoc]
      _ = (1 + Y) * (J₀ * (1 - Y)) * W := by rw [hJImpl]; simp only [mul_assoc]
  have e2 : J₀ * (1 - Y) = (1 + Y) * J₀ := by
    rw [mul_sub, mul_one, hJY, add_mul, one_mul, sub_neg_eq_add]
  have e3Impl : (1 + Y) * ((1 + Y) * J₀) * W - J₀ =
      (1 + Y) * ((1 + Y) * J₀) * W - (1 - Y * Y) * W * J₀ := by rw [hWl, one_mul]
  rw [e1, e2, e3Impl, mul_assoc (1 + Y) _ W, mul_assoc (1 + Y) J₀ W, hPullIdentity_3, two_smul]
  noncomm_ring

private lemma addEqMul_66 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) (hu : IsUnit (1 - Y * Y).det) :
    (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ +
        J₀ * ((2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀) * J₀ =
      (2 : ℝ) • ((2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀) := by
  have hPullIdentity_3 := mulIdentity_1198 hanti hu
  set W := (1 - Y * Y)⁻¹
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hY' : ∀ X, J₀ * (Y * X) = -(Y * (J₀ * X)) := fun X => by
    rw [← mul_assoc, hJY, neg_mul, mul_assoc]
  have hW' : ∀ X, J₀ * (W * X) = W * (J₀ * X) := fun X => by
    rw [← mul_assoc, hPullIdentity_3, mul_assoc]
  simp only [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hY', hW', hJ₀,
    mul_neg, neg_mul, neg_neg, mul_one, smul_add, smul_neg]
  module

private lemma addEqZero_36 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) :
    J₀ * ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) + (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀ = 0 := by
  have hPullIdentity_3 := mulIdentity_1198 hanti hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hJY, neg_mul, mul_assoc,
    hPullIdentity_3, mul_assoc, ← smul_add, neg_add_cancel, smul_zero]

private lemma mulIdentity_1113 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) : J₀ * (Y * J₀) - Y * J₀ * J₀ = (2 : ℝ) • Y := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [← mul_assoc, hJY, neg_mul, mul_assoc, hJ₀, two_smul]; noncomm_ring

end Algebra

variable {g : ℕ}


private lemma mulMemSubmodule_19 {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ) :
    ∀ Y ∈ submoduleInProof_2 𝔩, ofRealIdentity τ * Y - Y * ofRealIdentity τ ∈ submoduleInProof_2 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have := add_mem hx hy
    rwa [show ofRealIdentity τ * x - x * ofRealIdentity τ + (ofRealIdentity τ * y - y * ofRealIdentity τ) = ofRealIdentity τ * (x + y) - (x + y) * ofRealIdentity τ by
      noncomm_ring] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at this

private lemma matrixIsSymm_19 {τ : Pt g} (hτ : τ ∈ pNeEval g) {Y : matrixSymplecticGroup g ℝ} (hY : SubringIsHomogeneousOneData Y)
    (hanti : ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0) : (matrixInProof_17 τ * Y).IsSymm := by
  obtain ⟨-, hC, -⟩ := (coefficientNormInProof_2 g).1 τ hτ
  unfold SubringIsHomogeneousOneData at hY hC
  have hTendstoIdentity_2 : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left hY
  have hCt : (ofRealIdentity τ)ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * ofRealIdentity τ) := eq_neg_of_add_eq_zero_left hC
  have hClosedBallMembership_2 : Y * ofRealIdentity τ = -(ofRealIdentity τ * Y) := eq_neg_of_add_eq_zero_right hanti
  unfold IsSymm matrixInProof_17
  rw [transpose_mul, transpose_neg, transpose_mul, J_transpose]
  calc Yᵀ * -((ofRealIdentity τ)ᵀ * -J (Fin g) ℝ) = Yᵀ * ((ofRealIdentity τ)ᵀ * J (Fin g) ℝ) := by simp
    _ = -(Yᵀ * J (Fin g) ℝ * ofRealIdentity τ) := by rw [hCt]; noncomm_ring
    _ = J (Fin g) ℝ * (Y * ofRealIdentity τ) := by rw [hTendstoIdentity_2]; noncomm_ring
    _ = -(J (Fin g) ℝ * ofRealIdentity τ) * Y := by rw [hClosedBallMembership_2]; noncomm_ring

theorem coefficientNormHsDef : LieSubmoduleSubmoduleCondition_5 := by
  intro g 𝔩 τ₀ hN τ hτ
  have isSymmInProof_32 : τ₀ ∈ pNeEval g := hN.1
  obtain ⟨hCoefficientNorm_9, hCoefficientNorm_6, hQ, -⟩ := (coefficientNormInProof_2 g).1 τ₀ isSymmInProof_32
  obtain ⟨hs, hunImpl⟩ := (sIdentityIsUnitIffNeZero g τ₀ isSymmInProof_32).1 τ hτ
  have h7 := addIdentity_50 g τ₀ isSymmInProof_32
  set s := co τ₀ τ with hs_defImpl
  set Y := complexOrderIsSymm τ₀ s with hKAlgebraMap
  have hsymm : s.IsSymm := hs.1
  obtain ⟨hNoncommRing, hHsymm_2⟩ := h7.1 s hsymm
  have hanti : ofRealIdentity τ₀ * Y + Y * ofRealIdentity τ₀ = 0 := by simpa [normLeSingle] using hHsymm_2
  obtain ⟨hint, hpos⟩ := h7.2.2.1 s hs
  rw [hunImpl] at hint
  have sliceInProof_18 : s ∈ slice 𝔩 τ₀ ↔ Y ∈ submoduleInProof_2 𝔩 := by
    rw [((h7.2.2.2 𝔩 hN).1 s)]; simp [hsymm, hKAlgebraMap]
  have hu : IsUnit (1 - Y * Y).det := by
    have := hpos.det_pos.ne'
    rw [det_mul] at this
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul this)
  have hbrImpl := ((analyticAtValuationSubring g).2.2 𝔩).2.2.1
  have hJImpl := mulMemSubmodule_19 hN
  have hD := subEqAdd_9 hanti hint hu
  rw [sliceInProof_18]
  simp only [submoduleSubmodule, Set.mem_ofPred_eq, hτ, true_and, hD]
  constructor
  · intro hmem
    have hconj := (submoduleInProof_102 g 𝔩 τ₀ hN).1 _ hmem
    have h1 := addEqMul_66 hanti hCoefficientNorm_9 hu
    have hSubmoduleEqBy_60 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * ofRealIdentity τ₀ ∈ submoduleInProof_2 𝔩 := by
      have := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ hmem hconj)
      rw [h1, smul_smul] at this
      simpa using this
    have ha₁ := addEqZero_36 hanti hu
    have hCoeffMemExpBound_2 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ ∈ submoduleInProof_2 𝔩 := by
      have := hJImpl _ hSubmoduleEqBy_60
      rw [mulIdentity_1113 ha₁ hCoefficientNorm_9] at this
      simpa using (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
    obtain ⟨q, hq⟩ := mulIdentityConjTransposeEq (idealMvPowerSeries_2 g) (matrixInProof_17 τ₀) Y hQ (matrixIsSymm_19 isSymmInProof_32 hNoncommRing hanti) hpos
    have hAddEqZero_10 : Y * ofRealIdentity τ₀ ∈ submoduleInProof_2 𝔩 := by
      have := aevalMemV_5 _ hbrImpl hJImpl hCoeffMemExpBound_2 ha₁ q
      rwa [← hq] at this
    have := hJImpl _ hAddEqZero_10
    rw [mulIdentity_1113 hanti hCoefficientNorm_9] at this
    exact (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
  · intro hmem
    obtain ⟨p, hp⟩ := aevalIdentity_699 _ hu
    have := aevalMemV_5 _ hbrImpl hJImpl hmem hanti (C 2 * (1 + X) * p.comp (1 - X * X))
    convert this using 1
    simp only [map_mul, map_add, map_one, aeval_X, aeval_C, aeval_comp, map_sub, hp]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, add_mul, mul_one, mul_assoc, smul_add]

end SiegelModularVarieties
