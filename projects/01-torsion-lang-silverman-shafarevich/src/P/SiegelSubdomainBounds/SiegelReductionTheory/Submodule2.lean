import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.Split

noncomputable section
namespace SiegelModularVarieties.FinrankRealOfComplexMulRightApplyTheory
open Matrix Complex SiegelModularVarieties.FromColsFromRowsEqFromBlocksAddTheory
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem submoduleSpanInduction_4 {𝔩 : Lie g} (h : MatrixMatrixCondition 𝔩) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔩) : SubringIsHomogeneousOneData Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hJImpl : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    have h0 : (Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A).map (Rat.castHom ℝ) = 0 := by
      rw [h A hA]; simp
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h0
    unfold SubringIsHomogeneousOneData
    simpa [hJImpl, toR] using h0
  | zero => simp [SubringIsHomogeneousOneData]
  | add x y _ _ hx hy =>
    unfold SubringIsHomogeneousOneData at *
    rw [transpose_add, add_mul, mul_add]
    calc xᵀ * J (Fin g) ℝ + yᵀ * J (Fin g) ℝ + (J (Fin g) ℝ * x + J (Fin g) ℝ * y)
        = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold SubringIsHomogeneousOneData at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

theorem mulMemSubmodule_43 {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔩) :
    ofRealIdentity τ * Y - Y * ofRealIdentity τ ∈ submoduleInProof_2 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have : ofRealIdentity τ * (x + y) - (x + y) * ofRealIdentity τ = (ofRealIdentity τ * x - x * ofRealIdentity τ) + (ofRealIdentity τ * y - y * ofRealIdentity τ) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ c hx

theorem toCIdentity_14 (c : ℝ) (A : matrixSymplecticGroup g ℝ) : toC (c • A) = (c : ℂ) • toC A := by
  ext i j; simp [toC]

theorem toCIdentity_19 (A : matrixSymplecticGroup g ℝ) (M : matrixSymplecticGroup g ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, toCIdentity_6]

theorem toCEqStarRingEnd_2 (A : matrixSymplecticGroup g ℝ) (M : matrixSymplecticGroup g ℂ) :
    (M * toC A).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * toC A := by
  rw [Matrix.map_mul, toCIdentity_6]

theorem starRingEndIdentity_7 (c : ℂ) (M : matrixSymplecticGroup g ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

theorem linearMapMemKerMem {τ : Pt g} (h : τ ∈ pNeEval g) (s : Pt g) : complexOrderIsSymm τ s ∈ normLeSingle τ := by
  have e1 := toCIdentity_13 h s
  have e2 := toCIdentity_11 h s
  have e3Impl := congrArg (fun M : matrixSymplecticGroup g ℂ => M.map (starRingEnd ℂ)) e1
  have e4 := congrArg (fun M : matrixSymplecticGroup g ℂ => M.map (starRingEnd ℂ)) e2
  simp only [toCIdentity_19, toCEqStarRingEnd_2, starRingEndIdentity_7, map_neg, conj_I, neg_neg] at e3Impl e4
  simp only [normLeSingle, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply injectiveToC
  rw [toCIdentity_5, toCIdentity, toCIdentity, toCEqStarRingEnd, mul_add, add_mul, e1, e3Impl, e2, e4]
  have : (toC (0 : matrixSymplecticGroup g ℝ)) = 0 := by ext i j; simp [toC]
  rw [this]
  module

theorem toCIdentity_2 {τ : Pt g} (h : τ ∈ pNeEval g) (s : Pt g) :
    xiImpl τ s = toC ((1 / 2 : ℝ) • complexOrderIsSymm τ s) + I • toC ((1 / 2 : ℝ) • (ofRealIdentity τ * complexOrderIsSymm τ s)) := by
  have e1 := toCIdentity_13 h s
  have e3Impl := congrArg (fun M : matrixSymplecticGroup g ℂ => M.map (starRingEnd ℂ)) e1
  simp only [toCIdentity_19, starRingEndIdentity_7, map_neg, conj_I, neg_neg] at e3Impl
  rw [toCIdentity_14, toCIdentity_14, toCIdentity, toCEqStarRingEnd, mul_add, e1, e3Impl]
  push_cast
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring


theorem mulMemSubmodule_31 {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔩)
    (hA : Y ∈ normLeSingle τ) : ofRealIdentity τ * Y ∈ submoduleInProof_2 𝔩 := by
  have hz : ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0 := by
    simpa [normLeSingle, LinearMap.mem_ker] using hA
  have e : ofRealIdentity τ * Y = (1 / 2 : ℝ) • (ofRealIdentity τ * Y - Y * ofRealIdentity τ) := by
    rw [eq_neg_of_add_eq_zero_right hz]; module
  rw [e]; exact Submodule.smul_mem _ _ (mulMemSubmodule_43 h hY)

theorem integralBoundIffSubmodule_2 {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ) (s : Pt g) :
    xiImpl τ s ∈ integralBound 𝔩 ↔ complexOrderIsSymm τ s ∈ submoduleInProof_2 𝔩 := by
  rw [toCIdentity_2 h.1 s, ((analyticAtValuationSubring g).2.2 𝔩).1]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := Submodule.smul_mem (submoduleInProof_2 𝔩) (2 : ℝ) h1
    rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  · intro hY
    exact ⟨Submodule.smul_mem _ _ hY,
      Submodule.smul_mem _ _ (mulMemSubmodule_31 h hY (linearMapMemKerMem h.1 s))⟩

def submoduleInProof_580 (𝔩 : Lie g) (τ : Pt g) : Submodule ℂ (Pt g) where
  carrier := {s | s.IsSymm ∧ xiImpl τ s ∈ integralBound 𝔩}
  add_mem' := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.add ht, by rw [addIdentity_365]; exact add_mem hs' ht'⟩
  zero_mem' := ⟨isSymm_zero, by simp [xiImpl]⟩
  smul_mem' := by
    rintro c s ⟨hs, hs'⟩
    exact ⟨hs.smul c, by rw [matrixMulSmulEq]; exact Submodule.smul_mem _ c hs'⟩

theorem sliceIdentity (𝔩 : Lie g) (τ : Pt g) : slice 𝔩 τ = submoduleInProof_580 𝔩 τ :=
  Submodule.span_eq (submoduleInProof_580 𝔩 τ)

theorem matrixMulSmulEq_2 (τ s : Pt g) (c : ℝ) : complexOrderIsSymm τ ((c : ℂ) • s) = c • complexOrderIsSymm τ s := by
  unfold complexOrderIsSymm
  rw [matrixMulSmulEq]
  ext i j
  simp
  ring

theorem addIdentity_1153 (τ s t : Pt g) : complexOrderIsSymm τ (s + t) = complexOrderIsSymm τ s + complexOrderIsSymm τ t := by
  ext i j
  simp [complexOrderIsSymm, addIdentity_365]
  ring

theorem sEqT_7 {τ : Pt g} (h : τ ∈ pNeEval g) {s t : Pt g} (hst : complexOrderIsSymm τ s = complexOrderIsSymm τ t) :
    s = t := by
  have e := tEqSupport τ s
  rw [hst, tEqSupport τ t] at e
  have hy : IsUnit ((τ.map im).map ofReal) := by
    exact h.2.isUnit.map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin g) (Fin g) ℝ →+* Matrix (Fin g) (Fin g) ℂ)
  have e2 := smul_right_injective (Pt g) (by norm_num : (4 : ℂ) ≠ 0) e
  exact (hy.mul_left_cancel (hy.mul_right_cancel e2)).symm

theorem finrankIdentity_101 {𝔩 : Lie g} {τ : Pt g} (h : SubSubmoduleCondition 𝔩 τ)
    (hex : ∀ Y ∈ normLeSingle τ, SubringIsHomogeneousOneData Y → ∃ s : Pt g, s.IsSymm ∧ complexOrderIsSymm τ s = Y) :
    Module.finrank ℝ ↥(submoduleInProof_2 𝔩 ⊓ normLeSingle τ) = 2 * Module.finrank ℂ ↥(submoduleInProof_580 𝔩 τ) := by
  rw [← finrank_real_of_complex]
  let f : ↥(submoduleInProof_580 𝔩 τ) →ₗ[ℝ] ↥(submoduleInProof_2 𝔩 ⊓ normLeSingle τ) :=
    { toFun := fun s => ⟨complexOrderIsSymm τ s.1, (integralBoundIffSubmodule_2 h s.1).1 s.2.2, linearMapMemKerMem h.1 s.1⟩
      map_add' := fun s t => Subtype.ext (addIdentity_1153 τ s.1 t.1)
      map_smul' := fun c s => Subtype.ext (matrixMulSmulEq_2 τ s.1 c) }
  have hf : Function.Bijective f := by
    refine ⟨fun s t hst => Subtype.ext (sEqT_7 h.1 (congrArg Subtype.val hst)), ?_⟩
    rintro ⟨Y, hHahnSeriesIdentity, hOneIdentity_12⟩
    obtain ⟨s, hs, rfl⟩ := hex Y hOneIdentity_12 (submoduleSpanInduction_4 h.2.1 hHahnSeriesIdentity)
    exact ⟨⟨s, hs, (integralBoundIffSubmodule_2 h s).2 hHahnSeriesIdentity⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

theorem sliceEqMinpolyIdentity {τ₀ : Pt g} (𝔩 : Lie g) (h : SubSubmoduleCondition 𝔩 τ₀)
    (hex : ∀ Y ∈ normLeSingle τ₀, SubringIsHomogeneousOneData Y → ∃ s : Pt g, s.IsSymm ∧ complexOrderIsSymm τ₀ s = Y) :
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ complexOrderIsSymm τ₀ s ∈ submoduleInProof_2 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ xiImpl τ₀ s ∈ integralBound 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = minpolyIdentity 𝔩 τ₀ ∧
      Module.finrank ℝ ↥(submoduleInProof_2 𝔩 ⊓ normLeSingle τ₀) = 2 * minpolyIdentity 𝔩 τ₀ := by
  have hr := finrankIdentity_101 h hex
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
  · rw [sliceIdentity]; exact and_congr_right fun _ => integralBoundIffSubmodule_2 h s
  · rw [sliceIdentity]; exact Iff.rfl
  · rw [sliceIdentity]; unfold minpolyIdentity; omega
  · unfold minpolyIdentity; omega

end SiegelModularVarieties.FinrankRealOfComplexMulRightApplyTheory
