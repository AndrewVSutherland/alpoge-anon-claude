import P.MilnorWoodMethod.BranchedCoverFunctions.MatrixIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace TopologicalSpaceInvApplyTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

theorem detIdentityPowPos (fl : TopologicalSpaceMvPolynomial_4) (hU : U.MvPolynomialEvalCondition) {f : X → ℂ} (hf : U.MvPolynomialEvalCondition_3 f) (h : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.MvPolynomialEvalCondition_3 f⁻¹ := by
  have hsq : ∀ x, sNeMass (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := fun x => by simp [sNeMass, detIdentity]
  obtain ⟨a, C, hC, ha⟩ := matrixIdentityGt_2 fl hU (W := fun _ : Fin 1 => f) (fun _ => hf)
    fun x hx => by rw [hsq]; exact pow_pos (norm_pos_iff.2 (h x hx)) 2
  obtain ⟨b, C', -, hb⟩ := matrixIdentityGt (F := fun _ : Fin 1 => f) fun _ => hf
  refine arithmeticInProof_120 (arithmeticGt_2 hf.1 h) (a := a + b) (C := C * C') fun x hx => ?_
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 (h x hx)
  have h₁ := ha x hx
  rw [hsq] at h₁
  have hr := pow_nonneg (matrixIdentityNonneg U.Δ (U.p x)) b
  rw [Pi.inv_apply, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, pow_add]
  calc matrixIdentity_3 U.Δ (U.p x) ^ a * matrixIdentity_3 U.Δ (U.p x) ^ b ≤ C * ‖f x‖ ^ 2 * matrixIdentity_3 U.Δ (U.p x) ^ b := by gcongr
    _ = C * (matrixIdentity_3 U.Δ (U.p x) ^ b * ‖f x‖) * ‖f x‖ := by ring
    _ ≤ C * C' * ‖f x‖ := by gcongr; exact hb 0 x hx

theorem cGtDetIdentity : U.LinearIndependentCondition 0 :=
  ⟨1, fun _ _ => 1, fun _ => cGt_2 1, fun x _ => by simp [sNeMass, detIdentity]⟩

theorem consDetIdentity : U.LinearIndependentCondition U.α := by
  have hsq : ∀ x, sNeMass (Fin.cons (fun _ => 1) fun i x => U.p x i : Fin (n + 1) → X → ℂ) x = 1 + detIdentity (U.p x) :=
    fun x => by simp [sNeMass, detIdentity, Fin.sum_univ_succ]
  refine ⟨n + 1, Fin.cons (fun _ => 1) fun i x => U.p x i, fun i => ?_, fun x _ => ?_⟩
  · refine Fin.cases (cGt_2 1) (fun j => ?_) i
    simpa using mvPolynomialGt_3 (U := U) (MvPolynomial.X j)
  · rw [hsq]
    exact ⟨detIdentityPos _, rfl⟩

theorem hWHB {B B' : X → ℝ} (hB : U.LinearIndependentCondition B) (hB' : U.LinearIndependentCondition B') : U.LinearIndependentCondition (B + B') := by
  obtain ⟨r, W, hW, h⟩ := hB
  obtain ⟨r', W', hW', h'⟩ := hB'
  refine ⟨r * r', fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x,
    fun k => mulGt_5 (hW _) (hW' _), fun x hx => ?_⟩
  have hsq : sNeMass (fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x) x =
      sNeMass W x * sNeMass W' x := by
    simp only [sNeMass, detIdentity, norm_mul, mul_pow]
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => ‖W p.1 x‖ ^ 2 * ‖W' p.2 x‖ ^ 2,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsq, Real.log_mul (h x hx).1.ne' (h' x hx).1.ne', Pi.add_apply, (h x hx).2, (h' x hx).2]
  exact ⟨mul_pos (h x hx).1 (h' x hx).1, rfl⟩

end TopologicalSpaceInvApplyTheory

end Arithmetic.MilnorWood.BranchedCoverAnalysis
