import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private lemma fromRowsIdentity_7 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    M * fromRows (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) = fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mul_fromRows]
  simp

private lemma matrixEqZero_155 {g : ℕ} {d : Type} [Fintype d] {σ : (d → ℂ) → submoduleInProof_9 g} {w z : d → ℂ}
    (hσ : AnalyticAt ℂ σ w) (hz : fderiv ℂ σ w z = 0) :
    matrixInProof_35 ℂ (fun y => sym (σ y)) w z = 0 := by
  have hcomp : ∀ p : matrixInProof_34 g, fderiv ℂ (fun y => σ y p) w z = 0 := by
    intro p
    have hp := (hasFDerivAt_pi'.1 hσ.differentiableAt.hasFDerivAt) p
    rw [hp.fderiv]
    simp [hz]
  ext i j
  by_cases h : i ≤ j
  · simpa [matrixInProof_35, sym, h] using hcomp ⟨(i, j), h⟩
  · simpa [matrixInProof_35, sym, h] using hcomp ⟨(j, i), le_of_not_ge h⟩

theorem idealIdentitySym : SubmoduleInrCondition := by
  intro hU g d _ idealIdentity σ w z hgm hσ hB hdetImpl hz
  set G := idealIdentity w with hG
  set S := sym (σ w) with hS
  set instLogDetMax := matrixInProof_35 ℂ idealIdentity w z with hDLeCard
  have hB0 : G.toBlocks₁₂ = S * G.toBlocks₂₂ := hB.self_of_nhds
  have hSymEqBy : AnalyticOnNhdMatrixCondition ℂ (fun y => sym (σ y)) {w} := by
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hp : ∀ p : matrixInProof_34 g, AnalyticAt ℂ (fun y => σ y p) w := analyticAt_pi_iff.1 hσ
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  have hIdealIdentityEqInr : AnalyticOnNhdMatrixCondition ℂ (fun y => (idealIdentity y).toBlocks₂₂) {w} := fun i j => hgm (Sum.inr i) (Sum.inr j)
  have hprodImpl := ((hU ℂ (d → ℂ) {w}).1 (Fin g) (Fin g) (Fin g) _ _ hSymEqBy hIdealIdentityEqInr).2 w rfl z
  have hdB : instLogDetMax.toBlocks₁₂ = S * instLogDetMax.toBlocks₂₂ := by
    have hcongrImpl : matrixInProof_35 ℂ (fun y => (idealIdentity y).toBlocks₁₂) w z =
        matrixInProof_35 ℂ (fun y => sym (σ y) * (idealIdentity y).toBlocks₂₂) w z := by
      ext i j
      simp only [matrixInProof_35, of_apply]
      rw [Filter.EventuallyEq.fderiv_eq (hB.mono fun y hy => congrFun (congrFun hy i) j)]
    rw [hprodImpl, matrixEqZero_155 hσ hz, Matrix.zero_mul, zero_add] at hcongrImpl
    have h12 : instLogDetMax.toBlocks₁₂ = matrixInProof_35 ℂ (fun y => (idealIdentity y).toBlocks₁₂) w z := by ext i j; rfl
    have memComplSingletonIff_2 : instLogDetMax.toBlocks₂₂ = matrixInProof_35 ℂ (fun y => (idealIdentity y).toBlocks₂₂) w z := by ext i j; rfl
    rw [h12, memComplSingletonIff_2, hcongrImpl]
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 hdetImpl
  have hcol : G⁻¹ * fromRows S (1 : Pt g) * G.toBlocks₂₂ = fromRows (0 : Pt g) (1 : Pt g) := by
    have mulLeAdd : fromRows S (1 : Pt g) * G.toBlocks₂₂ = G * fromRows (0 : Pt g) (1 : Pt g) := by
      rw [fromRowsIdentity_7, fromRows_mul, one_mul, hB0]
    rw [Matrix.mul_assoc, mulLeAdd, ← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hleft : (fromCols (0 : Pt g) (1 : Pt g) * G⁻¹ * fromRows S (1 : Pt g)) * G.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol, fromCols_mul_fromRows]
    simp
  have hright : G.toBlocks₂₂ * (fromCols (0 : Pt g) (1 : Pt g) * G⁻¹ * fromRows S (1 : Pt g)) = 1 :=
    mul_eq_one_comm.1 hleft
  have hkill : ev S (instLogDetMax * G⁻¹) * G.toBlocks₂₂ = 0 := by
    simp only [ev]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol,
      fromRowsIdentity_7, fromCols_mul_fromRows, hdB]
    simp
  calc ev S (instLogDetMax * G⁻¹) = ev S (instLogDetMax * G⁻¹) * (G.toBlocks₂₂ *
        (fromCols (0 : Pt g) (1 : Pt g) * G⁻¹ * fromRows S (1 : Pt g))) := by rw [hright, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hkill, Matrix.zero_mul]

end SiegelModularVarieties.SequenceOfBlowupsCondition
