import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace SiegelModularVarieties.DifferentiableWithinAtConstTheory
variable {g : ℕ}

private theorem differentiableAtGtDet_3 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) :
    DifferentiableAt ℂ (fun w => (f w).det) z := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem differentiableAtGt_20 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) (hz : (f z).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (f w)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (DifferentiableAt.inv (differentiableAtGtDet_3 hf) hz).mul (differentiableAtGtDet_3 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hf a b

private theorem differentiableAtGtDen_2 (γ : matrixSymplecticGroup g ℤ) (σ S : Pt g) (z : ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun w : ℂ => den γ (σ + w • S) i j) z := by
  simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem differentiableAtGtDen (γ : matrixSymplecticGroup g ℤ) (σ S : Pt g) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (den γ (σ + w • S)).det) z :=
  differentiableAtGtDet_3 (differentiableAtGtDen_2 γ σ S z)

private theorem differentiableAtGtArithmeticAction_3 (γ : matrixSymplecticGroup g ℤ) (σ S : Pt g) {z : ℂ} (hz : (den γ (σ + z • S)).det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun w : ℂ => arithmeticActionImpl γ (σ + w • S) i j) z := by
  have hinv := differentiableAtGt_20 (differentiableAtGtDen_2 γ σ S z) hz
  simp only [arithmeticActionImpl, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ (hinv k j)
  fun_prop

theorem differentiableAtGtArithmeticAction (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) (σ S : Pt g) {u : Pt g → ℂ}
    (hu : DifferentiableOnMatrixCondition u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ pNeEval g) :
    DifferentiableAt ℂ (fun w : ℂ => u (arithmeticActionImpl γ.1 (σ + w • S))) z := by
  obtain ⟨hact, hspImpl, -, hQ⟩ := hL2 g
  have hmem : ∀ τ ∈ pNeEval g, arithmeticActionImpl γ.1 τ ∈ pNeEval g := fun τ hτ => by
    rw [hact]; exact ((hQ _ (hspImpl γ).1).2 τ hτ).1
  have hz0Impl : σ + z • S ∈ pNeEval g := hz.self_of_nhds
  have hdetImpl : (den γ.1 (σ + z • S)).det ≠ 0 := ((hspImpl γ).2 _ hz0Impl).1
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => arithmeticActionImpl γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => differentiableAtGtArithmeticAction_3 γ.1 σ S hdetImpl i j
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => arithmeticActionImpl γ.1 (σ + w • S) i j)
      {w | σ + w • S ∈ pNeEval g} {τ | Matrix.of τ ∈ pNeEval g} := fun w hw => hmem _ hw
  have floorNatCast := (hu _ (hmaps hz0Impl)).comp z hh.differentiableWithinAt hmaps
  exact floorNatCast.differentiableAt hz

theorem aevalIdentity_105 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hB : Base g M c 𝒯)
    (T : Finset (toLexInProof g M)) : DifferentiableOnMatrixCondition (aevalIdentity_3 M T) := by
  intro τ hτ
  show DifferentiableWithinAt ℂ (fun τ => ∏ i ∈ T, spanBound M (Matrix.of τ) i) _ τ
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const _
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hB.differentiableAtGtTop a τ hτ).mul ih

theorem mulGt_55 {u v : Pt g → ℂ} (hu : DifferentiableOnMatrixCondition u) (hvImpl : DifferentiableOnMatrixCondition v) : DifferentiableOnMatrixCondition (fun τ => u τ * v τ) :=
  fun τ hτ => (hu τ hτ).mul (hvImpl τ hτ)

theorem powGt_27 {u : Pt g → ℂ} (hu : DifferentiableOnMatrixCondition u) (n : ℕ) : DifferentiableOnMatrixCondition (fun τ => u τ ^ n) :=
  fun τ hτ => (hu τ hτ).pow n

end SiegelModularVarieties.DifferentiableWithinAtConstTheory
