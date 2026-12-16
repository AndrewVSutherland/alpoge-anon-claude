import P.MilnorWoodMethod.BranchedCoverFunctions.MatrixIdentityLeMul
import P.MilnorWoodMethod.BranchedCoverFunctions.MvPolynomialNeMatrixIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace LiouvillePowNonnegTheory

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {W : Fin r → X → ℂ}

private theorem univSingleGt_2 (hW : ∀ i, U.MvPolynomialEvalCondition_3 (W i)) (l : Module.Dual ℂ (Fin r → ℂ)) :
    U.MvPolynomialEvalCondition_3 fun x => l fun i => W i x := by
  refine arithmeticOrder_6 (sumGt_8 (s := Finset.univ) fun i _ =>
    mulGt_5 (hW i) (cGt_2 (l (Pi.single i 1)))) fun x _ => ?_
  rw [LinearMap.pi_apply_eq_sum_univ l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem normLeDetIdentity_12 (l : Module.Dual ℂ (Fin r → ℂ)) :
    ∃ K ≥ (0 : ℝ), ∀ v, ‖l v‖ ≤ K * √(detIdentity v) := by
  refine ⟨‖LinearMap.toContinuousLinearMap l‖, norm_nonneg _, fun v => ?_⟩
  refine ((LinearMap.toContinuousLinearMap l).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (normLeDetIdentity v)) (norm_nonneg _)

private theorem mvPolynomialNeMatrixIdentity_2 (sh : FderivMvPolynomialCondition) (li : Liouville) (hU : U.MvPolynomialEvalCondition)
    (hW : ∀ i, U.MvPolynomialEvalCondition_3 (W i)) (h : ∀ x ∈ U.Ω, 0 < sNeMass W x) {ξ : Space n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ), MvPolynomial.eval ξ Q ≠ 0 ∧
      ∀ x ∈ U.Ω, matrixIdentity_3 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * √(sNeMass W x) := by
  have : Finite (U.detLogIff ξ) := hU.2.2.2 ξ
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun (x : U.detLogIff ξ) (i : Fin r) => W i x) fun x hx =>
      (h x x.2.1).ne' ((detIdentityIff _).2 hx)
  obtain ⟨Q, a, C, hC, hQ, hle⟩ := mvPolynomialNeMatrixIdentity sh li hU (univSingleGt_2 hW l)
  obtain ⟨K, -, hK⟩ := normLeDetIdentity_12 l
  refine ⟨Q, a, C * K, hQ ξ hξ fun x hx => hl ⟨x, hx⟩, fun x hx => (hle x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK _) hC.le

end LiouvillePowNonnegTheory

open LiouvillePowNonnegTheory in
theorem matrixIdentityPowLePowLeft : LiouvilleCondition_2 := by
  intro sh li _ n X _ U r W hU hW h
  obtain ⟨a, C, hC⟩ := matrixIdentityLeMul U (g := fun x => √(sNeMass W x))
    fun ξ hξ => mvPolynomialNeMatrixIdentity_2 sh li hU hW h hξ
  refine ⟨2 * a, C ^ 2, fun x hx => ?_⟩
  have h₁ : matrixIdentity_3 U.Δ (U.p x) ^ (2 * a) * 1 ≤ C ^ 2 * sNeMass W x := by
    have := pow_le_pow_left₀ (pow_nonneg (matrixIdentityNonneg _ _) a) (hC x hx) 2
    rwa [mul_pow, Real.sq_sqrt (h x hx).le, ← pow_mul, mul_comm a 2, ← mul_one (_ ^ (2 * a))] at this
  have h₂ := (matrixIdentityIffMvPolynomial_2 _ _ _ _ _).1 h₁
  rw [mul_one] at h₂
  exact h₂.trans_eq (by ring)

end Arithmetic.MilnorWood.BranchedCoverAnalysis
