import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic
import P.MilnorWoodMethod.LaurentPlaneModels.RankLePow

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {k : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩} {φ : A}

theorem BijectiveOfRealCondition.ptsLeEval {b : Fin k → A} (hb : BijectiveOfRealCondition φ b) (h : A) (β : ℂ) (ρ : ℝ) :
    ∃ M : ℝ, ∀ x : A →ₐ[ℂ] ℂ, x φ ∈ ball β ρ → ‖x h‖ ≤ M := by
  obtain ⟨C, N, hC, hM⟩ := hb.rankLePow h
  refine ⟨C * (1 + (‖β‖ + ρ) ^ 2) ^ N, fun x hx => (hM x).trans ?_⟩
  have h₁ : ‖x φ‖ ≤ ‖β‖ + ρ := norm_le_of_mem_closedBall (ball_subset_closedBall hx)
  gcongr

theorem ptsEqK_2 {f : A} {T : ℂ} {p : ℂ[X]} (hp : p.Separable) (hk : p.natDegree = k)
    (hb : BijOn (fun x => x f) (pts φ T) (p.rootSet ℂ)) : (pts φ T).ncard = k := by
  rw [← hb.injOn.ncard_image, hb.image_eq, ← hk,
    ← card_rootSet_eq_natDegree (K := ℂ) hp (IsAlgClosed.splits _), ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

theorem matrixIdentity_717 {f : A} {T : ℂ} {p : ℂ[X]} (hp : p.Separable)
    (hb : BijOn (fun x => x f) (pts φ T) (p.rootSet ℂ)) (h : Fin k → A) (v : ℂ → Fin k → ℂ)
    (hvImpl : ∀ x ∈ pts φ T, ∀ a, v (x f) a = x (h a)) :
    (Matrix.of fun a a' => (p.roots.map fun Y => v Y a * v Y a').sum).det = cardEqT φ h T := by
  classical
  refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
  rw [Matrix.of_apply, Matrix.of_apply, finsum_mem_eq_of_bijOn (g := fun Y => v Y a * v Y a') _ hb
    fun x hx => by rw [hvImpl x hx, hvImpl x hx], rootSet_def, finsum_mem_coe_finset, aroots_def, Algebra.algebraMap_self,
    Polynomial.map_id, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, (nodup_roots hp).dedup]

end Arithmetic.MilnorWood.PointedCurveAlgebra
