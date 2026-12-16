import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition
import P.ShafarevichVarieties.SystemsOfHodgeBundles.AckBound2
set_option autoImplicit false

namespace ProjectiveVarieties.Hodge
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

theorem primrecNatAdd : ProjectiveVarietiesCondition_7 → BijectiveInlIdentityCondition → MatrixSubmoduleCondition_11 := by
  intro pl polynomialMvPolynomial_3 n r p N T Y grImpl hN wt on sp
  obtain ⟨bjImpl, v⟩ := polynomialMvPolynomial_3 r
  have evalEqOne : ∀ X : Matrix (Fin r) (Fin r) ℂ, ‖inlIdentity X‖ ^ 2 = (trace (Xᴴ * X)).re := fun X => by
    rw [← (v X X).1]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (inlIdentity X)).symm
  obtain ⟨-, p2, p3Impl, -⟩ := pl (Matrix (Fin r) (Fin r) ℂ) n N
  obtain ⟨q1Impl, -, q2Impl, q3Impl, -⟩ := p3Impl grImpl
  have he : ∀ k, (degreeOfEqMinpoly n k N)ᴴ = degreeOfEqMinpoly n k N := (p2 (fun x x' => xᴴ = x') N conjTranspose_one hN (by
    rintro x _ y _ rfl rfl
    exact ⟨conjTranspose_add x y, conjTranspose_mul x y⟩) (by
    rintro c x _ rfl
    exact (conjTranspose_smul (c : ℂ) x).trans (congrArg (· • xᴴ) (Complex.conj_ofReal c)))).1
  have b1Impl : ‖inlIdentity N‖ ^ 2 ≤ (n : ℝ) ^ 2 * r := by
    rw [evalEqOne, hN]
    refine addSubgroupToAffine.traceLePow_2 (P := fun k => degreeOfEqMinpoly n k N) q2Impl q3Impl fun k => (sq_nonneg ‖inlIdentity (degreeOfEqMinpoly n k N)‖).trans_eq ?_
    rw [evalEqOne, he, q1Impl, if_pos rfl]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 sp
  have e : ∑ a, c a • Y a = T := bjImpl.1 (by simpa only [map_sum, map_smul] using hc)
  have e2 : inlIdentity (Tᴴ * T - T * Tᴴ) = ∑ a, c a • inlIdentity (Tᴴ * Y a - Y a * Tᴴ) := by
    have h := addSubgroupToAffine.mvPolynomialNeAeval Tᴴ c Y
    rw [e] at h
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have b2Impl := addSubgroupToAffine.integralBound on (fun a => inlIdentity (Tᴴ * Y a - Y a * Tᴴ)) c
  rw [hc, ← e2] at b2Impl
  have b3Impl : 2 * ‖inlIdentity T‖ ^ 2 ≤ ‖inlIdentity N‖ * ‖inlIdentity (Tᴴ * T - T * Tᴴ)‖ := by
    refine le_trans (le_of_eq ?_) (re_inner_le_norm (𝕜 := ℂ) _ _)
    rw [(v _ _).1, hN, addSubgroupToAffine.totalDegreeEqTrace wt, evalEqOne]
    simp
  exact addSubgroupToAffine.ackBound (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _) b3Impl b1Impl b2Impl

end ProjectiveVarieties.Hodge
