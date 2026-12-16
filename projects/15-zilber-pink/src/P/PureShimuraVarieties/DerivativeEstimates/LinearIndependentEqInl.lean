import P.PureShimuraVarieties.DerivativeEstimates.OneLeFderiv
import P.PureShimuraVarieties.DerivativeEstimates.NormLeMul
import P.PureShimuraVarieties.DerivativeEstimates.MetricStrictBound

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.submonoidCondition
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT)
variable {D : Dt}

theorem linearIndependentEqInl (cn : AutomorphicForms.BasisAevalIdentityCondition) : MatrixSubmoduleCondition_2 := fun D a => by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, subalgebraInProof_4, hE⟩ := normLeComapIdentity (D := D)
  obtain ⟨B, constantZeroImpl, hB⟩ := normLeMul_3 a
  have cbImpl : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (cbImpl _ AutomorphicForms.P.mvPolynomialEqSum)
  refine ⟨B * (1 + D.n * C * (E * C)), fun y hy γ hγ ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have y1Impl : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  rw [mul_assoc]
  refine hB _ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right K0) y1Impl) t (fun j => ⟨t0 j, ?_⟩) x hx _ ht
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', aevalMemSubmodule, ra', e, hg⟩ := mulIdentity_64 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [MvPolynomialIsHomogeneousCondition.singleIdentity_3 ra'.1.2 e']
    exact powEqZero e (by rw [AutomorphicForms.Y.castRingHomIdentity_2, ← map_pow, pow_three', (a.mvPolynomialNeAeval j j j).2, map_zero])
  have lamInProof_81 : ad D.L ℂ (comapIdentity (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [comapIdentityEqOfRealHom]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (oneLeFderiv cbImpl lamInProof_81 z (metricStrictBound a t0 (a.existsValuationSubringAlgebraMap.2 hx) aevalMemSubmodule ra' e' (by rw [hg]; exact ht) j)) subalgebraInProof_4.le)
  obtain ⟨i, hi⟩ := powIdentity_103 γ⁻¹ (a.ind.ne_zero j)
  have r := fun i j => (h2 _ (detMulMulVecMulVec (idealIdentity_28 hγ) aevalMemSubmodule) i j).1
  have e1 : (idealIdentity ℝ γ⁻¹ * g) *ᵥ D.y₀ = y := by
    rw [← mulVec_mulVec, hg, arithmeticAction, mulVec_mulVec, (idealIdentityIdentity γ).2, one_mulVec]
  rw [e1] at r
  have k := sumLeMul_2 r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have k2Impl := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖y‖) / t j by ring, one_le_div₀ z] at k2Impl
  linarith

end PureShimura.Z.submonoidCondition
