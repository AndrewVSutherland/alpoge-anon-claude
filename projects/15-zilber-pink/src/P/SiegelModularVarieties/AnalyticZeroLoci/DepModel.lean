import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity
import P.SiegelModularVarieties.AnalyticZeroLoci.MemBallSelfAnalyticAtPiIff
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.Z.arithmeticInProof_3
open Matrix Filter Topology Metric PureShimura.H
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.AutomorphicForms (StarCastGtCondition)

theorem valuePos_150 {D : Dt} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 M y} (b : D.Base M θ 𝒯) (h : y ∈ D.X) :
    0 < castSubsemiringDep D θ 𝒯 y := by
  obtain ⟨T, m, n⟩ := b.model.aevalIdentity_3 y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 (b.model.ne y h))⟩
theorem jt (dep : TotalDegreeIdealCondition) (detIdentity_11 : ballInProof_4) : SubmoduleInrInlCondition := fun D κ _ θ 𝒯 k b f c v₁ h i m => by
  obtain ⟨ε, e, ε0, detIdentity_11⟩ := detIdentity_11 D κ θ 𝒯 k b f c v₁ h
  obtain ⟨n, finValuation⟩ := coeffIdentityPowOne i c.N
  obtain ⟨q, a, q0, a0, dep⟩ := dep D κ θ 𝒯 b (e * (n * m))
  refine ⟨q, n * m, a⁻¹ * (2 * 3 / ε) ^ (n * m), q0, fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have aevalMemSubmodule : StarCastGtCondition D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bijectiveSubsetMatrix d.1).1.1),
    L.matrixIdentity_14 d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := detIdentity_11 _ _ (submonoidCondition.detMulMulVecMulVec aevalMemSubmodule ht) rfl
  have E := valuePos_150 b (aevalMemSubmodule.2 _ y)
  simp only [← mulVec_mulVec] at p1 p2 p3Impl primrecGtPair primrecGt
  refine ⟨α, i₀, d, p2, fun s A v w x hA hvImpl e0 x1 hj => ?_⟩
  subst e0
  refine ⟨_, one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith)), (finValuation s A w v _ 3 x hA hvImpl (by positivity) p1 (by norm_num)
    x1).2 _ p3Impl (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => (primrecGtPair u z).trans' (norm_le_pi_norm _ (I j))) primrecGt
      fun j => hj (I j), (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, valuationStrictBound]
  congr 2
  field_simp

end PureShimura.Z.arithmeticInProof_3
