import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubtype

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.submonoidCondition
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.hMulEqZero_9
open PureShimura.AutomorphicForms (StarCastGtCondition)
open NormedSpace (exp)

theorem mid : SubmoduleSubmoduleAnalyticAt := fun D U y₁ h y hy => by
  obtain ⟨Y, m, p, rfl⟩ := expIdentity_45 h.1 (lieSub_2 h.2.1) (wMembership h.2.2) hy.1 hy.2
  have h1 := yMemPts h.1
  have s2 := matrixEqOne_6 h1.1
  have equivPerm : ∀ Z, PpImpl D.L y₁ Z → matrixInProof_21 D.L y₁ * exp (ad D.L ℝ Z) = exp (-ad D.L ℝ Z) * matrixInProof_21 D.L y₁ := fun Z q =>
    calc _ = matrixInProof_21 D.L y₁ * (exp (ad D.L ℝ Z) * matrixInProof_21 D.L y₁) * matrixInProof_21 D.L y₁ := by rw [mul_assoc, mul_assoc, s2, mul_one]
      _ = _ := by rw [(q.ex h1).2.1, ← mul_assoc, s2, one_mul]
  have aevalMemSubmodule : StarCastGtCondition D (matrixInProof_21 D.L y₁) := ⟨⟨isUnit_det_of_right_inverse s2, matrixInProof_71 h1.1⟩, fun x hx => by
    obtain ⟨Z, -, q, rfl⟩ := expIdentity_45 (V := ⊤) h.1 (fun _ _ _ _ => trivial) (fun _ _ => trivial) hx trivial
    rw [mulVec_mulVec, equivPerm Z q, ← mulVec_mulVec, matrixEqY, ← matrixMapNegEq]
    exact expMembership _ h.1⟩
  have rtImpl := detMulMulVecMulVec (expMembership_2 D Y) aevalMemSubmodule
  refine ⟨_, rtImpl, ?_, by rw [← mulVec_mulVec, matrixEqY], fun x hx => ⟨rtImpl.2 x hx.1, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc (matrixInProof_21 D.L y₁), equivPerm Y p, mul_assoc, s2, mul_one, expEqOne_2]
  have a : matrixInProof_21 D.L y₁ *ᵥ x - y₁ ∈ submoduleInProof_2 U := by
    have e : matrixInProof_21 D.L y₁ *ᵥ x - y₁ = matrixInProof_21 D.L y₁ *ᵥ (x - y₁) := by rw [mulVec_sub, matrixEqY]
    rw [e, matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem hx.2 (Submodule.smul_mem _ _ (wMembership h.2.2 _ (wMembership h.2.2 _ hx.2)))
  have b : ad D.L ℝ Y *ᵥ matrixInProof_21 D.L y₁ *ᵥ x ∈ submoduleInProof_2 U := by
    rw [← sub_add_cancel (matrixInProof_21 D.L y₁ *ᵥ x) y₁, mulVec_add]
    exact add_mem (lieSub_2 h.2.1 Y m _ a) (submoduleMembership_53 h m)
  rw [← mulVec_mulVec, ← sub_add_sub_cancel _ (matrixInProof_21 D.L y₁ *ᵥ x)]
  exact add_mem (mulMemBall (lieSub_2 h.2.1 Y m) b) a

end PureShimura.Z.submonoidCondition
