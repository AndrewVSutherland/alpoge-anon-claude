import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition
import P.MixedShimuraVarieties.MixedShimuraBounds.WEqZero

set_option autoImplicit false
namespace MixedShimuraBounds.ZeroMulVecLieTheory
open Matrix PureShimura PureShimura.L PureShimura.Lie PureShimura.LT PureShimura.LT.A

theorem absSumLeSumAbsSumLeCardNsmul_2 : H.MatrixRankCondition := fun D U y h => by
  obtain ⟨m, L', φ, ψ, hm, -, mU, natAddIdentity, natAddIdentity_2, natAddEqAppend, -⟩ := existsMatrixMatrix_4 (E := ⊥) (lieSub_4 (submoduleSubsetSpan_7 h).2.1)
  have inj : Function.Injective (matrixInProof_49 φ).mulVec := Function.LeftInverse.injective natAddIdentity
  have q : matrixInProof_4 (φ.map (Int.cast : ℤ → ℚ)) = matrixInProof_65 φ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ir : Function.Injective (matrixInProof_65 φ).mulVec := fun x y e => injectiveComapIdentity (inj ((comapIdentityEqMatrix_2 φ x).symm.trans ((congrArg comapIdentity e).trans (comapIdentityEqMatrix_2 φ y))))
  have hr : ∀ x, matrixInProof_65 φ * ad L' ℝ x = ad D.L ℝ (matrixInProof_65 φ *ᵥ x) * matrixInProof_65 φ := fun x => ext_iff_mulVec.2 fun y => injectiveComapIdentity (by
    simp only [← mulVec_mulVec, comapIdentityIdentity_3, comapIdentityEqMatrix_2, hm])
  have powIdentity_6 : ∀ x, x ∈ submoduleInProof_2 (D.aevalEqPolynomial U) ↔ ∃ u, matrixInProof_65 φ *ᵥ u = x := fun x => ⟨fun a => (isNonarchimedeanIff ((natAddEqAppend cjImpl _).trans (congrArg ψ (comapIdentityIdentity_9 x)))).imp fun y e =>
    injectiveComapIdentity (by rw [comapIdentityEqMatrix_2, e, natAddIdentity_2 _ (comapIdentityIffSubmodule.2 a)]), fun ⟨y, e⟩ => comapIdentityIffSubmodule.1 (by rw [← e, comapIdentityEqMatrix_2]; exact mU _)⟩
  have l := submoduleIff_2.2 (evalLeAevalIdentity h)
  obtain ⟨b, i, j⟩ := subMemSubmodule_10 h h.2.2
  obtain ⟨J', rfl⟩ := (powIdentity_6 b).1 i
  obtain ⟨p, e⟩ := ptsEqSub (J' := J') h.1 ir hr (ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, mulVecDotProductEq, submoduleIff_4.1 (submoduleIdentity_4.le j).2 _ (l ((powIdentity_6 _).2 ⟨v, rfl⟩)), neg_zero, zero_mulVec])
    (fun x a => ir ((wEqZero_7 h ((powIdentity_6 _).2 ⟨x, rfl⟩) fun w c => by
      obtain ⟨w, rfl⟩ := (powIdentity_6 w).1 c
      rw [mulVec_mulVec, ← hr, a, Matrix.mul_zero, zero_mulVec]).trans (mulVec_zero _).symm)) powIdentity_6 l h.2.2 submoduleMembership_44
  have t : submoduleInProof_2 (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) = submoduleInProof_2 (D.aevalEqPolynomial U) := by
    rw [← Submodule.map_top, submoduleIdentity_3, q]
    exact Submodule.ext fun x => ⟨fun ⟨u, _, e⟩ => (powIdentity_6 x).2 ⟨u, e⟩, fun a => ((powIdentity_6 x).1 a).imp fun u e => ⟨yMemSubmodule, e⟩⟩
  refine ⟨⟨m, L', J', p⟩, φ.map Int.cast, (LinearMap.finrank_range_of_inj (f := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) fun x y e => injectiveInProof_12 (inj
    ((castEqMatrix φ x).symm.trans ((congrArg idealEqFinrank e).trans (castEqMatrix φ y))))).trans (Module.finrank_fin_fun ℚ), fun x => ext_iff_mulVec.2 fun y =>
      injectiveInProof_12 (by simp only [← mulVec_mulVec, mulVecDotProductEq_4, castEqMatrix φ, hm]), le_antisymm (submoduleIff_2.1 t.le) (submoduleIff_2.1 t.ge), ?_, ?_⟩ <;> rw [q]
  exacts [j, e]
end MixedShimuraBounds.ZeroMulVecLieTheory
