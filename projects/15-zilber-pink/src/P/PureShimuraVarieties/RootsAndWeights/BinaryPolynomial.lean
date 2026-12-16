import P.PureShimuraVarieties.RootsAndWeights.Subgroup
import P.PureShimuraVarieties.RootsAndWeights.BaseSuppBaseSupportEquiv
import P.PureShimuraVarieties.RootsAndWeights.LieLieSubalgebraCondition

set_option autoImplicit false
namespace PureShimura.LT.R
open Matrix PureShimura.Lie LieAlgebra Finset

theorem binaryPolynomial_9 : BinaryPolynomialImpl.LieLieSubalgebraCondition_2 := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, ⟨m, z, a, p⟩, m0⟩ n => by
  obtain ⟨κ, _, B, w, W⟩ := existsBasisSubmodule b
  obtain ⟨R, rfl, va⟩ := xIdentity_41 b B W.mulEqDiagonal_2 W.tor W.inj (fun i => W.ex (singleInProof_3 i)) (baseSuppIdentity_2 b) fun _ => W.toPIdentity
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → MatrixInProof M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → ∃ g d, matrixInProof_7 R.ω g d := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, matrixInProof⟩ := existsPosNeIff (isCartanSubalgebraIsAddTorsionFree b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨_, _, addEqEnd (ρ := SubmonoidMatrixSubmoduleIdealData b.A) t e (by rw [← q']; exact ⟨matrixInProof.aevalIff_3.two, matrixInProof.pos, ⟨matrixInProof.nonnegativeTransEqEq, matrixInProof.natAbsStrongInductionOn⟩⟩)
      (by rw [← q']; exact fun P a c v => subZeroSingle a c) W.rtImpl (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c⟩
  obtain ⟨g, d, E⟩ := ty.elim (is · (by decide) matrixIdentity_390.1 (.inl ⟨rfl, rfl, by rw [matrixIdentity_390.2]⟩))
    (is · (by decide) matrixIdentity_288.1 (.inr ⟨rfl, rfl, by rw [matrixIdentity_288.2]⟩))
  exact SubmoduleMatrixCondition.factorialBound red.1 (fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]) E
    ⟨show R.ez μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1,
      (iffXIdentity W.rtImpl fun _ => W.ex).2 m, m0⟩ n

end PureShimura.LT.R
