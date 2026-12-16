import P.PureShimuraVarieties.RootsAndWeights.MaxTrivSubmoduleIncl
import P.PureShimuraVarieties.RootsAndWeights.IdealKernel
import P.PureShimuraVarieties.RootsAndWeights.BaseSuppBaseSupportEquiv
import P.PureShimuraVarieties.RootsAndWeights.ValuationBoundLeInduction
import P.PureShimuraVarieties.RootsAndWeights.SubSubalgebraCondition

set_option autoImplicit false
namespace PureShimura.LT.R
open Matrix PureShimura.Lie LieAlgebra Finset

theorem matrixMemRangeBound : LieRingLieAlgebraCondition fun {_ _ _ H r} b => Is b.A CartanMatrix.E₆ ∨ Is b.A CartanMatrix.E₇ → ∃ (κ : Type) (_ : Fintype κ)
    (R : SubmoduleMatrixCondition H (Fin r) κ) (g d : ℤ), matrixInProof_7 R.ω g d ∧ (r = 6 ∧ g = 24 ∧ d = 16 ∨ r = 7 ∧ g = 36 ∧ d = 27) ∧
      ∀ 𝔲, ∀ μ ∈ rangeBound b 𝔲, μ ∈ R.T 𝔲 ∧ IntermediateFieldBaseSubmoduleSum R.ω μ := fun 𝔤 _ _ _ _ H r b ty => by
  obtain ⟨κ, _, B, w, W⟩ := existsBasisSubmodule b
  obtain ⟨R, rfl, va⟩ := xIdentity_41 b B W.mulEqDiagonal_2 W.tor W.inj (fun i => W.ex (singleInProof_3 i)) (baseSuppIdentity_2 b) fun _ => W.toPIdentity
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → MatrixInProof M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → matrixInProof_7 R.ω g d ∧ r = n := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, matrixInProof⟩ := existsPosNeIff (isCartanSubalgebraIsAddTorsionFree b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨addEqEnd (ρ := SubmonoidMatrixSubmoduleIdealData b.A) t e (by rw [← q']; exact ⟨matrixInProof.aevalIff_3.two, matrixInProof.pos, ⟨matrixInProof.nonnegativeTransEqEq, matrixInProof.natAbsStrongInductionOn⟩⟩)
      (by rw [← q']; exact fun P a c v => subZeroSingle a c) W.rtImpl (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c, Fin.equiv_iff_eq.1 ⟨e⟩⟩
  have tNotMem : ∀ 𝔲, ∀ μ ∈ rangeBound b 𝔲, μ ∈ R.T 𝔲 ∧ IntermediateFieldBaseSubmoduleSum R.ω μ := fun 𝔲 μ ⟨m, z, a, p⟩ =>
    ⟨show R.ez μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1, (iffXIdentity W.rtImpl fun _ => W.ex).2 m⟩
  rcases ty with q | q
  · have := is q (by decide) matrixIdentity_390.1 (.inl ⟨rfl, rfl, by rw [matrixIdentity_390.2]⟩)
    exact ⟨κ, _, R, _, _, this.1, .inl ⟨this.2, rfl, rfl⟩, tNotMem⟩
  have := is q (by decide) matrixIdentity_288.1 (.inr ⟨rfl, rfl, by rw [matrixIdentity_288.2]⟩)
  exact ⟨κ, _, R, _, _, this.1, .inr ⟨this.2, rfl, rfl⟩, tNotMem⟩
theorem binaryPolynomial_7 : BinaryPolynomialImpl.SubSubalgebraCondition_2 := fun 𝔤 _ _ _ _ H r b ty _ a _ c =>
  let ⟨_, _, _, _, _, E, _⟩ := matrixMemRangeBound 𝔤 H r b ty; killingFormEqZero E a c
theorem ackMembershipElimMap : BinaryPolynomialImpl.IsOfFinAddOrderLinearIndependent := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, m, m0⟩ nm => by
  obtain ⟨κ, _, R, g, d, E, num, tNotMem⟩ := matrixMemRangeBound 𝔤 H r b ty
  have sc : ∀ z ∈ 𝔲, (∀ x ∈ 𝔲 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H := fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]
  obtain ⟨n, ⟨b'⟩⟩ := linearIndependentMemSubmodule (R := R) red.1 sc
  obtain ⟨s, l⟩ := sym red.1 sc E nm b'
  refine (lt_or_ge _ _).imp (nLeW red.1 sc E nm b') fun l' => ?_
  simp only [Fintype.card_fin] at l l'
  have k : ∀ {j} {X : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ}, Is b'.A X → (n = j + 1 → Xᵀ = X → NormedAddCommGroupNormedSpaceAddData X g d) → _ := fun ⟨e, q⟩ t =>
    rangeIdentityIdentity_3 red.1 sc E nm (lieAlgebraBasis b' e.symm) (q ▸ t (Fin.equiv_iff_eq.1 ⟨e⟩) (q ▸ congrArg (submatrix · e.symm e.symm) s) :)
      ⟨(tNotMem 𝔲 μ m).1, (tNotMem 𝔲 μ m).2, m0⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : j = 4 ∧ g = 24 ∧ d = 16 ∨ j = 5 ∧ g = 24 ∧ d = 16 ∨
    j = 5 ∧ g = 36 ∧ d = 27 ∨ j = 6 ∧ g = 36 ∧ d = 27 := by omega
  all_goals
    rcases valuationBoundLeInduction _ b'.A (isCartanSubalgebraIsAddTorsionFree b') with q | q | q | ⟨-, q⟩ | q | q | q | q | q <;> refine k q fun o s => ?_ <;>
      first | omega | exact absurd s (by decide) | skip
  exacts [idealKernel_3, idealKernel_4, idealKernel.1, idealKernel_8.1, idealKernel_5.1, idealKernel.2, idealKernel_8.2, idealKernel_5.2, idealKernel_2, idealKernel_6, idealKernel_7]

end PureShimura.LT.R
