import P.PureShimuraVarieties.RootsAndWeights.StarLie
import P.PureShimuraVarieties.RootsAndWeights.CartanMatrixEvenIff
import P.PureShimuraVarieties.RootsAndWeights.Nonnegative3
import P.PureShimuraVarieties.RootsAndWeights.ValMkCartanMatrix

set_option autoImplicit false
namespace PureShimura.MinusculeWeights.T
open Matrix Finset PureShimura.Lie PureShimura.LT
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {x y z : submoduleZMod_13 r}

theorem singleInProof_29 (x : submoduleZMod_13 r) (i : Fin r) : TwoNegCondition A x (x - A *ᵥ Pi.single i (x i)) :=
  ⟨_, SingleLieSubalgebraCases.z.s 0 i, by rw [zero_vecMul, sub_zero, zero_add]⟩
theorem mulVecAddSubSub (a : TwoNegCondition A x y) (b : TwoNegCondition A y z) : TwoNegCondition A x z := by
  obtain ⟨m, o, rfl⟩ := a
  obtain ⟨m', o', rfl⟩ := b
  refine ⟨m + m', ?_, by rw [mulVec_add, sub_sub]⟩
  induction o' with
  | z => rwa [add_zero]
  | s k i _ h => rw [← add_assoc, sub_sub, ← vecMul_transpose, ← add_vecMul]; exact h.s _ i
theorem mvPolynomialEqAeval_3 : MatrixSubmoduleZModCondition := fun r A 𝓜 aevalIff_3 sym l m z => by
  obtain ⟨N, matrixInProof⟩ := existsPosNeIff aevalIff_3 sym
  have h : BsImpl A := ⟨sym, aevalIff_3.two, aevalIff_3.neg, matrixInProof.pos, by simpa using l, fun S _ n c =>
    coe_eq_univ.1 (aevalIff_3.con S n fun i a j => c i a j (mem_univ j))⟩
  have auxTerm : ∀ μ ∈ 𝓜, ColDetAbsoluteValueColData A μ := fun μ a v q => m μ a v (matrixInProof.natAbsStrongInductionOn q.1)
  suffices IsAlgClosedRangeCondition A 𝓜 by
    obtain ⟨e, f, a, t⟩ := this
    refine ⟨e, f, fun μ k => (h.existsEncArr e).expInProof_72 (fun x => ⟨0, .z, by rw [mulVec_zero, sub_zero]⟩) (fun x _ i => mulVecAddSubSub (singleInProof_29 x i))
      (fun x y i p => ?_) ((auxTerm μ k).existsEncArr e) ?_ (a μ k), t⟩
    · convert mulVecAddSubSub p (singleInProof_29 _ i) using 1
      rw [sub_sub, ← mulVec_add, ← Pi.single_add, Pi.sub_apply, show (A.submatrix e e *ᵥ Pi.single i (y i)) i = 2 * y i from
        (dotProduct_single _ _ _).trans (congrArg (· * _) (aevalIff_3.two _)), show y i + (y i - 2 * y i) = 0 by ring, Pi.single_zero,
        mulVec_zero, sub_zero]
    obtain ⟨_, _, _, _, _, _, t⟩ := t
    exact (t.mu _ ⟨μ, k, rfl⟩).1
  have k : ∀ {n} {X : Matrix (Fin n) (Fin n) ℤ}, Is A X →
      (∀ {𝓝}, BsImpl X → (∀ μ ∈ 𝓝, ColDetAbsoluteValueColData X μ) → (∃ x ∈ 𝓝, x ≠ 0) → IsAlgClosedRangeCondition X 𝓝) → IsAlgClosedRangeCondition A 𝓜 := fun ⟨e, q⟩ t => by
    obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
    subst q
    obtain ⟨x, a, d⟩ := z
    exact isTranscendenceBasisInProof_6 e.symm (t (h.existsEncArr _) (Set.forall_mem_image.2 fun x a => (auxTerm x a).existsEncArr _)
      ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e i))⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 1 := ⟨r - 2, by omega⟩
  rcases valuationBoundLeInduction _ A aevalIff_3 with q | q | q | ⟨l, q⟩ | q | q | q | q | q
  · exact k q cartanMatrixInProof_3
  · exact k q fun h => (cartanMatrixExtIff h).elim
  · exact k q fun h => (symCartanMatrix h).elim
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact k q cartanMatrixInProof_2
  exacts [k q kernelIdealInclusion_2, k q kernelIdealInclusion, k q cartanMatrixInProof, k q fun h => absurd h.sym (by decide), k q fun h => absurd h.sym (by decide)]

end PureShimura.MinusculeWeights.T
