import P.PureShimuraVarieties.RootsAndWeights.Nonnegative

set_option autoImplicit false
set_option synthInstance.maxSize 4000
namespace PureShimura.MinusculeWeights.T
open Matrix Finset PureShimura.LT.R CartanMatrix

def finiteDimensionalAdjoin (n : ℕ) (L : List (List ℤ)) (h : (L.map (aevalMemSubmodule_2 n)).Nodup := by decide +kernel) : Finset (submoduleZMod_13 n) := ⟨L.map (aevalMemSubmodule_2 n), h⟩
def synthInstanceCheckSynthOrder := finiteDimensionalAdjoin 6
  [[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,1],[0,0,0,1,1,1],[0,1,0,1,1,1],[0,0,1,1,1,1],[0,1,1,1,1,1],[1,0,1,1,1,1],
   [1,1,1,1,1,1],[0,1,1,2,1,1],[1,1,1,2,1,1],[0,1,1,2,2,1],[1,1,2,2,1,1],[1,1,1,2,2,1],[0,1,1,2,2,2],[1,1,2,2,2,1],
   [1,1,1,2,2,2],[1,1,2,3,2,1],[1,1,2,2,2,2],[1,2,2,3,2,1],[1,1,2,3,2,2],[1,2,2,3,2,2],[1,1,2,3,3,2],[1,2,2,3,3,2],
   [1,2,2,4,3,2],[1,2,3,4,3,2],[2,2,3,4,3,2]]
def valuationSubringMembership := finiteDimensionalAdjoin 7
  [[0,0,0,0,0,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,1],[0,0,0,0,1,1,1],[0,0,0,1,1,1,1],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],
   [0,1,1,1,1,1,1],[1,0,1,1,1,1,1],[1,1,1,1,1,1,1],[0,1,1,2,1,1,1],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,1,1,1],
   [1,1,1,2,2,1,1],[0,1,1,2,2,2,1],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[0,1,1,2,2,2,2],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],
   [1,1,1,2,2,2,2],[1,2,2,3,2,1,1],[1,1,2,3,2,2,1],[1,1,2,2,2,2,2],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,1,2,3,2,2,2],
   [1,2,2,3,3,2,1],[1,2,2,3,2,2,2],[1,1,2,3,3,2,2],[1,2,2,4,3,2,1],[1,2,2,3,3,2,2],[1,1,2,3,3,3,2],[1,2,3,4,3,2,1],
   [1,2,2,4,3,2,2],[1,2,2,3,3,3,2],[2,2,3,4,3,2,1],[1,2,3,4,3,2,2],[1,2,2,4,3,3,2],[2,2,3,4,3,2,2],[1,2,3,4,3,3,2],
   [1,2,2,4,4,3,2],[2,2,3,4,3,3,2],[1,2,3,4,4,3,2],[2,2,3,4,4,3,2],[1,2,3,5,4,3,2],[2,2,3,5,4,3,2],[1,3,3,5,4,3,2],
   [2,3,3,5,4,3,2],[2,2,4,5,4,3,2],[2,3,4,5,4,3,2],[2,3,4,6,4,3,2],[2,3,4,6,5,3,2],[2,3,4,6,5,4,2],[2,3,4,6,5,4,3]]
theorem kernelIdealInclusion_2 {𝓜 : Set (submoduleZMod_13 6)} (h : BsImpl E₆) (m : ∀ μ ∈ 𝓜, ColDetAbsoluteValueColData E₆ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : IsAlgClosedRangeCondition E₆ 𝓜 := by
  have a : E₆ *ᵥ ![2, 0, 4, 3, 2, 1] = (3 : ℤ) • ![0, -1, 1, 0, 0, 0] := by decide +kernel
  refine isTranscendenceBasisEmpty _ (fun x _ => idealInclusion (.inr rfl) a (b := ![-1, 0, 1, 0, -1, 1])
    (V := !![2, 1, 1, 2, 2, 0; 1, 2, 2, 3, 2, 1; 3, 2, 2, 4, 4, 0; 3, 3, 3, 6, 5, 1; 2, 2, 2, 4, 4, 1; 1, 1, 1, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![5, 4, 3, 2, 0] = univ.erase (1 : Fin 6) := by decide +kernel
  exact h.matrixInProof_170 (j := 1) (ϖ := Pi.single 5 1) (θ := ![1, 2, 2, 3, 2, 1]) (s := synthInstanceCheckSynthOrder) (col := {0, 3, 5}) (g := ![5, 4, 3, 2, 0]) (k := 0)
    (β := finiteDimensionalAdjoin 6 [[1,1,1,1,0,0],[0,1,1,1,1,0],[0,1,1,2,1,1],[1,1,1,2,2,1]]) (by unfold RangeStepCondition Std; decide +kernel)
    (by unfold ComapIdentityIsGaloisCondition SubmoduleMatrixCondition; decide +kernel) (h.auxTerm three_pos a (by decide +kernel)) l (h.evalIffFilter m z c)
    (by rw [← e]; exact h.triv (differentialEqAevalAeval (by decide +kernel) (by decide)) (valueNeZero_304 (j := 2) l (h.evalIffFilter m z c) (by decide +kernel)))
theorem kernelIdealInclusion {𝓜 : Set (submoduleZMod_13 7)} (h : BsImpl E₇) (m : ∀ μ ∈ 𝓜, ColDetAbsoluteValueColData E₇ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : IsAlgClosedRangeCondition E₇ 𝓜 := by
  have a : E₇ *ᵥ ![0, 1, 0, 2, 3, 2, 1] = (2 : ℤ) • ![0, 0, -1, 0, 1, 0, 0] := by decide +kernel
  refine isTranscendenceBasisEmpty _ (fun x _ => idealInclusion (.inl rfl) a (b := ![0, 1, 0, 0, 1, 0, 1])
    (V := !![2, 2, 3, 4, 3, 2, 1; 2, 3, 4, 6, 4, 3, 1; 3, 4, 6, 8, 6, 4, 2; 4, 5, 8, 12, 8, 6, 2;
      3, 3, 6, 9, 6, 5, 1; 2, 2, 4, 6, 4, 4, 1; 1, 1, 2, 3, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![6, 5, 4, 3, 1] = (univ.erase (0 : Fin 7)).erase 2 := by decide +kernel
  exact h.matrixInProof_170 (j := 0) (ϖ := Pi.single 6 1) (θ := ![2, 2, 3, 4, 3, 2, 1]) (s := valuationSubringMembership) (col := {0, 3, 5}) (g := ![6, 5, 4, 3, 1]) (k := 0)
    (β := finiteDimensionalAdjoin 7 [[1,0,0,0,0,0,0],[1,1,2,2,2,1,0],[1,1,2,3,2,1,1],[1,2,2,3,2,2,1]]) (by unfold RangeStepCondition Std; decide +kernel)
    (by unfold ComapIdentityIsGaloisCondition SubmoduleMatrixCondition; decide +kernel) (h.auxTerm two_pos a (by decide +kernel)) l (h.evalIffFilter m z c)
    (by rw [e]; exact h.appIdentity_4 (θ := 0) (β := finiteDimensionalAdjoin 7 [[0,0,1,1,1,0,0],[0,1,1,1,1,1,0],[0,1,1,2,1,1,1]]) (by unfold ComapIdentityIsGaloisCondition SubmoduleMatrixCondition; decide +kernel) l (h.evalIffFilter m z c))
theorem rangeInclusion_4 {x y : submoduleZMod_13 4} : submoduleResidueField (D 4) x y ↔ (x 0 + x 2) % 2 = (y 0 + y 2) % 2 ∧ (x 0 + x 3) % 2 = (y 0 + y 3) % 2 := by
  have : D 4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by decide
  simp only [submoduleResidueField, this, funext_iff, Fin.forall_fin_succ, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨fun ⟨v, e⟩ => ?_, fun e => let d := x - y; ⟨![d 0 + d 1 + (d 2 + d 3) / 2, d 0 + 2 * d 1 + d 2 + d 3,
    d 1 + d 2 + (d 0 + d 3) / 2, d 1 + d 3 + (d 0 + d 2) / 2], ?_⟩⟩
  · simp at e; omega
  simp [d]; omega
theorem rangeInclusionUniv {𝓜 : Set (submoduleZMod_13 4)} (h : BsImpl (D 4)) (m : ∀ μ ∈ 𝓜, ColDetAbsoluteValueColData (D 4) μ) (z : ∃ x ∈ 𝓜, x ≠ 0) (o : ∀ x ∈ 𝓜, (x 0 + x 2) % 2 = 0) :
    IsAlgClosedRangeCondition (D 4) 𝓜 := by
  refine isTranscendenceBasisEmpty {0, ![1, -1, 1, 0], -![1, -1, 1, 0]} (fun x a => ?_) fun 𝓝 l c => ?_
  · have := o x a
    simp [rangeInclusion_4]; omega
  have e : univ.image ![0, 1, 2] = univ.erase (3 : Fin 4) := by decide +kernel
  exact h.matrixInProof_170 (j := 3) (ϖ := Pi.single 0 1) (θ := 0) (s := finiteDimensionalAdjoin 4 [[0,0,0,0],[1,0,0,0],[1,1,0,0],[1,1,1,0],[1,1,0,1],[1,1,1,1],[1,2,1,1],[2,2,1,1]])
    (col := {1}) (g := ![0, 1, 2]) (k := 0) (β := finiteDimensionalAdjoin 4 [[0,0,0,1],[1,2,1,1]]) (by unfold RangeStepCondition Std; decide +kernel)
    (by unfold ComapIdentityIsGaloisCondition SubmoduleMatrixCondition; decide +kernel) (h.auxTerm (v := ![1, 0, 1, 0]) two_pos (by decide +kernel) (by decide +kernel)) l (h.evalIffFilter m z c)
    (by rw [← e]; exact h.triv (differentialEqAevalAeval (by decide +kernel) (by decide)) (valueNeZero_304 (j := 0) l (h.evalIffFilter m z c) (by decide +kernel)))

end PureShimura.MinusculeWeights.T
