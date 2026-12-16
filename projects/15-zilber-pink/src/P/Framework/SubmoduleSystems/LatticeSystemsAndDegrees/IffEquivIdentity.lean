module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace FinSubfieldOverData
variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sIdentity_6 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := SubmoduleSystem.Sub.ext h

omit [Fintype κ] in
theorem arithmeticActionEqSum (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : arithmeticAction A.M.W t x k = ∑ i, t k i • x i := rfl

theorem specIffTop (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (SubmoduleSystem.Sub.map t S).1 ↔ ∃ y ∈ S.1, arithmeticAction A.M.W t y = x := Iff.rfl

theorem submoduleSystemIffArithmeticAction (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (SubmoduleSystem.Sub.comap t S).1 ↔ arithmeticAction A.M.W t x ∈ S.1 := Iff.rfl

theorem inlIff (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (directSumSubspace S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem submoduleSystemIff {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  SubmoduleSystem.Sub.submoduleSystemIff

theorem subIff_3 (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem iffIff (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction A.M.W (reindexMatrix ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [arithmeticActionEqSum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [reindexMatrix, this]
  · simp

theorem arithmeticActionEqInl (x : ι ⊕ κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [arithmeticActionEqSum, intMatrixCast, projLeftMatrix]

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (x : κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  cases j with
  | inl i => simp [arithmeticActionEqSum, intMatrixCast, inclRightMatrix]
  | inr k =>
    rw [arithmeticActionEqSum, Finset.sum_eq_single k]
    · simp [intMatrixCast, inclRightMatrix]
    · intro i _ hik
      have : (Sum.inr k : ι ⊕ κ) ≠ .inr i := fun h => hik (Sum.inr_injective h).symm
      simp [intMatrixCast, inclRightMatrix, this]
    · simp

theorem iffSub (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  change (∃ y ∈ S.1, arithmeticAction A.M.W (reindexMatrix ℚ e) y = x) ↔ _
  simp only [arithmeticActionIdentity_15]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, funext fun k => by simp⟩

theorem castRingHomIffElim (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (firstProjection S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  change (∃ y ∈ S.1, arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) y = x) ↔ _
  simp only [arithmeticActionEqInl]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    funext j; cases j <;> rfl
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, rfl⟩

theorem flatIffElim (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  change arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x ∈ S.1 ↔ _
  rw [arithmeticActionCastRingHom]

open Classical in
theorem arithmeticActionIdentity_120 (j : ι) (x : ι → A.M.W) :
    arithmeticAction A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  funext u
  show (∑ i, (if i = j then (1 : ℚ) else 0) • x i) = x j
  simp

theorem equivIdentity_4 (U : ι → A.M.Sub Unit) : BinaryForms.piSubspace U = reindexSubspace (Equiv.uniqueProd ι Unit) (SubmoduleSystem.Sub.pi U) := by
  refine le_antisymm (SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_) ?_
  · rw [iffSub, submoduleSystemIff]
    intro j
    have hle : BinaryForms.piSubspace U ≤ _ := iInf_le _ j
    have hj := SubmoduleSystem.Sub.iffIffConst.1 hle hx
    change arithmeticAction A.M.W _ x ∈ (U j).1 at hj
    rw [arithmeticActionIdentity_120] at hj
    simpa using hj
  · unfold BinaryForms.piSubspace
    refine le_iInf fun j => SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_
    change arithmeticAction A.M.W _ x ∈ (U j).1
    rw [arithmeticActionIdentity_120]
    rw [iffSub, submoduleSystemIff] at hx
    simpa using hx j

theorem iffEquivIdentity (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (BinaryForms.piSubspace U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [equivIdentity_4, iffSub, submoduleSystemIff]
  simp

end FinSubfieldOverData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
