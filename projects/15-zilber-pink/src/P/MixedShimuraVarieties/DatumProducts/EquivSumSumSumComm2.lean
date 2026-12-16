import P.MixedShimuraVarieties.DatumProducts.FromBlocksIdentity

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
open Matrix Complex SiegelModularVarieties

variable {g₁ r₁ g r : ℕ}

def equivSumSumSumComm (g₁ r₁ g r : ℕ) : idealMvPowerSeries_2 (g₁ + r₁) ⊕ idealMvPowerSeries_2 (g + r) ≃ idealMvPowerSeries_2 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((elimBoxEq g₁ r₁ g r).sumCongr (elimBoxEq g₁ r₁ g r))

theorem reindexIdentity_4 {R : Type} [Zero R] (A : matrixSymplecticGroup (g₁ + r₁) R) (B : matrixSymplecticGroup (g + r) R) :
    rootMultiplicityEqD A B = reindex (equivSumSumSumComm g₁ r₁ g r) (equivSumSumSumComm g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

theorem fromBlocksIdentity_7 {R : Type} [Zero R] (A : matrixSymplecticGroup (g₁ + r₁) R) (B : matrixSymplecticGroup (g + r) R) (u v) :
    rootMultiplicityEqD A B (equivSumSumSumComm g₁ r₁ g r u) (equivSumSumSumComm g₁ r₁ g r v) = fromBlocks A 0 0 B u v := by
  simp [reindexIdentity_4, reindex_apply]

theorem inlIdentity_23 (a : Fin (g₁ + r₁)) : equivSumSumSumComm g₁ r₁ g r (.inl (.inl a)) = .inl (elimBoxEq g₁ r₁ g r (.inl a)) := by
  simp [equivSumSumSumComm, Equiv.sumSumSumComm]
theorem inlEqInr (a : Fin (g₁ + r₁)) : equivSumSumSumComm g₁ r₁ g r (.inl (.inr a)) = .inr (elimBoxEq g₁ r₁ g r (.inl a)) := by
  simp [equivSumSumSumComm, Equiv.sumSumSumComm]
theorem inrEqInl (b : Fin (g + r)) : equivSumSumSumComm g₁ r₁ g r (.inr (.inl b)) = .inl (elimBoxEq g₁ r₁ g r (.inr b)) := by
  simp [equivSumSumSumComm, Equiv.sumSumSumComm]
theorem inrIdentity_12 (b : Fin (g + r)) : equivSumSumSumComm g₁ r₁ g r (.inr (.inr b)) = .inr (elimBoxEq g₁ r₁ g r (.inr b)) := by
  simp [equivSumSumSumComm, Equiv.sumSumSumComm]

theorem mulIdentity_100 {R : Type} [Semiring R] (A A' : matrixSymplecticGroup (g₁ + r₁) R) (B B' : matrixSymplecticGroup (g + r) R) :
    rootMultiplicityEqD A B * rootMultiplicityEqD A' B' = rootMultiplicityEqD (A * A') (B * B') := by
  rw [reindexIdentity_4, reindexIdentity_4, reindexIdentity_4, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem reindexIdentityTransposeReindexEq {R : Type} [Zero R] (A : matrixSymplecticGroup (g₁ + r₁) R) (B : matrixSymplecticGroup (g + r) R) :
    (rootMultiplicityEqD A B)ᵀ = rootMultiplicityEqD Aᵀ Bᵀ := by
  rw [reindexIdentity_4, reindexIdentity_4, transpose_reindex, fromBlocks_transpose]
  simp

theorem surjectiveMapApplyEq {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : matrixSymplecticGroup (g₁ + r₁) R) (B : matrixSymplecticGroup (g + r) R) : (rootMultiplicityEqD A B).map f = rootMultiplicityEqD (A.map f) (B.map f) := by
  ext x y
  obtain ⟨u, rfl⟩ := (equivSumSumSumComm g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (equivSumSumSumComm g₁ r₁ g r).surjective y
  simp only [map_apply, fromBlocksIdentity_7]
  rcases u with u | u <;> rcases v with v | v <;> simp [hf]

theorem addIdentity_1283 : (J (Fin ((g₁ + g) + (r₁ + r))) ℤ) = rootMultiplicityEqD (J (Fin (g₁ + r₁)) ℤ) (J (Fin (g + r)) ℤ) := by
  ext x y
  obtain ⟨u, rfl⟩ := (equivSumSumSumComm g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (equivSumSumSumComm g₁ r₁ g r).surjective y
  rw [fromBlocksIdentity_7]
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [inlIdentity_23, inlEqInr, inrEqInl, inrIdentity_12, Matrix.J, one_apply, (elimBoxEq g₁ r₁ g r).injective.eq_iff]

theorem symplecticGroupMembership_18 (γ₁ : submoduleAddSubmonoid (g₁ + r₁)) (γ : submoduleAddSubmonoid (g + r)) :
    rootMultiplicityEqD γ₁.1 γ.1 ∈ symplecticGroup (Fin ((g₁ + g) + (r₁ + r))) ℤ := by
  rw [SymplecticGroup.mem_iff, addIdentity_1283 (g₁ := g₁) (r₁ := r₁) (g := g) (r := r), reindexIdentityTransposeReindexEq, mulIdentity_100,
    mulIdentity_100, SymplecticGroup.mem_iff.1 γ₁.2, SymplecticGroup.mem_iff.1 γ.2]

theorem inlIdentity_111 {g r : ℕ} (γ : matrixSymplecticGroup (g + r) ℤ) (hγ : ∀ j, γ *ᵥ low ℤ g j = low ℤ g j) (j : Fin r) (y) :
    γ y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then 1 else 0 := by
  have := congrFun (hγ j) y
  simpa [mulVec, dotProduct, low, Pi.single_apply] using this

theorem lowIdentity_22 (γ₁ : submoduleAddSubmonoid (g₁ + r₁)) (γ : submoduleAddSubmonoid (g + r)) (h₁ : baseVarInProof γ₁) (h : baseVarInProof γ) (j : Fin (r₁ + r)) :
    rootMultiplicityEqD γ₁.1 γ.1 *ᵥ low ℤ (g₁ + g) j = low ℤ (g₁ + g) j := by
  ext x
  obtain ⟨u, rfl⟩ := (equivSumSumSumComm g₁ r₁ g r).surjective x
  have hc : ∀ k, (rootMultiplicityEqD γ₁.1 γ.1 *ᵥ Pi.single k 1) (equivSumSumSumComm g₁ r₁ g r u) = rootMultiplicityEqD γ₁.1 γ.1 (equivSumSumSumComm g₁ r₁ g r u) k := by
    intro k; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [low]
  induction j using Fin.addCases with
  | left j₁ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.castAdd r j₁)) : idealMvPowerSeries_2 ((g₁ + g) + (r₁ + r))) =
        equivSumSumSumComm g₁ r₁ g r (.inl (.inl (Fin.natAdd g₁ j₁))) := by rw [inlIdentity_23, inlEqNatAdd]
    rw [hk, hc, fromBlocksIdentity_7]; simp only [Pi.single_apply, (equivSumSumSumComm g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simpa using inlIdentity_111 γ₁.1 h₁ j₁ y
    · simp
  | right j₂ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j₂)) : idealMvPowerSeries_2 ((g₁ + g) + (r₁ + r))) =
        equivSumSumSumComm g₁ r₁ g r (.inr (.inl (Fin.natAdd g j₂))) := by rw [inrEqInl, inrEqNatAdd]
    rw [hk, hc, fromBlocksIdentity_7]; simp only [Pi.single_apply, (equivSumSumSumComm g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simp
    · simpa using inlIdentity_111 γ.1 h j₂ y

theorem toBlocksIdentity (M : matrixSymplecticGroup (g₁ + r₁) ℂ) (N : matrixSymplecticGroup (g + r) ℂ) :
    (rootMultiplicityEqD M N).toBlocks₁₁ = boundedDegreeMembership M.toBlocks₁₁ N.toBlocks₁₁ ∧ (rootMultiplicityEqD M N).toBlocks₁₂ = boundedDegreeMembership M.toBlocks₁₂ N.toBlocks₁₂ ∧
    (rootMultiplicityEqD M N).toBlocks₂₁ = boundedDegreeMembership M.toBlocks₂₁ N.toBlocks₂₁ ∧ (rootMultiplicityEqD M N).toBlocks₂₂ = boundedDegreeMembership M.toBlocks₂₂ N.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext x y
    obtain ⟨a, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective x
    obtain ⟨b, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective y
    rw [fromBlocksIdentity_11]
    simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [← inlIdentity_23, ← inlEqInr, ← inrEqInl, ← inrIdentity_12, fromBlocksIdentity_7] <;> simp

theorem reindexIdentity_2 (s : Pt (g₁ + r₁)) (T : Pt (g + r)) :
    boundedDegreeMembership s T = reindex (elimBoxEq g₁ r₁ g r) (elimBoxEq g₁ r₁ g r) (fromBlocks s 0 0 T) := rfl

theorem mulIdentity_441 (A A' : Pt (g₁ + r₁)) (B B' : Pt (g + r)) : boundedDegreeMembership A B * boundedDegreeMembership A' B' = boundedDegreeMembership (A * A') (B * B') := by
  rw [reindexIdentity_2, reindexIdentity_2, reindexIdentity_2, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem addIdentity_231 (A A' : Pt (g₁ + r₁)) (B B' : Pt (g + r)) : boundedDegreeMembership A B + boundedDegreeMembership A' B' = boundedDegreeMembership (A + A') (B + B') := by
  ext x y
  obtain ⟨a, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective x
  obtain ⟨b, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective y
  simp only [Matrix.add_apply, fromBlocksIdentity_11]
  rcases a with a | a <;> rcases b with b | b <;> simp

theorem addEqOne_22 : boundedDegreeMembership (1 : Pt (g₁ + r₁)) (1 : Pt (g + r)) = 1 := by
  rw [reindexIdentity_2, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem invEqLeftInvMulIdentityEq (A : Pt (g₁ + r₁)) (B : Pt (g + r)) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (boundedDegreeMembership A B)⁻¹ = boundedDegreeMembership A⁻¹ B⁻¹ := by
  apply inv_eq_left_inv
  rw [mulIdentity_441, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB),
    addEqOne_22]

theorem denIdentity_14 (γ₁ : matrixSymplecticGroup (g₁ + r₁) ℤ) (γ : matrixSymplecticGroup (g + r) ℤ) (s : Pt (g₁ + r₁)) (T : Pt (g + r)) :
    den (rootMultiplicityEqD γ₁ γ) (boundedDegreeMembership s T) = boundedDegreeMembership (den γ₁ s) (den γ T) := by
  simp only [den, surjectiveMapApplyEq _ Int.cast_zero, (toBlocksIdentity _ _).2.2.1, (toBlocksIdentity _ _).2.2.2, mulIdentity_441, addIdentity_231]

theorem arithmeticActionIdentity_163 (γ₁ : matrixSymplecticGroup (g₁ + r₁) ℤ) (γ : matrixSymplecticGroup (g + r) ℤ) (s : Pt (g₁ + r₁)) (T : Pt (g + r))
    (hs : (den γ₁ s).det ≠ 0) (hT : (den γ T).det ≠ 0) :
    arithmeticActionImpl (rootMultiplicityEqD γ₁ γ) (boundedDegreeMembership s T) = boundedDegreeMembership (arithmeticActionImpl γ₁ s) (arithmeticActionImpl γ T) := by
  have hd := denIdentity_14 γ₁ γ s T
  unfold arithmeticActionImpl
  rw [hd, invEqLeftInvMulIdentityEq _ _ hs hT]
  simp only [surjectiveMapApplyEq _ Int.cast_zero, (toBlocksIdentity _ _).1, (toBlocksIdentity _ _).2.1, mulIdentity_441, addIdentity_231]

theorem denNeZero_9 (hL2 : SiegelModularVarieties.TendstoFilterCondition) (h2 : CharZeroSymplecticGroupCondition) (h3 : MorGtIsSymmCondition) {g r : ℕ} (γ : submoduleAddSubmonoid (g + r)) (hγ : baseVarInProof γ)
    (T : Pt (g + r)) (hT : T ∈ detEqUniv g r) : (den γ.1 T).det ≠ 0 := by
  rw [(h3 g r).2.2.1 γ hγ T]
  obtain ⟨_, γ₀, b, c, h0, _⟩ := (h2 g r).2.2.1 γ hγ
  rw [← h0]
  exact (((hL2 g).2.1 γ₀).2 (rankLeMinpoly T) hT.2).1

theorem baseVarEqArithmeticAction_2 (hL2 : SiegelModularVarieties.TendstoFilterCondition) (h2 : CharZeroSymplecticGroupCondition) (h3 : MorGtIsSymmCondition) (γ₁ : submoduleAddSubmonoid (g₁ + r₁)) (γ : submoduleAddSubmonoid (g + r)) (h₁ : baseVarInProof γ₁) (h : baseVarInProof γ) :
    ∃ δ : submoduleAddSubmonoid ((g₁ + g) + (r₁ + r)), baseVarInProof δ ∧ δ.1 = rootMultiplicityEqD γ₁.1 γ.1 ∧
      ∀ s ∈ detEqUniv g₁ r₁, ∀ T ∈ detEqUniv g r, arithmeticActionImpl δ.1 (boundedDegreeMembership s T) = boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl γ.1 T) := by
  refine ⟨⟨rootMultiplicityEqD γ₁.1 γ.1, symplecticGroupMembership_18 γ₁ γ⟩, fun j => lowIdentity_22 γ₁ γ h₁ h j, rfl, ?_⟩
  intro s hs T hT
  exact arithmeticActionIdentity_163 _ _ _ _ (denNeZero_9 hL2 h2 h3 γ₁ h₁ s hs) (denNeZero_9 hL2 h2 h3 γ h T hT)

end OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
