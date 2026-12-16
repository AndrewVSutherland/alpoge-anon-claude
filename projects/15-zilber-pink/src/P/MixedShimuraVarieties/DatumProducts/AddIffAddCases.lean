import P.MixedShimuraVarieties.DatumProducts.CastAddNatAdd

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
open Matrix Complex SiegelModularVarieties

variable {g₁ r₁ g r : ℕ}

theorem fromBlocksIdentity_37 (s : Pt (g₁ + r₁)) (T : Pt (g + r)) (x y) :
    boundedDegreeMembership s T x y = fromBlocks s 0 0 T ((elimBoxEq g₁ r₁ g r).symm x) ((elimBoxEq g₁ r₁ g r).symm y) := by
  simp [boundedDegreeMembership, reindex_apply]
@[simp] theorem castAddEqInl (i : Fin g₁) : (elimBoxEq g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.castAdd g i)) = .inl (Fin.castAdd r₁ i) := by
  rw [Equiv.symm_apply_eq, inlEqCastAdd]
@[simp] theorem natAddEqInl (j : Fin r₁) : (elimBoxEq g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = .inl (Fin.natAdd g₁ j) := by
  rw [Equiv.symm_apply_eq, inlEqNatAdd]
@[simp] theorem castAddEqInr (i : Fin g) : (elimBoxEq g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i)) = .inr (Fin.castAdd r i) := by
  rw [Equiv.symm_apply_eq, inrEqCastAdd]
@[simp] theorem natAddEqInr (j : Fin r) : (elimBoxEq g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = .inr (Fin.natAdd g j) := by
  rw [Equiv.symm_apply_eq, inrEqNatAdd]

theorem submatrixIdentityEq (s : Pt (g₁ + r₁)) (T : Pt (g + r)) : rankLeMinpoly (boundedDegreeMembership s T) = DDImpl (rankLeMinpoly s) (rankLeMinpoly T) := by
  apply mEqN_6 <;> intro i j <;> simp [rankLeMinpoly, fromBlocksIdentity_37]
theorem submatrixNatAddEq (s : Pt (g₁ + r₁)) (T : Pt (g + r)) : zzImpl (boundedDegreeMembership s T) = DDImpl (zzImpl s) (zzImpl T) := by
  apply mEqN_6 <;> intro i j <;> simp [zzImpl, fromBlocksIdentity_37]
theorem submatrixIdentity_52 (s : Pt (g₁ + r₁)) (T : Pt (g + r)) :
    (boundedDegreeMembership s T).submatrix (Fin.natAdd (g₁ + g)) (Fin.natAdd (g₁ + g)) =
      DDImpl (s.submatrix (Fin.natAdd g₁) (Fin.natAdd g₁)) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  apply mEqN_6 <;> intro i j <;> simp [fromBlocksIdentity_37]
theorem transposeApplyEq_2 (s : Pt (g₁ + r₁)) (T : Pt (g + r)) : (boundedDegreeMembership s T)ᵀ = boundedDegreeMembership sᵀ Tᵀ := by
  ext x y; simp only [transpose_apply, fromBlocksIdentity_37]
  rcases (elimBoxEq g₁ r₁ g r).symm x with a | a <;> rcases (elimBoxEq g₁ r₁ g r).symm y with b | b <;> simp
theorem sIdentity_15 {s s' : Pt (g₁ + r₁)} {T T' : Pt (g + r)} (h : boundedDegreeMembership s T = boundedDegreeMembership s' T') : s = s' ∧ T = T' := by
  constructor
  · ext a b; have := congrFun (congrFun h (elimBoxEq g₁ r₁ g r (.inl a))) (elimBoxEq g₁ r₁ g r (.inl b))
    simpa [fromBlocksIdentity_37] using this
  · ext a b; have := congrFun (congrFun h (elimBoxEq g₁ r₁ g r (.inr a))) (elimBoxEq g₁ r₁ g r (.inr b))
    simpa [fromBlocksIdentity_37] using this


section PD
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem starNonneg_2 {k : Type} [Fintype k] {M : Matrix k k ℝ} (hM : M.PosDef) (v : k → ℝ) : 0 ≤ star v ⬝ᵥ M *ᵥ v := by
  by_cases hvImpl : v = 0
  · simp [hvImpl]
  · exact le_of_lt (hM.dotProduct_mulVec_pos hvImpl)
theorem fromBlocksPosDef_8 {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) ?_
  intro x hx
  have e : star x ⬝ᵥ fromBlocks A 0 0 B *ᵥ x =
      star (fun a => x (Sum.inl a)) ⬝ᵥ A *ᵥ (fun a => x (Sum.inl a)) + star (fun a => x (Sum.inr a)) ⬝ᵥ B *ᵥ (fun a => x (Sum.inr a)) := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, mulVec]
  rw [e]
  by_cases hu : (fun a => x (Sum.inl a)) = 0
  · have hvImpl : (fun a => x (Sum.inr a)) ≠ 0 := by
      intro hvImpl; apply hx; funext c; rcases c with a | a
      · exact congrFun hu a
      · exact congrFun hvImpl a
    have := hB.dotProduct_mulVec_pos hvImpl; have := starNonneg_2 hA (fun a => x (Sum.inl a)); linarith
  · have := hA.dotProduct_mulVec_pos hu; have := starNonneg_2 hB (fun a => x (Sum.inr a)); linarith
end PD

section toRowsInProof_2
variable {m₁ m₂ : ℕ}
theorem aIdentity_154 {R : Type} [Zero R] {n₁ n₂ : ℕ} {A A' : Matrix (Fin m₁) (Fin n₁) R} {B B' : Matrix (Fin m₂) (Fin n₂) R}
    (h : DDImpl A B = DDImpl A' B') : A = A' ∧ B = B' := by
  constructor
  · ext i j; have := congrFun (congrFun h (Fin.castAdd m₂ i)) (Fin.castAdd n₂ j); simpa using this
  · ext i j; have := congrFun (congrFun h (Fin.natAdd m₁ i)) (Fin.natAdd n₁ j); simpa using this
theorem posDefIff_2 (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) :
    (DDImpl A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    have e1 : (DDImpl A B).submatrix (Fin.castAdd m₂) (Fin.castAdd m₂) = A := by ext i j; simp
    have e2 : (DDImpl A B).submatrix (Fin.natAdd m₁) (Fin.natAdd m₁) = B := by ext i j; simp
    exact ⟨e1 ▸ h.submatrix (Fin.castAdd_injective _ _), e2 ▸ h.submatrix (Fin.natAdd_injective _ _)⟩
  · rintro ⟨hA, hB⟩
    have : DDImpl A B = (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      simp [DDImpl, reindex_apply]
    rw [this]; exact (fromBlocksPosDef_8 hA hB).submatrix finSumFinEquiv.symm.injective
theorem isSymmIff_2 {R : Type} [CommRing R] (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₂) (Fin m₂) R) :
    (DDImpl A B).IsSymm ↔ A.IsSymm ∧ B.IsSymm := by
  constructor
  · intro h
    have : DDImpl Aᵀ Bᵀ = DDImpl A B := by
      rw [← h.eq]; apply mEqN_6 <;> intro i j <;> simp
    exact ⟨(aIdentity_154 this).1, (aIdentity_154 this).2⟩
  · rintro ⟨hA, hB⟩
    show (DDImpl A B)ᵀ = DDImpl A B
    apply mEqN_6 <;> intro i j <;> simp [hA.apply, hB.apply]
end toRowsInProof_2

variable {g₁ r₁ g r : ℕ}
theorem isSymmIff_3 (s : Pt (g₁ + r₁)) (T : Pt (g + r)) : (boundedDegreeMembership s T).IsSymm ↔ s.IsSymm ∧ T.IsSymm := by
  constructor
  · intro h
    have := sIdentity_15 (h.eq.symm.trans (transposeApplyEq_2 s T)).symm
    exact ⟨this.1, this.2⟩
  · rintro ⟨h1, h2⟩
    show (boundedDegreeMembership s T)ᵀ = boundedDegreeMembership s T
    rw [transposeApplyEq_2, h1.eq, h2.eq]

theorem addIff_5 (s : Pt (g₁ + r₁)) (T : Pt (g + r)) :
    boundedDegreeMembership s T ∈ detEqUniv (g₁ + g) (r₁ + r) ↔ s ∈ detEqUniv g₁ r₁ ∧ T ∈ detEqUniv g r := by
  have e : (boundedDegreeMembership s T).submatrix (Fin.castAdd (r₁ + r)) (Fin.castAdd (r₁ + r)) = DDImpl (rankLeMinpoly s) (rankLeMinpoly T) := submatrixIdentityEq s T
  simp only [detEqUniv, Set.mem_setOf_eq, pNeEval]
  rw [e, castAddEq _ (by simp), posDefIff_2, isSymmIff_2, isSymmIff_3]
  simp only [rankLeMinpoly]
  tauto


section CoreConditionGeneralPosition
variable {g₁ r₁ g r : ℕ}
theorem castAddIdentity_16 {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) (x : Fin (m₁ + m₂) → ℝ) :
    x ⬝ᵥ DDImpl A B *ᵥ x = (fun i => x (Fin.castAdd m₂ i)) ⬝ᵥ A *ᵥ (fun i => x (Fin.castAdd m₂ i)) +
      (fun i => x (Fin.natAdd m₁ i)) ⬝ᵥ B *ᵥ (fun i => x (Fin.natAdd m₁ i)) := by
  simp [dotProduct, mulVec, Fin.sum_univ_add]

theorem isUnitDet_23 {k : ℕ} {τ : Pt k} (h : τ ∈ pNeEval k) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 (ne_of_gt h.2.det_pos)

theorem morGtEqFromRows {s : Pt (g₁ + r₁)} {T : Pt (g + r)} (hs : s ∈ detEqUniv g₁ r₁) (hT : T ∈ detEqUniv g r) :
    morGt (boundedDegreeMembership s T) = fromRows (DDImpl (morGt s).toRows₁ (morGt T).toRows₁) (DDImpl (morGt s).toRows₂ (morGt T).toRows₂) := by
  have h1 : IsUnit ((rankLeMinpoly s).map im).det := isUnitDet_23 hs.2
  have h2 : IsUnit ((rankLeMinpoly T).map im).det := isUnitDet_23 hT.2
  simp only [morGt, submatrixIdentityEq, submatrixNatAddEq, castAddEq _ Complex.zero_re, castAddEq _ Complex.zero_im, matrixInvEqLeftInvEq _ _ h1 h2, mulIdentity_585,
    subIdentity_165, matrixEq_8, toRows₁_fromRows, toRows₂_fromRows]

theorem morGtToRowsEq {s : Pt (g₁ + r₁)} {T : Pt (g + r)} (hs : s ∈ detEqUniv g₁ r₁) (hT : T ∈ detEqUniv g r) :
    ssImpl (boundedDegreeMembership s T) = DDImpl (ssImpl s) (ssImpl T) := by
  have e : (morGt (boundedDegreeMembership s T)).toRows₂ = DDImpl (morGt s).toRows₂ (morGt T).toRows₂ := by rw [morGtEqFromRows hs hT, toRows₂_fromRows]
  simp only [ssImpl, e, matrixInProof_12, castAddEq _ Complex.ofReal_zero, matrixFromBlocksOneEq, submatrixNatAddEq, mulIdentity_585, addIdentity_490, matrixEq_7, submatrixIdentity_52]

theorem diagPosAddCases {m₁ m₂ : ℕ} {c : ℝ} {τ₁ : Pt m₁} {τ₂ : Pt m₂} (h1 : MatrixIsSymmHermiteHermiteData c τ₁) (h2 : MatrixIsSymmHermiteHermiteData c τ₂)
    (h : DDImpl τ₁ τ₂ ∈ pNeEval (m₁ + m₂)) : MatrixIsSymmHermiteHermiteData c (DDImpl τ₁ τ₂) := by
  have p1 : ∀ i, 0 < (τ₁ i i).im := fun i => by simpa using h1.1.2.diag_pos (i := i)
  have p2 : ∀ i, 0 < (τ₂ i i).im := fun i => by simpa using h2.1.2.diag_pos (i := i)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h1.2.1 i
    · simpa using h2.2.1 i
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.1 i j
    · simpa using (p1 i).le
    · simpa using (p2 i).le
    · simpa using h2.2.2.1 i j
  · intro x
    rw [castAddEq _ Complex.zero_im, castAddIdentity_16, Fin.sum_univ_add]
    have a1 := h1.2.2.2.1 (fun i => x (Fin.castAdd m₂ i))
    have a2 := h2.2.2.2.1 (fun i => x (Fin.natAdd m₁ i))
    simp only [castAddIdentity_5, natAddIdentity_6]
    linarith [mul_add c (∑ i, (τ₁ i i).im * x (Fin.castAdd m₂ i) ^ 2) (∑ i, (τ₂ i i).im * x (Fin.natAdd m₁ i) ^ 2)]
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.2.2 i j
    · norm_num
    · norm_num
    · simpa using h2.2.2.2.2 i j

theorem addIffAddCases (c : ℝ) (s : Pt (g₁ + r₁)) (T : Pt (g + r)) (hs : MorGtSubmoduleCondition c s) (hT : MorGtSubmoduleCondition c T) :
    MorGtSubmoduleCondition c (boundedDegreeMembership s T) := by
  have hm : boundedDegreeMembership s T ∈ detEqUniv (g₁ + g) (r₁ + r) := (addIff_5 s T).2 ⟨hs.1, hT.1⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [submatrixIdentityEq]; exact diagPosAddCases hs.2.1 hT.2.1 (submatrixIdentityEq s T ▸ hm.2)
  · rw [morGtEqFromRows hs.1 hT.1]
    intro i j
    rcases i with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [toRows₁] using hs.2.2.1 (.inl i) j
    · simp
    · simp
    · simpa [toRows₁] using hT.2.2.1 (.inl i) j
    · simpa [toRows₂] using hs.2.2.1 (.inr i) j
    · simp
    · simp
    · simpa [toRows₂] using hT.2.2.1 (.inr i) j
  · rw [morGtToRowsEq hs.1 hT.1]
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hs.2.2.2 i j
    · simp
    · simp
    · simpa using hT.2.2.2 i j
end CoreConditionGeneralPosition

end OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
