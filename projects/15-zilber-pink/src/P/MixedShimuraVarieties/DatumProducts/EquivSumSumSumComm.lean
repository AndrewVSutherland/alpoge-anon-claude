import P.MixedShimuraVarieties.DatumProducts.FromBlocksIdentity

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
open Matrix Complex SiegelModularVarieties

variable {g₁ r₁ g r : ℕ}

def equivSumSumSumComm_2 (g₁ r₁ g r : ℕ) : idealMvPowerSeries_2 (g₁ + r₁) ⊕ idealMvPowerSeries_2 (g + r) ≃ idealMvPowerSeries_2 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((elimBoxEq g₁ r₁ g r).sumCongr (elimBoxEq g₁ r₁ g r))

theorem reindexIdentity_6 {R : Type} [Zero R] (A : matrixSymplecticGroup (g₁ + r₁) R) (B : matrixSymplecticGroup (g + r) R) :
    rootMultiplicityEqD A B = reindex (equivSumSumSumComm_2 g₁ r₁ g r) (equivSumSumSumComm_2 g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

@[simp] theorem inlIdentity_127 (a : Fin (g₁ + r₁)) :
    equivSumSumSumComm_2 g₁ r₁ g r (.inl (.inl a)) = .inl (elimBoxEq g₁ r₁ g r (.inl a)) := by
  simp [equivSumSumSumComm_2, Equiv.sumSumSumComm]
@[simp] theorem inlEqInr_8 (a : Fin (g₁ + r₁)) :
    equivSumSumSumComm_2 g₁ r₁ g r (.inl (.inr a)) = .inr (elimBoxEq g₁ r₁ g r (.inl a)) := by
  simp [equivSumSumSumComm_2, Equiv.sumSumSumComm]
@[simp] theorem inrEqInl_8 (b : Fin (g + r)) :
    equivSumSumSumComm_2 g₁ r₁ g r (.inr (.inl b)) = .inl (elimBoxEq g₁ r₁ g r (.inr b)) := by
  simp [equivSumSumSumComm_2, Equiv.sumSumSumComm]
@[simp] theorem inrIdentity_50 (b : Fin (g + r)) :
    equivSumSumSumComm_2 g₁ r₁ g r (.inr (.inr b)) = .inr (elimBoxEq g₁ r₁ g r (.inr b)) := by
  simp [equivSumSumSumComm_2, Equiv.sumSumSumComm]

theorem fromRowsEqReindex (s : Pt (g₁ + r₁)) (T : Pt (g + r)) :
    fromRows (boundedDegreeMembership s T) (1 : Pt ((g₁ + g) + (r₁ + r))) =
      reindex (equivSumSumSumComm_2 g₁ r₁ g r) (elimBoxEq g₁ r₁ g r)
        (fromBlocks (fromRows s (1 : Pt (g₁ + r₁))) 0 0 (fromRows T (1 : Pt (g + r)))) := by
  ext p c
  obtain ⟨q, rfl⟩ := (equivSumSumSumComm_2 g₁ r₁ g r).surjective p
  obtain ⟨d, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective c
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases q with (a | a) | (b | b) <;> rcases d with d | d <;>
    simp [fromBlocksIdentity_11, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply]

theorem fromRowsIdentity_9 {A : matrixSymplecticGroup (g₁ + r₁) ℂ} {B : matrixSymplecticGroup (g + r) ℂ} {s : Pt (g₁ + r₁)} {T : Pt (g + r)}
    (hA : A * fromRows s (1 : Pt (g₁ + r₁)) = I • fromRows s (1 : Pt (g₁ + r₁)))
    (hB : B * fromRows T (1 : Pt (g + r)) = I • fromRows T (1 : Pt (g + r))) :
    rootMultiplicityEqD A B * fromRows (boundedDegreeMembership s T) (1 : Pt ((g₁ + g) + (r₁ + r))) =
      I • fromRows (boundedDegreeMembership s T) (1 : Pt ((g₁ + g) + (r₁ + r))) := by
  rw [fromRowsEqReindex, reindexIdentity_6, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hA, hB]
  have hfb : (fromBlocks (I • fromRows s (1 : Pt (g₁ + r₁))) 0 0 (I • fromRows T (1 : Pt (g + r))) :
      Matrix (idealMvPowerSeries_2 (g₁ + r₁) ⊕ idealMvPowerSeries_2 (g + r)) (Fin (g₁ + r₁) ⊕ Fin (g + r)) ℂ) =
      I • fromBlocks (fromRows s (1 : Pt (g₁ + r₁))) 0 0 (fromRows T (1 : Pt (g + r))) := by
    simp only [fromBlocks_smul, smul_zero]
  rw [hfb]
  rfl

theorem reindexIdentityReindexApplyEq {A : matrixSymplecticGroup (g₁ + r₁) ℂ} {B : matrixSymplecticGroup (g + r) ℂ} {μ : ℂ} {w : idealMvPowerSeries_2 (g₁ + r₁) ⊕ idealMvPowerSeries_2 (g + r) → ℂ}
    (h : fromBlocks A 0 0 B *ᵥ w = μ • w) :
    rootMultiplicityEqD A B *ᵥ (w ∘ (equivSumSumSumComm_2 g₁ r₁ g r).symm) = μ • (w ∘ (equivSumSumSumComm_2 g₁ r₁ g r).symm) := by
  rw [reindexIdentity_6, reindex_apply, submatrix_mulVec_equiv]
  have hw : (w ∘ ⇑(equivSumSumSumComm_2 g₁ r₁ g r).symm) ∘ ⇑(equivSumSumSumComm_2 g₁ r₁ g r).symm.symm = w := by
    funext x; simp
  rw [hw, h]
  rfl

theorem fromBlocksElim {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim u (0 : n → ℂ) = Sum.elim (A *ᵥ u) (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem fromBlocksElim_2 {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : n → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim (0 : m → ℂ) u = Sum.elim (0 : m → ℂ) (B *ᵥ u) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem elimInProof_132 {m n : Type} (μ : ℂ) (u : m → ℂ) : Sum.elim (μ • u) (0 : n → ℂ) = μ • Sum.elim u (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp
theorem elimInProof_168 {m n : Type} (μ : ℂ) (u : n → ℂ) : Sum.elim (0 : m → ℂ) (μ • u) = μ • Sum.elim (0 : m → ℂ) u := by
  ext x; rcases x with x | x <;> simp

theorem starIdentity_41 (s : Pt (g₁ + r₁)) (T : Pt (g + r)) (d : Fin (g₁ + r₁) ⊕ Fin (g + r)) :
    (star fun a => fromRows (boundedDegreeMembership s T) (1 : Pt ((g₁ + g) + (r₁ + r))) a (elimBoxEq g₁ r₁ g r d)) =
      (star fun k => fromBlocks (fromRows s (1 : Pt (g₁ + r₁))) 0 0 (fromRows T (1 : Pt (g + r))) k d) ∘
        (equivSumSumSumComm_2 g₁ r₁ g r).symm := by
  funext a
  simp [fromRowsEqReindex, reindex_apply]

theorem starFromBlocks {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : a) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inl d)) = Sum.elim (star fun k => X k d) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp
theorem starGt_3 {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : b) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inr d)) = Sum.elim (0 : m → ℂ) (star fun k => Y k d) := by
  funext k; rcases k with k | k <;> simp

theorem singleInProof_37 {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (k : α) :
    (Pi.single (e k) (1 : ℂ) : β → ℂ) = (Pi.single k (1 : ℂ) : α → ℂ) ∘ e.symm := by
  funext x; simp [Pi.single_apply, Equiv.symm_apply_eq]
theorem singleInl_3 {m n : Type} [DecidableEq m] [DecidableEq n] (x : m) :
    (Pi.single (Sum.inl x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (Pi.single x (1 : ℂ)) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]
theorem singleInr {m n : Type} [DecidableEq m] [DecidableEq n] (x : n) :
    (Pi.single (Sum.inr x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (0 : m → ℂ) (Pi.single x (1 : ℂ)) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]

theorem addCasesStarIdentity {s : Pt (g₁ + r₁)} {T : Pt (g + r)} {A : matrixSymplecticGroup (g₁ + r₁) ℂ} {B : matrixSymplecticGroup (g + r) ℂ}
    (hA : FromRowsStarCondition s A) (hB : FromRowsStarCondition T B) : FromRowsStarCondition (boundedDegreeMembership s T) (rootMultiplicityEqD A B) := by
  refine ⟨fromRowsIdentity_9 hA.1 hB.1, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i1Impl =>
      rw [← inlEqCastAdd (r := r), starIdentity_41, starFromBlocks]
      exact reindexIdentityReindexApplyEq (by rw [fromBlocksElim, hA.2.1 i1Impl, elimInProof_132])
    | right i2Impl =>
      rw [← inrEqCastAdd (r₁ := r₁), starIdentity_41, starGt_3]
      exact reindexIdentityReindexApplyEq (by rw [fromBlocksElim_2, hB.2.1 i2Impl, elimInProof_168])
  · intro j
    induction j using Fin.addCases with
    | left j1Impl =>
      have h3 := hA.2.2 j1Impl
      simp only [low] at h3 ⊢
      rw [← inlEqNatAdd (g := g), ← inlIdentity_127 (g := g) (r := r), singleInProof_37, singleInl_3]
      exact reindexIdentityReindexApplyEq (by rw [fromBlocksElim, h3, elimInProof_132])
    | right j2Impl =>
      have h3 := hB.2.2 j2Impl
      simp only [low] at h3 ⊢
      rw [← inrEqNatAdd (g₁ := g₁), ← inrEqInl_8 (g₁ := g₁) (r₁ := r₁), singleInProof_37, singleInr]
      exact reindexIdentityReindexApplyEq (by rw [fromBlocksElim_2, h3, elimInProof_168])

theorem fromRowsEq (h4 : DetMatrixCondition) {s : Pt (g₁ + r₁)} {T : Pt (g + r)} (hs : s ∈ detEqUniv g₁ r₁) (hT : T ∈ detEqUniv g r)
    (hX : boundedDegreeMembership s T ∈ detEqUniv (g₁ + g) (r₁ + r)) : grImpl (boundedDegreeMembership s T) = rootMultiplicityEqD (grImpl s) (grImpl T) := by
  have hA : FromRowsStarCondition s (grImpl s) := ((h4 g₁ r₁ s hs).2.1 _).2 rfl
  have hB : FromRowsStarCondition T (grImpl T) := ((h4 g r T hT).2.1 _).2 rfl
  exact (((h4 (g₁ + g) (r₁ + r) (boundedDegreeMembership s T) hX).2.1 _).1 (addCasesStarIdentity hA hB)).symm

end OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
