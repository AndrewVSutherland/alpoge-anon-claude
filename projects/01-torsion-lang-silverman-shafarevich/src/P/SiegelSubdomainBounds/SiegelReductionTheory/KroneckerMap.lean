import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
set_option autoImplicit false

namespace SiegelModularVarieties

open Matrix

private lemma diagonalEqSum_6 {κ : Type} [Fintype κ] [DecidableEq κ] (w m : κ → ℝ) :
    m ⬝ᵥ diagonal w *ᵥ m = ∑ i, w i * m i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma isHermitianInProof_4 {κ : Type} {Q : Matrix κ κ ℝ} (h : Q.IsSymm) :
    Q.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact h

private lemma posSemidefInProof_6 {κ : Type} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM : M.IsHermitian) (h : ∀ m : κ → ℝ, 0 ≤ m ⬝ᵥ M *ᵥ m) : M.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hM fun m => by simpa using h m

private lemma diagonalGtPosSemidef {κ : Type} [Fintype κ] [DecidableEq κ] {c : ℝ}
    {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : submoduleInProof_3 c Q χ) :
    (Q - diagonal fun i => c * χ i).PosSemidef := by
  refine posSemidefInProof_6 ((isHermitianInProof_4 h.1).sub (isHermitian_diagonal _)) fun m => ?_
  rw [sub_mulVec, dotProduct_sub, diagonalEqSum_6, sub_nonneg]
  calc ∑ i, c * χ i * m i ^ 2 = c * ∑ i, χ i * m i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ m ⬝ᵥ Q *ᵥ m := h.2.2.2 m

private lemma posSemidefInProof_8 {κ : Type} [Fintype κ] {c : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ}
    (hc : 0 < c) (h : submoduleInProof_3 c Q χ) : Q.PosSemidef := by
  refine posSemidefInProof_6 (isHermitianInProof_4 h.1) fun m => le_trans ?_ (h.2.2.2 m)
  exact mul_nonneg hc.le (Finset.sum_nonneg fun i _ => mul_nonneg (h.2.1 i).le (sq_nonneg _))

private lemma prodLeProdPowLePowLeftLe {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ}
    (h : submoduleInProof_3 c Q χ) (hle : c' ≤ c) : submoduleInProof_3 c' Q χ := by
  obtain ⟨hs, hχ, he, hq⟩ := h
  refine ⟨hs, hχ, fun i j => le_trans ?_ (he i j), fun m => le_trans ?_ (hq m)⟩
  · exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right hle
      (Finset.sum_nonneg fun i _ => mul_nonneg (hχ i).le (sq_nonneg _))

private lemma submoduleGtMul_2 {κ κ' : Type} [Fintype κ] [Fintype κ'] {c : ℝ} {Q : Matrix κ κ ℝ}
    {χ : κ → ℝ} {Q' : Matrix κ' κ' ℝ} {χ' : κ' → ℝ} (hc : 0 < c) (h : submoduleInProof_3 c Q χ)
    (h' : submoduleInProof_3 c Q' χ') :
    submoduleInProof_3 (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) := by
  classical
  refine ⟨?_, fun p => mul_pos (h.2.1 p.1) (h'.2.1 p.2), fun p q => ?_, fun m => ?_⟩
  · rw [IsSymm, ← kroneckerMap_transpose, h.1.eq, h'.1.eq]
  · rw [kroneckerMap_apply, abs_mul]
    calc c ^ 2 * (|Q p.1 q.1| * |Q' p.2 q.2|) = (c * |Q p.1 q.1|) * (c * |Q' p.2 q.2|) := by ring
      _ ≤ χ p.1 * χ' p.2 :=
        mul_le_mul (h.2.2.1 _ _) (h'.2.2.1 _ _) (mul_nonneg hc.le (abs_nonneg _)) (h.2.1 _).le
  · set D := diagonal fun i => c * χ i
    set D' := diagonal fun k => c * χ' k
    have hsplit : kroneckerMap (· * ·) Q Q' = kroneckerMap (· * ·) (Q - D) Q' +
        kroneckerMap (· * ·) D (Q' - D') + diagonal fun p => c ^ 2 * (χ p.1 * χ' p.2) := by
      ext p q
      simp only [D, D', kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply, diagonal_apply, Prod.ext_iff]
      split_ifs <;> simp_all <;> ring
    have h1 := (diagonalGtPosSemidef h).kronecker (posSemidefInProof_8 hc h')
    have h2 := (PosSemidef.diagonal (fun i => (mul_pos hc (h.2.1 i)).le)).kronecker
      (diagonalGtPosSemidef h')
    have q1Impl := h1.dotProduct_mulVec_nonneg m
    have q2Impl := h2.dotProduct_mulVec_nonneg m
    simp only [star_trivial] at q1Impl q2Impl
    rw [hsplit, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
      diagonalEqSum_6, Finset.mul_sum]
    have : ∑ p, c ^ 2 * (χ p.1 * χ' p.2 * m p ^ 2) = ∑ p, c ^ 2 * (χ p.1 * χ' p.2) * m p ^ 2 :=
      Finset.sum_congr rfl fun p _ => by ring
    linarith

private lemma submoduleLeOne_3 {κ κ' : Type} [Fintype κ] [Fintype κ'] {c : ℝ} {Q : Matrix κ κ ℝ}
    {χ : κ → ℝ} {Q' : Matrix κ' κ' ℝ} {χ' : κ' → ℝ} (h : submoduleInProof_3 c Q χ)
    (h' : submoduleInProof_3 c Q' χ') : submoduleInProof_3 c (fromBlocks Q 0 0 Q') (Sum.elim χ χ') := by
  refine ⟨?_, ?_, ?_, fun m => ?_⟩
  · rw [IsSymm, fromBlocks_transpose, h.1.eq, h'.1.eq, transpose_zero, transpose_zero]
  · rintro (i | k)
    exacts [h.2.1 i, h'.2.1 k]
  · rintro (i | k) (j | l)
    · exact h.2.2.1 i j
    · simpa using (h.2.1 i).le
    · simpa using (h'.2.1 k).le
    · exact h'.2.2.1 k l
  · have e : m ⬝ᵥ fromBlocks Q 0 0 Q' *ᵥ m =
        (m ∘ Sum.inl) ⬝ᵥ Q *ᵥ (m ∘ Sum.inl) + (m ∘ Sum.inr) ⬝ᵥ Q' *ᵥ (m ∘ Sum.inr) := by
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [e, Fintype.sum_sum_type, mul_add]
    exact add_le_add (h.2.2.2 _) (h'.2.2.2 _)

theorem kroneckerMapInProof : NumberFieldIndepConditionCondition := by
  intro κ κ' _ _ c Q χ hc h
  exact ⟨fun _ _ hle => prodLeProdPowLePowLeftLe h hle,
    fun Q' χ' h' => ⟨submoduleGtMul_2 hc h h', submoduleLeOne_3 h h'⟩⟩

end SiegelModularVarieties
