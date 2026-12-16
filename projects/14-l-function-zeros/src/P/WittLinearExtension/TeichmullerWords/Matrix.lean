module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.MultichooseSuccSuccMultichooseZeroTheory
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private def matrixInProof_929 (x : R) (m : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if (i : ℕ) ≤ l then ((Nat.multichoose (min m ((i : ℕ) + 1)) ((l : ℕ) - i) : ℕ) : R) *
    x ^ ((l : ℕ) - i) else 0

private def matrixInProof_947 (x : R) (m j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if j ≤ (i : ℕ) then matrixInProof_929 r x (m + 1) i l else matrixInProof_929 r x m i l

private lemma matrixEqOne_136 (x : R) : matrixInProof_929 r x 0 = 1 := by
  ext i l
  simp only [matrixInProof_929, Matrix.one_apply, Nat.zero_min]
  by_cases hilImpl : (i : ℕ) ≤ l
  · rw [if_pos hilImpl]
    rcases Nat.eq_or_lt_of_le hilImpl with h | h
    · have : i = l := Fin.ext h
      subst this
      simp
    · obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - i = k + 1 := ⟨(l : ℕ) - i - 1, by omega⟩
      have hNeInProof : i ≠ l := fun h' => by subst h'; omega
      rw [hk, Nat.multichoose_zero_succ, if_neg hNeInProof]
      simp
  · rw [if_neg hilImpl]
    have hNeInProof : i ≠ l := fun h' => by subst h'; omega
    rw [if_neg hNeInProof]

private lemma matrixIdentity_1096 (x : R) : matrixInProof_929 r x (r + 1) = matrixInProof_53 r x := by
  ext i l
  simp only [matrixInProof_929, matrixInProof_53]
  have hi : min (r + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := Nat.min_eq_right (by have := i.isLt; omega)
  rw [hi]
  by_cases hilImpl : (i : ℕ) ≤ l
  · rw [if_pos hilImpl, Nat.multichoose_eq]
    have h1 : (i : ℕ) + 1 + ((l : ℕ) - i) - 1 = l := by omega
    rw [h1, Nat.choose_symm hilImpl]
  · rw [if_neg hilImpl, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma matrixIdentity_1204 (x : R) (m : ℕ) : matrixInProof_947 r x m r = matrixInProof_929 r x m := by
  ext i l
  simp only [matrixInProof_947]
  split_ifs with h
  · have hi : (i : ℕ) = r := by have := i.isLt; omega
    simp only [matrixInProof_929]
    by_cases hilImpl : (i : ℕ) ≤ l
    · have hl : (l : ℕ) - i = 0 := by have := l.isLt; omega
      simp [hilImpl, hl]
    · simp [hilImpl]
  · rfl

private lemma matrixIdentity_864 (x : R) (m : ℕ) : matrixInProof_947 r x m m = matrixInProof_929 r x (m + 1) := by
  ext i l
  simp only [matrixInProof_947]
  split_ifs with h
  · rfl
  · simp only [matrixInProof_929]
    have h1 : min m ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    have h2 : min (m + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    rw [h1, h2]

private lemma matrixEqTransvection (x : R) (m : ℕ) (j : Fin r) (hmjImpl : m ≤ (j : ℕ)) :
    matrixInProof_947 r x m j = transvection j.castSucc j.succ x * matrixInProof_947 r x m ((j : ℕ) + 1) := by
  ext i l
  by_cases hij : i = j.castSucc
  · subst hij
    rw [Matrix.transvection_mul_apply_same]
    simp only [matrixInProof_947, Fin.val_castSucc, Fin.val_succ, le_refl, ↓reduceIte,
      show ¬ ((j : ℕ) + 1 ≤ j) from by omega, ↓reduceIte]
    simp only [matrixInProof_929, Fin.val_castSucc, Fin.val_succ]
    have e1 : min m ((j : ℕ) + 1) = m := by omega
    have e2 : min (m + 1) ((j : ℕ) + 1) = m + 1 := by omega
    have e3Impl : min (m + 1) ((j : ℕ) + 1 + 1) = m + 1 := by omega
    rw [e1, e2, e3Impl]
    by_cases hjl : (j : ℕ) ≤ l
    · rcases Nat.eq_or_lt_of_le hjl with h | h
      · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
        simp [← h]
      · have hn : (j : ℕ) + 1 ≤ l := by omega
        obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - j = k + 1 := ⟨(l : ℕ) - j - 1, by omega⟩
        have hk' : (l : ℕ) - ((j : ℕ) + 1) = k := by omega
        rw [if_pos hjl, if_pos hjl, if_pos hn, hk, hk', Nat.multichoose_succ_succ]
        push_cast
        ring
    · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
      simp [hjl, hn]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hij]
    simp only [matrixInProof_947]
    have : ((j : ℕ) ≤ i) ↔ ((j : ℕ) + 1 ≤ i) := by
      constructor
      · intro h
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact absurd (Fin.ext (by simp [h'])) hij
        · omega
      · intro h; omega
    by_cases h : (j : ℕ) + 1 ≤ i
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem matrixInProof_669 (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (homogeneousComponentMemMove : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (matrixInProof_53 r x) := by
  have hMatrixEqBy_57 : ∀ m, m ≤ r → Q (matrixInProof_929 r x m) → Q (matrixInProof_929 r x (m + 1)) := by
    intro m hMLeR_2 hm
    have key : ∀ d, m + d ≤ r → Q (matrixInProof_947 r x m (r - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa [matrixIdentity_1204] using hm
      | succ d ih =>
        intro hd
        have hlt : r - (d + 1) < r := by omega
        have hstepImpl := matrixEqTransvection r x m ⟨r - (d + 1), hlt⟩ (by simp; omega)
        have e : r - (d + 1) + 1 = r - d := by omega
        simp only at hstepImpl
        rw [e] at hstepImpl
        rw [hstepImpl]
        exact homogeneousComponentMemMove _ _ x (ih (by omega))
    have := key (r - m) (by omega)
    rwa [show r - (r - m) = m by omega, matrixIdentity_864] at this
  have hallImpl : ∀ m, m ≤ r + 1 → Q (matrixInProof_929 r x m) := by
    intro m
    induction m with
    | zero => intro _; rw [matrixEqOne_136]; exact h1
    | succ m ih => intro hm; exact hMatrixEqBy_57 m (by omega) (ih (by omega))
  rw [← matrixIdentity_1096]
  exact hallImpl (r + 1) le_rfl

end ArtinLSeries.ProjectiveLineCones.MultichooseSuccSuccMultichooseZeroTheory
