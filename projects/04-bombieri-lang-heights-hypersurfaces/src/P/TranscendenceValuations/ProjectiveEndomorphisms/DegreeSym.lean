import P.TranscendenceValuations.ProjectiveEndomorphisms.IsHomogeneousHomogeneousComponent2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DynamicalSmallPoints.ContainsSpecialLinearImpl.CardToMultisetToFinsuppTheory
open MvPolynomial Module ValuationHeightToolkit ProjectiveDynamics
noncomputable section

variable {N : ℕ}

theorem finsuppEqDegree_5 (y : ℕ) (s : Fin N →₀ ℕ) : (Finsupp.cons y s).degree = y + s.degree := by
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ]

def degreeInProof_3 (N k : ℕ) : submoduleSubmoduleZMod N k ≃ {d : Fin (N + 1) →₀ ℕ | d.degree = k} where
  toFun α := ⟨Finsupp.cons (k - α.1.degree) α.1, by
    have h : α.1.degree ≤ k := α.2
    show (Finsupp.cons (k - α.1.degree) α.1).degree = k
    rw [finsuppEqDegree_5]; omega⟩
  invFun d := ⟨Finsupp.tail d.1, by
    have h : d.1.degree = k := d.2
    have e := finsuppEqDegree_5 (d.1 0) (Finsupp.tail d.1)
    rw [Finsupp.cons_tail] at e
    show (Finsupp.tail d.1).degree ≤ k
    omega⟩
  left_inv α := by
    apply Subtype.ext
    exact Finsupp.tail_cons ..
  right_inv d := by
    have h : d.1.degree = k := d.2
    have e := finsuppEqDegree_5 (d.1 0) (Finsupp.tail d.1)
    rw [Finsupp.cons_tail] at e
    apply Subtype.ext
    show Finsupp.cons (k - (Finsupp.tail d.1).degree) (Finsupp.tail d.1) = d.1
    rw [show k - (Finsupp.tail d.1).degree = d.1 0 by omega]
    exact Finsupp.cons_tail ..

def degreeSym (N k : ℕ) : {d : Fin (N + 1) →₀ ℕ | d.degree = k} ≃ Sym (Fin (N + 1)) k where
  toFun d := ⟨Finsupp.toMultiset d.1, by
    have h : d.1.degree = k := d.2
    have e : (d.1.sum fun _ => id) = d.1.degree := by rw [Finsupp.degree_apply]; rfl
    rw [Finsupp.card_toMultiset, e]
    exact h⟩
  invFun s := ⟨Multiset.toFinsupp s.1, by
    have h := Finsupp.card_toMultiset (Multiset.toFinsupp s.1)
    rw [Multiset.toFinsupp_toMultiset] at h
    show (Multiset.toFinsupp s.1).degree = k
    rw [Finsupp.degree_apply]
    exact h.symm.trans s.2⟩
  left_inv d := by
    apply Subtype.ext
    exact Finsupp.toMultiset_toFinsupp ..
  right_inv s := by
    apply Subtype.ext
    exact Multiset.toFinsupp_toMultiset ..

theorem cardEqAdd_6 (k : ℕ) : Fintype.card (submoduleSubmoduleZMod N k) = (k + N).choose N := by
  rw [Fintype.card_congr ((degreeInProof_3 N k).trans (degreeSym N k)), Sym.card_sym_eq_multichoose, Nat.multichoose_eq,
    Fintype.card_fin, show N + 1 + k - 1 = k + N by omega]
  exact Nat.choose_symm_add

theorem cardBound_119 {k k' : ℕ} (h : k ≤ k') : Fintype.card (submoduleSubmoduleZMod N k) ≤ Fintype.card (submoduleSubmoduleZMod N k') := by
  rw [cardEqAdd_6, cardEqAdd_6]
  exact Nat.choose_le_choose N (by omega)

theorem castInProof_11 : ∀ n k : ℕ, (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < k + 1 + 1)]
    simp
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
    have h1 := castInProof_11 n k
    have h2 := castInProof_11 n (k + 1)
    have hp := Nat.choose_succ_succ n k
    have hq := Nat.choose_succ_succ (n + 1) (k + 1)
    rw [hq]
    nlinarith [h1, h2, hp]

theorem addLePow_191 (m m' : ℕ) (h : m ≤ 2 * m') : ∀ N : ℕ, (m + N).choose N ≤ 2 ^ N * (m' + N).choose N
  | 0 => by simp
  | N + 1 => by
    have ih := addLePow_191 m m' h N
    have e1 := castInProof_11 (m + N) N
    have e2 := castInProof_11 (m' + N) N
    rw [← add_assoc, ← add_assoc]
    have key : (m + N + 1).choose (N + 1) * (N + 1) ≤ 2 ^ (N + 1) * (m' + N + 1).choose (N + 1) * (N + 1) := by
      rw [← e1, mul_assoc, ← e2]
      calc (m + N + 1) * (m + N).choose N ≤ (2 * (m' + N + 1)) * (2 ^ N * (m' + N).choose N) :=
            Nat.mul_le_mul (by omega) ih
        _ = 2 ^ (N + 1) * ((m' + N + 1) * (m' + N).choose N) := by ring
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos N)

theorem cardBound_133 (n b : ℕ) : Fintype.card (submoduleSubmoduleZMod N (8 * n + b)) ≤ 2 ^ N * Fintype.card (submoduleSubmoduleZMod N (4 * n + b)) := by
  rw [cardEqAdd_6, cardEqAdd_6]
  exact addLePow_191 _ _ (by omega) N

theorem addBound_680 (m m' : ℕ) (hm : m ≤ m') (h1 : 4 * (m + 1) ≤ 3 * (m' + 1)) :
    ∀ N : ℕ, 4 * (m + (N + 1)).choose (N + 1) ≤ 3 * (m' + (N + 1)).choose (N + 1)
  | 0 => by simpa using h1
  | N + 1 => by
    have ih := addBound_680 m m' hm h1 N
    have e1 := castInProof_11 (m + (N + 1)) (N + 1)
    have e2 := castInProof_11 (m' + (N + 1)) (N + 1)
    rw [show m + (N + 1 + 1) = m + (N + 1) + 1 by omega, show m' + (N + 1 + 1) = m' + (N + 1) + 1 by omega]
    have key : 4 * (m + (N + 1) + 1).choose (N + 1 + 1) * (N + 1 + 1) ≤
        3 * (m' + (N + 1) + 1).choose (N + 1 + 1) * (N + 1 + 1) := by
      rw [mul_assoc, ← e1, mul_assoc, ← e2]
      calc 4 * ((m + (N + 1) + 1) * (m + (N + 1)).choose (N + 1))
          = (m + (N + 1) + 1) * (4 * (m + (N + 1)).choose (N + 1)) := by ring
        _ ≤ (m' + (N + 1) + 1) * (3 * (m' + (N + 1)).choose (N + 1)) := Nat.mul_le_mul (by omega) ih
        _ = 3 * ((m' + (N + 1) + 1) * (m' + (N + 1)).choose (N + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos _)

theorem cardBound_124 (hN : 1 ≤ N) {n b : ℕ} (hb : b + 2 ≤ n) :
    4 * Fintype.card (submoduleSubmoduleZMod N (2 * n + b)) ≤ 3 * Fintype.card (submoduleSubmoduleZMod N (4 * n + b)) := by
  rw [cardEqAdd_6, cardEqAdd_6]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  exact addBound_680 _ _ (by omega) (by omega) M

end
end DynamicalSmallPoints.ContainsSpecialLinearImpl.CardToMultisetToFinsuppTheory
