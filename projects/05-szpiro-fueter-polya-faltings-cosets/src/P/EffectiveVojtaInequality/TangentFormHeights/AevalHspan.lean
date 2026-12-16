import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

namespace Arithmetic.TangentFormHeights

namespace ArithmeticVariantsCondition_6

variable {μ ν F : Type} [Field F]

theorem injectiveInProof_197 {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective a := by
  intro i j hij
  by_contra hNeInProof
  exact h (Matrix.det_zero_of_row_eq hNeInProof (by ext k; simp [hij]))

theorem injectiveInProof_171 {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective b := by
  intro i j hij
  by_contra hNeInProof
  exact h (Matrix.det_zero_of_column_eq hNeInProof (by intro k; simp [hij]))

theorem submatrixIdentity_48 {r : ℕ} (M : Matrix μ ν F) (i : μ) (a : Fin r → μ) (c : Fin (r + 1) → ν) :
    (M.submatrix (Fin.cons i a) c).det =
      ∑ k, M i (c k) * ((-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrows : (Fin.cons i a : Fin (r + 1) → μ) ∘ Fin.succ = a := funext fun k => Fin.cons_succ _ _ _
  simp only [Matrix.submatrix_apply, Fin.cons_zero, Matrix.submatrix_submatrix, hrows]
  ring

end ArithmeticVariantsCondition_6

open ArithmeticVariantsCondition_6 in
theorem aevalHspan : ArithmeticVariantsCondition_6 := by
  classical
  intro μ ν F _ _ _ M hcard
  let Q : ℕ → Prop := fun n => ∃ (a : Fin n → μ) (b : Fin n → ν), (M.submatrix a b).det ≠ 0
  have hAevalGtElim : Q 0 := ⟨Fin.elim0, Fin.elim0, by simp [Matrix.det_isEmpty]⟩
  set r := Nat.findGreatest Q (Fintype.card μ) with hr
  have hrle : r ≤ Fintype.card μ := Nat.findGreatest_le _
  obtain ⟨a, b, hab⟩ : Q r := Nat.findGreatest_spec (Nat.zero_le _) hAevalGtElim
  have hmax : ∀ (a' : Fin (r + 1) → μ) (b' : Fin (r + 1) → ν), (M.submatrix a' b').det = 0 := by
    intro a' b'
    by_contra hNeInProof
    have hle : r + 1 ≤ Fintype.card μ := by
      simpa using Fintype.card_le_of_injective a' (injectiveInProof_197 M a' b' hNeInProof)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hle ⟨a', b', hNeInProof⟩
  have hb := injectiveInProof_171 M a b hab
  obtain ⟨j0Impl, hj0⟩ : ∃ j0Impl, j0Impl ∉ Set.range b := by
    by_contra h
    push Not at h
    have : Fintype.card ν ≤ r := by simpa using Fintype.card_le_of_surjective b fun j => h j
    omega
  set c : Fin (r + 1) → ν := Fin.cons j0Impl b with hCEqAdd
  have hc : Function.Injective c := Fin.cons_injective_iff.2 ⟨hj0, hb⟩
  set w : Fin (r + 1) → F := fun k => (-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det with starInProof_8
  set u : ν → F := fun j => ∑ k, if c k = j then w k else 0 with hudef
  have hu : ∀ k, u (c k) = w k := by intro k; simp [hudef, hc.eq_iff]
  refine ⟨r, u, hrle, ?_, ?_, ?_⟩
  · intro h0
    have hcols : c ∘ Fin.succ = b := funext fun k => by simp [hCEqAdd]
    have h1 := hu 0
    rw [h0] at h1
    apply hab
    simpa [starInProof_8, hcols] using h1.symm
  · ext i
    have hexpImpl := submatrixIdentity_48 M i a c
    rw [hmax] at hexpImpl
    simp only [Matrix.mulVec, dotProduct, hudef, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ hexpImpl.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_ite, starInProof_8]
  · intro j
    by_cases hj : ∃ k, c k = j
    · obtain ⟨k, rfl⟩ := hj
      right
      refine ⟨a, c ∘ k.succAbove, ?_⟩
      rw [hu k]
      rcases neg_one_pow_eq_or F (k : ℕ) with h | h <;> simp [starInProof_8, h]
    · left
      push Not at hj
      simp [hudef, hj]

end Arithmetic.TangentFormHeights
