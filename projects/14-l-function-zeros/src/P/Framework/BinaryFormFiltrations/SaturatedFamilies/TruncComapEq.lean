module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type}

def detNeZero_2 (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem mulIdentity_126 (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    polyMulMatrix p n n' * detNeZero_2 f n = detNeZero_2 (fun j => p * f j) n' := by
  ext r j
  simp only [Matrix.mul_apply, polyMulMatrix, detNeZero_2]
  conv_rhs => rw [(f j).as_sum_range' n (hf j), Finset.mul_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  congr! 1 with i
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, mul_comm]

theorem natDegreeBound_11 (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem eIdentity_2 (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    polyMulMatrix p' e' e'' * polyMulMatrix p e e' = polyMulMatrix (p' * p) e e'' := by
  refine (mulIdentity_126 p' (f := fun i : Fin e => p * X ^ (i : ℕ)) (n := e')
    (fun i => (natDegreeBound_11 p i).trans_lt (by omega)) e'').trans (by ext r i; simp [detNeZero_2, polyMulMatrix, mul_assoc])

theorem powerSeriesIdentity_4 (q e : ℕ) : trunc K q e = polyMulMatrix 1 e q := by
  ext i j; simp [trunc, polyMulMatrix, coeff_X_pow]

theorem oneIdentity_11 (e : ℕ) : polyMulMatrix (1 : K[X]) e e = 1 := by
  ext i j; simp [polyMulMatrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem truncIdentity_11 {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * detNeZero_2 f n = detNeZero_2 f q := by
  simpa [powerSeriesIdentity_4] using mulIdentity_126 1 hf q

theorem truncIdentity_4 {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * polyMulMatrix p e e' = polyMulMatrix p e q := by
  rw [powerSeriesIdentity_4, eIdentity_2 _ hp, one_mul]

theorem truncEqPow (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    polyMulMatrix (r * X ^ i) q n * trunc K q e = polyMulMatrix (r * X ^ i) e n := by
  ext a j
  simp only [Matrix.mul_apply, polyMulMatrix, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩] <;> simp_all [Fin.ext_iff]
  · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega)]
    simp [mul_assoc, ← pow_add, coeff_mul_X_pow']
    omega

theorem truncIdentity_3 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← powerSeriesIdentity_4] using truncEqPow (1 : K[X]) (i := 0) (show q ≤ q' + 0 by omega) e

private theorem arithmeticActionIdentity_158 (q e : ℕ) (x : Fin e → M.W) (k : Fin q) :
    arithmeticAction M.W (trunc K q e) x k = if h : (k : ℕ) < e then x ⟨k, h⟩ else 0 := by
  simp only [arithmeticActionEqSum, trunc, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩] <;> simp_all [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

private theorem arithmeticActionEqSub_3 (i q n : ℕ) (y : Fin q → M.W) (r : Fin n) :
    arithmeticAction M.W (polyMulMatrix (X ^ i : K[X]) q n) y r = if h : i ≤ r ∧ (r : ℕ) - i < q then y ⟨r - i, h.2⟩ else 0 := by
  simp only [arithmeticActionEqSum, polyMulMatrix, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - i, h.2⟩] <;> simp_all [Fin.ext_iff]
    omega
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem comapSubmoduleEqSub_3 (i q : ℕ) :
    comap (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMulMatrix (X ^ i) q (q + i)) := by
  ext x
  rw [submoduleSystemIffArithmeticAction, subIff_3, specIffTop]
  refine ⟨fun hx => ⟨fun j => x ⟨j + i, by omega⟩, xMemSub _, funext fun r => ?_⟩, ?_⟩
  · rw [arithmeticActionEqSub_3]
    split_ifs with h
    · congr 1; ext; simp; omega
    · simpa [arithmeticActionIdentity_158] using (congrFun hx ⟨r, by omega⟩).symm
  · rintro ⟨y, -, rfl⟩
    funext k
    simp [arithmeticActionIdentity_158, arithmeticActionEqSub_3]

theorem comapSubmoduleEqBot_5 (i q : ℕ) : comap (polyMulMatrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ := by
  refine bot_unique fun y hy => subIff_3.2 (funext fun j => ?_)
  simpa [arithmeticActionEqSub_3] using congrFun ((submoduleSystemIffArithmeticAction.trans subIff_3).1 hy) ⟨j + i, by omega⟩

theorem natDegreeLeOne (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem natDegreeLtE (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)).natDegree < e := by
  have := j.2
  grw [natDegree_mul_le, rowPolynomial, rowPolynomial, natDegree_pow_le_of_le _ natDegree_linear_le,
    natDegree_pow_le_of_le _ natDegree_linear_le]
  omega

theorem truncEqDistBound (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * symPowMatrix g e =
    detNeZero_2 (fun j : Fin e => rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)) n :=
  truncIdentity_11 (natDegreeLtE g) n

variable {a : GradedFamily M}

private theorem matrixIdentity_30 (α β : K) (e : ℕ) : linearMulMatrix α β e = polyMulMatrix (C α * X + C β) e (e + 1) := by
  ext i j
  simp only [linearMulMatrix, polyMulMatrix, add_mul, coeff_add, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem mkEqZeroBotLe (h : a.IsSaturated) : a.FamIsSaturatedCondition := by
  intro α β e
  by_cases hab : (α, β) = 0
  · simp_all [show linearMulMatrix (0 : K) 0 e = 0 by ext; simp [linearMulMatrix]]
  · exact comapSubmoduleIff.2 (h α β e hab).ge

theorem powLeAdd_10 (h : a.FamIsSaturatedCondition) (e d : ℕ) : ∀ k ≤ d, (a e).map (polyMulMatrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    simp [Nat.le_zero.1 hk, oneIdentity_11]
  | succ d ih =>
    intro k hk
    obtain ⟨α, β, k', hk', hX⟩ : ∃ α β : K, ∃ k' ≤ d, (C α * X + C β) * X ^ k' = X ^ k := by
      rcases Nat.lt_or_ge d k with h' | h'
      · exact ⟨1, 0, d, le_rfl, by simp [show k = d + 1 by omega, pow_succ']⟩
      · exact ⟨0, 1, k, h', by simp⟩
    have hm := SubmoduleSystem.Sub.hIdentity (polyMulMatrix (C α * X + C β) (e + d) (e + d + 1)) (polyMulMatrix (X ^ k') e (e + d)) (a e)
    rw [eIdentity_2 _ (by simp; omega), hX, ← matrixIdentity_30] at hm
    rw [← add_assoc, ← hm]
    exact (monoIdentity _ (ih k' hk')).trans (h α β _)

private theorem matrixEqRange_9 (p : K[X]) (e e' : ℕ) :
    polyMulMatrix p e e' = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • polyMulMatrix (X ^ k) e e' := by
  ext r i
  conv_lhs => rw [polyMulMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
  simp [Matrix.sum_apply, polyMulMatrix, mul_assoc]

theorem eqZeroOrPosSubsingletonLe (h : a.FamIsSaturatedCondition) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (polyMulMatrix p e e') ≤ a e' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [show a 0 = ⊥ from bot_unique fun x _ => subIff_3.2 (funext fun i => i.elim0)]
  have := hp (e - 1) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by omega⟩
  rw [matrixEqRange_9]
  exact sumLeB_2 _ _ fun k hk =>
    (matrixLeS _ _ _).trans (powLeAdd_10 h e d k (by simp at hk; omega))

structure FamDegNatDegreeTruncData (a : GradedFamily M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').comap (polyMulMatrix p e e') = a e

theorem FamDegNatDegreeTruncData.ackMembership : FamDegNatDegreeTruncData a 1 0 :=
  ⟨by simp, fun e _ he => by rw [he, add_zero, oneIdentity_11, comapIffValuation_4]⟩

theorem FamDegNatDegreeTruncData.natDegreeNeEval (h : a.IsSaturated) {α β : K} (h₀ : (α, β) ≠ 0) : FamDegNatDegreeTruncData a (C α * X + C β) 1 :=
  ⟨natDegreeLeOne α β, fun e _ he => he ▸ matrixIdentity_30 α β e ▸ h α β e h₀⟩

theorem FamDegNatDegreeTruncData.mul {p p' : K[X]} {d d' : ℕ} (h : FamDegNatDegreeTruncData a p d) (h' : FamDegNatDegreeTruncData a p' d') : FamDegNatDegreeTruncData a (p * p') (d + d') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg), fun e e' he => ?_⟩
  rw [← eIdentity_2 p (e' := e + d') (by have := h'.deg; omega), ← comapEqV,
    h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem FamDegNatDegreeTruncData.inlMemInr {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, FamDegNatDegreeTruncData a (p j) (d j)) :
    FamDegNatDegreeTruncData a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact FamDegNatDegreeTruncData.ackMembership
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact (h j).mul ih

theorem FamDegNatDegreeTruncData.pow {p : K[X]} (h : FamDegNatDegreeTruncData a p 1) (n : ℕ) : FamDegNatDegreeTruncData a (p ^ n) n := by
  simpa using FamDegNatDegreeTruncData.inlMemInr (Finset.range n) fun _ => h

theorem FamDegNatDegreeTruncData.polynomialMvPolynomial_16 (h : a.IsSaturated) (n : ℕ) : FamDegNatDegreeTruncData a (X ^ n) n := by
  simpa using (FamDegNatDegreeTruncData.natDegreeNeEval h (α := 1) (β := 0) (by simp)).pow n

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
