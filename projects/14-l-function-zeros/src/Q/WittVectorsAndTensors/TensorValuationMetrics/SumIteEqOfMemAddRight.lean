module
public import Q.WittVectorsAndTensors.TensorValuationMetrics.ValueEqZero
public import Q.WittVectorsAndTensors.TensorValuationMetrics.MvPolynomialPolynomial
public import Q.WittVectorsAndTensors.TensorValuationMetrics.LinearOrderKeyCondition

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset

variable {k : ℕ}
lemma supportIdentity (x y : zMod k) : ∑ t, matrixInProof_191 ℝ k x t * matrixInProof_191 ℝ k y t = adjoinEqTop (x = y) * 2 ^ k := by
  rw [← matrixIdentity_383 two_ne_zero x y, sum_mul]
  exact sum_congr rfl fun t _ => by rw [matrixIdentity_158 t y]; field_simp
lemma matrixEqOne_29 (x : zMod k) : matrixInProof_191 ℝ k 0 x = 1 := by
  simp [matrixInProof_191]
lemma castAddEqV (f : zMod k → ℝ) : ∃ c : zMod k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * matrixInProof_191 ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v * ((2 ^ k)⁻¹ * matrixInProof_191 ℝ k v ξ), by
    rw [sum_mul]; simp [matrixIdentity_158 _ 0, matrixEqOne_29], fun u => ?_⟩
  rw [← sumIdentity_4 u f]
  simp only [← matrixIdentity_383 (K := ℝ) two_ne_zero, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma conv (c : zMod k → ℝ) (g : zMod k) :
    ∑ u, (∑ ξ, c ξ * matrixInProof_191 ℝ k ξ u) * (∑ ξ, c ξ * matrixInProof_191 ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * matrixInProof_191 ℝ k ξ g := by
  have h ξ η : ∑ u, c ξ * matrixInProof_191 ℝ k ξ u * (c η * (matrixInProof_191 ℝ k η u * matrixInProof_191 ℝ k η g)) =
      adjoinEqTop (ξ = η) * (2 ^ k * (c ξ * c η * matrixInProof_191 ℝ k η g)) := by
    rw [← mul_assoc, ← supportIdentity, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  simp only [sum_mul_sum, matrixIdentity_206]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ξ _ => by rw [sum_comm]; simp only [h, sumEqCountP]; ring

lemma rangeEqTop (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → zMod k, ∀ ξ ≠ 0,
    2 * ∑ p, matrixInProof_191 ℝ k ξ (g p) ≤ 4 ^ a := by
  have e : Fin k ↪ Fin a × Fin a := (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  have E : Fin (4 ^ a) ≃ zMod a × zMod a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (E p).1 (e s).1 * (E p).2 (e s).2, fun ξ hξ => ?_⟩
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  let w : zMod a → zMod a := fun u j => ∑ i, u i * ∑ t, if e t = (i, j) then ξ t else 0
  let δ : zMod a := Pi.single (e s).1 1
  have hw u : w (u + δ) (e s).2 = w u (e s).2 + ξ s := by
    simp [w, δ, add_mul, sum_add_distrib, Pi.single_apply]
  have hg u v : matrixInProof_191 ℝ k ξ (fun t => u (e t).1 * v (e t).2) = matrixInProof_191 ℝ a (w u) v := by
    simp only [matrixInProof_191, w, mul_sum, sum_mul]
    rw [sum_comm, ← Fintype.sum_prod_type', sum_comm]
    simp [mul_ite, ite_mul, mul_comm, mul_left_comm]
  have hp u : adjoinEqTop (w u = 0) + adjoinEqTop (w (u + δ) = 0) ≤ (1 : ℝ) := by
    by_cases h0 : w u = 0 <;> by_cases h1 : w (u + δ) = 0 <;> simp [h0, h1]
    exact (hs (by simpa [h0, h1] using (hw u).symm)).elim
  have hS : 2 * ∑ u, (adjoinEqTop (w u = 0) : ℝ) ≤ 2 ^ a := by
    have := Fintype.sum_equiv (Equiv.addRight δ) (fun u => (adjoinEqTop (w (u + δ) = 0) : ℝ))
      (fun u => adjoinEqTop (w u = 0)) fun _ => rfl
    calc _ = ∑ u, (adjoinEqTop (w u = 0) + adjoinEqTop (w (u + δ) = 0)) := by
          rw [sum_add_distrib, this]; ring
      _ ≤ ∑ _u : zMod a, 1 := sum_le_sum fun u _ => hp u
      _ = 2 ^ a := by simp
  rw [E.sum_comp fun q => matrixInProof_191 ℝ k ξ fun t => q.1 (e t).1 * q.2 (e t).2, Fintype.sum_prod_type]
  have hvImpl u : ∑ v, matrixInProof_191 ℝ a (w u) v = adjoinEqTop (w u = 0) * 2 ^ a := by simpa [matrixEqOne_29] using supportIdentity (w u) 0
  simp only [hg, hvImpl, ← sum_mul]
  rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr

end MulUnusedSectionVarsTheory
