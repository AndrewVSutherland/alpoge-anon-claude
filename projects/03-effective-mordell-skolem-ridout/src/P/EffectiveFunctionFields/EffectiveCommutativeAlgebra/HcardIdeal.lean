module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Regular
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Fintype Matrix
open scoped Nat

theorem mvPolynomialMembership_75 {σ κ : Type} [Fintype σ] (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) : (1 : MvPolynomial σ ℚ) ∈ idealMvPolynomial_13 ℚ f := by
  have hz : zeroLocus ℂ (idealMvPolynomial_13 ℚ f) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, hj⟩ := hf x
    apply hj
    have := hx (mvPolynomialInProof_39 ℚ (f j)) (Ideal.subset_span ⟨j, rfl⟩)
    rwa [mvPolynomialInProof_39, ← algebraMap_int_eq, aeval_map_algebraMap] at this
  have h1 : (1 : MvPolynomial σ ℚ) ∈ (idealMvPolynomial_13 ℚ f).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz]
    simp
  rw [Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1)]
  exact Submodule.mem_top

theorem hcardIdeal : LiftRegularCondition_2 := by
  intro G G' hL hS g σ κ _ _ f hcard hb hf
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp (mvPolynomialMembership_75 f hf)
  let A : Matrix (Fin 1) κ (MvPolynomial σ ℤ) := Matrix.of fun _ j => f j
  let b : Fin 1 → MvPolynomial σ ℤ := fun _ => 1
  have finsuppSingle_53 : MatrixDerivationCondition (g + 1) A := ⟨by simp; omega, fun _ j => (boundedDegree_2 σ σ g (g + 1) (f j) 0).1 (Nat.le_succ g) (hb j)⟩
  have aevalElim_16 : ∃ x, A.map (mvPolynomialInProof_39 ℚ) *ᵥ x = mvPolynomialInProof_39 ℚ ∘ b := by
    refine ⟨c, funext fun _ => ?_⟩
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, A, b, Function.comp_apply, map_one]
    rw [← hc]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨N, x, hN, hMulBound_25, -, hx⟩ := hS (g + 1) σ (Fin 1) κ A b finsuppSingle_53 (fun _ => by simpa using (boundedDegree_2 σ σ (g + 1) (g + 1) 0 0).2.2.2.1 1 Nat.one_le_two_pow) aevalElim_16
  have hmem : ((N : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f) := by
    have h0 := congrFun hx 0
    simp only [mulVec, dotProduct, Matrix.of_apply, A, b, Pi.smul_apply, nsmul_eq_mul, mul_one] at h0
    rw [← h0]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hle : N ≤ G' g := by
    refine hL.le (i := 2) ?_ (by norm_num)
    exact hMulBound_25.trans (hL.1.powBoundInProof_4 (i := 1) (hL.1.addLeMax 1 g))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hle
  rw [hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hmem

end Arithmetic.EffectiveAlgebra
